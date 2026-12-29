import BlockFlow.Word.Residual.Passes
import BlockFlow.Word.Eval
import BlockFlow.Word.Exit.Region
import MachineKit.VerifiedCountdown
import MachineKit.VerifiedRegionWork

/-! # Composing the compiled residual estimator region (WP4c, D78)

Assembles the store-free passes from `Residual.Passes` and the abstract
evaluator `E.region` into one `VerifiedRegion` computing `y ↦ (y, residualF E y)`.
Every stage preserves `ResCtx S` intact at its boundary, using `wrapStage` to
move only the needed arrays into each pass without requiring `Loader S` or
`Layout.MetricBound S`. -/

namespace BlockFlow.Word.Residual.Region

open Engine Engine.Library Engine.FixedGrid Engine.FixedGrid.Storage Engine.Coordinates
open Engine.SignedRatio Engine.RationalWords
open MachineKit.Control Formalgo Formalgo.Lib.IR Engine.FlagRetry.Glue
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Word.Eval BlockFlow.Word.BlockStep BlockFlow.Word.Residual.Passes
open Finset

set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

/-! ## Routing and composition helpers -/

noncomputable def wired {A B : Type} [Layout A] [Layout B] [Formalgo.Code A ℕ]
    {g : A → B} (w : Wire g) (h : w.order.Nodup) : VerifiedRegion g :=
  VerifiedRegion.action g (w.region h).code

@[simp] theorem wired_cost {A B : Type} [Layout A] [Layout B] [Formalgo.Code A ℕ]
    {g : A → B} (w : Wire g) (h : w.order.Nodup) (x : A) :
    (wired w h).plan.cost x = 1 := rfl

def fn {A B : Type} [Layout A] [Layout B] [Formalgo.Code A ℕ]
    {f : A → B} (_ : VerifiedRegion f) : A → B := f

def opq {A B : Type} [Layout A] [Layout B] [Formalgo.Code A ℕ]
    {f : A → B} (r : VerifiedRegion f) : VerifiedRegion (fn r) := r

@[simp] theorem opq_cost {A B : Type} [Layout A] [Layout B] [Formalgo.Code A ℕ]
    {f : A → B} (r : VerifiedRegion f) (x : A) :
    (opq r).plan.cost x = r.plan.cost x := rfl

def out {A B : Type} [Layout A] [Layout B] [Formalgo.Code A ℕ]
    {f : A → B} (_ : VerifiedRegion f) : Wire (fun y : B => y) := Wire.id B

theorem count_rows {A B : Type} [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] :
    Layout.count (A := List (A × B)) = 1 := rfl

theorem take_left_range (s a b : ℕ) : (List.range' s (a + b)).take a = List.range' s a := by
  rw [← List.range'_append_1]
  exact List.take_left' (by simp)

theorem drop_left_range (s a b : ℕ) : (List.range' s (a + b)).drop a = List.range' (s + a) b := by
  rw [← List.range'_append_1]
  exact List.drop_left' (by simp)

theorem nodup_range1 (s n : ℕ) : (List.range' s n).Nodup := List.nodup_range'

/-- Words3 and Ctx3 aliases, definitionally equal to `Residual.Words3` and `Residual.ResCtx`. -/
abbrev W3 := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
abbrev Ctx3 (S : Type) := BlockStep.Ctx S × W3

/-- Wire builders for reassembling `Ctx3 S`, `Mutable`, and `Loop S`. -/
def wCtx {X S : Type} [Layout X] [Layout S]
    {fS : X → S} {fSc : X → CtxScalars} {fH : X → List BlockHead}
    {fO : X → List ℕ} {fM : X → List CtxMember} {fW : X → W3}
    (wS : Wire fS) (wSc : Wire fSc) (wH : Wire fH) (wO : Wire fO) (wM : Wire fM) (wW : Wire fW) :
    Wire (fun x : X => ((fS x, (fSc x, fH x, (fO x, fM x))), fW x) : X → Ctx3 S) :=
  Wire.pair (Wire.pair wS (Wire.pair wSc (Wire.pair wH (Wire.pair wO wM)))) wW

def wMut {X : Type} [Layout X]
    {fP : X → List Parts} {f12 : X → List ColumnState × ℕ} {f2 : X → List ℕ}
    (wP : Wire fP) (w12 : Wire f12) (w2 : Wire f2) :
    Wire (fun x : X => ((fP x, f12 x), f2 x) : X → Mutable) :=
  Wire.pair (Wire.pair wP w12) w2

/-- Loop state: `(rem, i, bank, (ctx, z), (memLen, table))`. -/
abbrev Loop (S : Type) := ℕ × ℕ × List Parts × (Ctx3 S × Mutable) × (ℕ × List ℕ)

def wLoop {X S : Type} [Layout X] [Layout S]
    {fR fI : X → ℕ} {fB : X → List Parts} {fC : X → Ctx3 S} {fZ : X → Mutable}
    {fML : X → ℕ} {fT : X → List ℕ}
    (wR : Wire fR) (wI : Wire fI) (wB : Wire fB) (wC : Wire fC) (wZ : Wire fZ)
    (wML : Wire fML) (wT : Wire fT) :
    Wire (fun x : X => (fR x, fI x, fB x, (fC x, fZ x), (fML x, fT x)) : X → Loop S) :=
  Wire.pair wR (Wire.pair wI (Wire.pair wB (Wire.pair (Wire.pair wC wZ) (Wire.pair wML wT))))

local macro "wires" : tactic => `(tactic|
  (try simp (config := {zetaDelta := true}) only [out, wCtx, wMut, wLoop, Wire.pair, Wire.fst,
      Wire.snd, Wire.id, Wire.zero, count_pair, List.range_eq_range', take_left_range,
      drop_left_range]
   try simp only [count_nat, count_list, count_rows, List.range'_zero, Nat.add_zero, Nat.zero_add,
      List.append_nil, List.nil_append]
   try simp only [List.nodup_append, nodup_range1, List.mem_append, List.mem_range'_1,
      List.nodup_nil, true_and, and_true]
   repeat' (first | exact nodup_range1 _ _ | apply And.intro | intro _)
   all_goals omega))

theorem inputMetric_le_of_words {A B : Type} [Formalgo.Code A ℕ] [Formalgo.Code B ℕ]
    (a : A) (b : B) (hmem : ∀ w ∈ words a, w ∈ words b)
    (hlen : (words a).length ≤ (words b).length) :
    inputMetric a ≤ inputMetric b :=
  WordMetric.metric_le (fun w hw => le_inputMetric b (hmem w hw))
    (hlen.trans (length_le_inputMetric b))

theorem growth_comp_lin {A B : Type} [Formalgo.Code A ℕ] [Formalgo.Code B ℕ]
    {f : A → B} {g : B → ℕ} (hg : Growth g) (K : ℕ)
    (h : ∀ x, inputMetric (f x) ≤ K * (inputMetric x + 1)) :
    Growth (fun x => g (f x)) := by
  obtain ⟨C, d, hgb⟩ := hg.bound
  refine ⟨C * (K + 1) ^ d, d, fun x => ?_⟩
  have h1 : inputMetric (f x) + 2 ≤ (K + 1) * (inputMetric x + 2) := by
    have := h x; nlinarith
  calc g (f x) ≤ C * (inputMetric (f x) + 2) ^ d := hgb (f x)
    _ ≤ C * ((K + 1) * (inputMetric x + 2)) ^ d :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left h1 d)
    _ = C * (K + 1) ^ d * (inputMetric x + 2) ^ d := by rw [mul_pow]; ring

/-- Sequential composition with an explicit growth proof for the second charge;
does not require `Loader` or `Layout.MetricBound` on intermediate types. -/
noncomputable def seqConst {A B C : Type} [Layout A] [Layout B] [Layout C]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] {f : A → B} {g : B → C}
    (a : VerifiedRegion f) (b : VerifiedRegion g)
    (hg : Growth (fun x : A => b.plan.cost (f x))) :
    VerifiedRegion (fun x : A => g (f x)) := by
  letI := a.growth
  letI := hg
  exact ⟨a.plan.thenDo b.plan, Growth.add, max a.limit b.limit,
    (a.code.raiseLimit (le_max_left _ _)).thenDo (b.code.raiseLimit (le_max_right _ _))⟩

@[simp] theorem seqConst_cost {A B C : Type} [Layout A] [Layout B] [Layout C]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] {f : A → B} {g : B → C}
    (a : VerifiedRegion f) (b : VerifiedRegion g)
    (hg : Growth (fun x : A => b.plan.cost (f x))) (x : A) :
    (seqConst a b hg).plan.cost x = a.plan.cost x + b.plan.cost (f x) := rfl

/-- Wrap a pass `p : PIn → POut` between two wire permutations, without needing
`Loader` or `MetricBound` on the unpacked intermediate type `PIn × Rest`. -/
noncomputable def wrapStage {X Y PIn POut Rest : Type}
    [Layout X] [Layout Y] [Layout PIn] [Layout POut] [Layout Rest]
    [Formalgo.Code X ℕ] [Formalgo.Code PIn ℕ] [Formalgo.Code POut ℕ] [Formalgo.Code Rest ℕ]
    {fIn : X → PIn × Rest} {fOut : POut × Rest → Y} {fp : PIn → POut}
    (wIn : Wire fIn) (hIn : wIn.order.Nodup)
    (p : VerifiedRegion fp)
    (wOut : Wire fOut) (hOut : wOut.order.Nodup)
    (hg : Growth (fun x : X => p.plan.cost (fIn x).1)) :
    VerifiedRegion (fun x : X => fOut (fp (fIn x).1, (fIn x).2)) :=
  seqConst (seqConst (wired wIn hIn) (p.first Rest) hg) (wired wOut hOut)
    (show Growth (fun _ : X => (1 : ℕ)) from inferInstance)

@[simp] theorem wrapStage_cost {X Y PIn POut Rest : Type}
    [Layout X] [Layout Y] [Layout PIn] [Layout POut] [Layout Rest]
    [Formalgo.Code X ℕ] [Formalgo.Code PIn ℕ] [Formalgo.Code POut ℕ] [Formalgo.Code Rest ℕ]
    {fIn : X → PIn × Rest} {fOut : POut × Rest → Y} {fp : PIn → POut}
    (wIn : Wire fIn) (hIn : wIn.order.Nodup)
    (p : VerifiedRegion fp)
    (wOut : Wire fOut) (hOut : wOut.order.Nodup)
    (hg : Growth (fun x : X => p.plan.cost (fIn x).1)) (x : X) :
    (wrapStage wIn hIn p wOut hOut hg).plan.cost x = 1 + p.plan.cost (fIn x).1 + 1 := rfl

def constOneAct (_ : ℕ) : ℕ := 1
noncomputable def constOneRegion : VerifiedRegion constOneAct := verified_action(constOneAct)
@[simp] theorem constOneRegion_cost (n : ℕ) : constOneRegion.plan.cost n = 1 := rfl

noncomputable def zeroProbe (R : Type) [Layout R] : CheckedProbe (fun x : ℕ × R => x.1 = 0) :=
  compile_checked_probe(fun x : ℕ × R => x.1 = 0)

noncomputable def oneProbe (R : Type) [Layout R] : CheckedProbe (fun x : ℕ × R => x.1 = 1) :=
  compile_checked_probe(fun x : ℕ × R => x.1 = 1)

noncomputable def posProbe (R : Type) [Layout R] : CheckedProbe (fun x : ℕ × R => 0 < x.1) :=
  compile_checked_probe(fun x : ℕ × R => 0 < x.1)

/-! ## Target source definitions (definitionally equal to `Word.Residual`) -/

section Source

variable {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S)

def floatQ' (M T S : ℕ) (w : SignedWords) : Option ℚ :=
  if w.2.2 = 0 then some 0
  else if 0 ≤ integer w.2.1 then
    if 2 ^ (integer w.2.1).toNat ≤ M then some (replyValue S w) else none
  else if 2 ^ (-integer w.2.1).toNat ≤ T then some (replyValue S w) else some 0

def rowsAt' (x : Ctx3 S) (i : ℕ) : List CtxMember := Segments.slice x.1.2.2.2 i
def headAt' (x : Ctx3 S) (i : ℕ) : BlockHead := x.1.2.2.1.getD i default
def hQ' (x : Ctx3 S) : ℚ := Engine.RationalWords.decode x.1.2.1.2.2.2.1.1
def alphaQ' (x : Ctx3 S) : ℚ := Engine.RationalWords.decode x.1.2.1.2.2.2.1.2.1
def tauQ' (x : Ctx3 S) : ℚ := Engine.RationalWords.decode x.1.2.1.2.2.2.1.2.2

def factor' (x : Ctx3 S) (z : Mutable) (m : CtxMember) : ℚ :=
  1 + hQ' x * gridVal x.2.1.1 (Storage.read z.1.1 m.1)

def request' (x : Ctx3 S) (z : Mutable) (i : ℕ) : Eval.Request :=
  ((headAt' x i).1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2,
    (rowsAt' x i).map fun m => encode (Engine.RationalWords.decode m.2.1 * factor' x z m))

def calls' (x : Ctx3 S) (z : Mutable) (i : ℕ) : Bool :=
  decide ((headAt' x i).2.1 ≠ 0 ∧ rowsAt' x i ≠ [] ∧
    ∀ m ∈ rowsAt' x i, 1 ≤ (x.2.1.2.1 : ℚ) * factor' x z m)

def decodeReply' (w : W3) (l : ℕ) (y : Eval.Answer) : Option (List ℚ) :=
  match floatQ' w.2.1.1 w.2.1.2.1 w.2.2.2.1 (0, y.1) with
  | none => none
  | some v =>
    if v ≤ (w.1.2.2 : ℚ) then
      (List.range l).mapM fun j => floatQ' w.2.1.1 w.2.1.2.1 w.2.2.2.1 (y.2.getD j default)
    else none

def blockGrad' (x : Ctx3 S) (z : Mutable) (i : ℕ) : Option (List ℚ) :=
  if (headAt' x i).2.1 = 0 ∨ rowsAt' x i = [] then
    some (List.replicate (rowsAt' x i).length 0)
  else if calls' x z i then
    decodeReply' x.2 (rowsAt' x i).length (E.run (x.1.1, request' x z i)).2
  else none

def memberF' (x : Ctx3 S) (z : Mutable) (m : CtxMember) (g : ℚ) : ℚ :=
  let base := Engine.RationalWords.decode m.2.1
  base / (alphaQ' x * hQ' x) *
    (tauQ' x * g + Engine.RationalWords.decode m.2.2.1 -
      Engine.RationalWords.decode m.2.2.2.2 / (base * factor' x z m) -
      Engine.RationalWords.decode m.2.2.2.1)

def blockWrites' (x : Ctx3 S) (z : Mutable) (i : ℕ) : List (ℕ × Parts) :=
  match blockGrad' E x z i with
  | some gs => (rowsAt' x i).mapIdx fun j m =>
      (m.1, SignedRatio.convert x.2.1.1 (encode (memberF' x z m (gs.getD j 0))))
  | none => (rowsAt' x i).map fun m => (m.1, (x.2.2.1.2.2, 0))

def residualF' (y : Ctx3 S × Mutable) : List Parts :=
  (List.range y.1.1.2.2.1.length).foldl
    (fun bank i => (blockWrites' E y.1 y.2 i).foldl (fun b p => b.set p.1 p.2) bank)
    (List.replicate y.2.1.1.length (0, 0))

noncomputable def callCost' (y : Ctx3 S × Mutable) (i : ℕ) : ℕ :=
  if calls' y.1 y.2 i then E.region.plan.cost (y.1.1.1, request' y.1 y.2 i) else 0

/-! ## Evaluator wrapper keeping `Ctx3 S` intact -/

def evalInCtxF (x : Eval.Request × Ctx3 S) : Eval.Answer × Ctx3 S :=
  ((E.run (x.2.1.1, x.1)).2, x.2)

noncomputable def evalInCtx : VerifiedRegion (evalInCtxF E) := by
  let w := Wire.id (Eval.Request × Ctx3 S)
  let wIn := Wire.pair (Wire.pair w.snd.fst.fst w.fst) (Wire.pair w.snd.fst.snd w.snd.snd)
  let w' := Wire.id ((S × Eval.Answer) × (BlockData × W3))
  let wOut := Wire.pair w'.fst.snd (Wire.pair (Wire.pair w'.fst.fst w'.snd.fst) w'.snd.snd)
  have hg : Growth (fun x : Eval.Request × Ctx3 S => E.region.plan.cost (x.2.1.1, x.1)) :=
    growth_comp_lin E.region.growth 1 fun x => by
      have hm := inputMetric_le_of_words (x.2.1.1, x.1) x
        (fun u hu => by
          change u ∈ words x.2.1.1 ++ words x.1 at hu
          change u ∈ words x.1 ++ ((words x.2.1.1 ++ words x.2.1.2) ++ words x.2.2)
          simp only [List.mem_append] at hu ⊢
          tauto)
        (by
          change (words x.2.1.1 ++ words x.1).length ≤
            (words x.1 ++ ((words x.2.1.1 ++ words x.2.1.2) ++ words x.2.2)).length
          simp only [List.length_append]; omega)
      omega
  exact (wrapStage wIn (by wires) E.region wOut (by wires) hg).congr (fun x => by
    change ((E.run (x.2.1.1, x.1)).2, (((E.run (x.2.1.1, x.1)).1, x.2.1.2), x.2.2)) = _
    rw [E.keeps]; rfl)

@[simp] theorem evalInCtx_cost (x : Eval.Request × Ctx3 S) :
    (evalInCtx E).plan.cost x = E.region.plan.cost (x.2.1.1, x.1) + 2 := by
  change 1 + E.region.plan.cost (x.2.1.1, x.1) + 1 = _
  omega

/-! ## Stages of one block -/

/-- Branch-1 state: `(flag, (bid, st, len), loop)`. -/
abbrev B1State (S : Type) := ℕ × (ℕ × ℕ × ℕ) × Loop S

/-- Branch-3 state: `(replyOk, answer, (bid, st, len), loop)`. -/
abbrev B3State (S : Type) := ℕ × Eval.Answer × (ℕ × ℕ × ℕ) × Loop S

/-- Stage 1: compute block slice descriptor `(skipFlag, (bid, st, len), y)`. -/
noncomputable def stSlice :
    VerifiedRegion (fun y : Loop S =>
      let res := (sliceAct (y.2.1, y.2.2.2.1.1.1.2.2.1, y.2.2.2.1.1.1.2.2.2.1, y.2.2.2.2.1)).2
      (res.2.2.2.2, (res.1, res.2.2.1, res.2.2.2.1), y) : Loop S → B1State S) := by
  let w := Wire.id (Loop S)
  let c := w.snd.snd.snd.fst.fst
  let wIn := Wire.pair
    (Wire.pair w.snd.fst (Wire.pair c.fst.snd.snd.fst
      (Wire.pair c.fst.snd.snd.snd.fst w.snd.snd.snd.snd.fst)))
    (Wire.pair w.fst (Wire.pair w.snd.fst (Wire.pair w.snd.snd.fst
      (Wire.pair (Wire.pair c.fst.fst (Wire.pair c.fst.snd.fst
        (Wire.pair c.fst.snd.snd.snd.snd c.snd)))
      (Wire.pair w.snd.snd.snd.fst.snd w.snd.snd.snd.snd)))))
  let w' := Wire.id (((List BlockHead × List ℕ) × SliceOut) ×
    (ℕ × ℕ × List Parts × ((S × CtxScalars × List CtxMember × W3) × Mutable × (ℕ × List ℕ))))
  let r := w'.snd
  let cParts := r.snd.snd.snd.fst
  let ctx := wCtx cParts.fst cParts.snd.fst w'.fst.fst.fst w'.fst.fst.snd
    cParts.snd.snd.fst cParts.snd.snd.snd
  let lp := wLoop r.fst r.snd.fst r.snd.snd.fst ctx r.snd.snd.snd.snd.fst
    r.snd.snd.snd.snd.snd.fst r.snd.snd.snd.snd.snd.snd
  let wOut := Wire.pair w'.fst.snd.snd.snd.snd.snd
    (Wire.pair (Wire.pair w'.fst.snd.fst (Wire.pair w'.fst.snd.snd.snd.fst
      w'.fst.snd.snd.snd.snd.fst)) lp)
  exact (wrapStage wIn (by wires) sliceRegion wOut (by wires)
    (show Growth (fun _ : Loop S => (1 : ℕ)) from inferInstance)).congr (fun _ => rfl)

@[simp] theorem stSlice_cost (y : Loop S) : (stSlice (S := S)).plan.cost y = 3 := rfl

/-- Stage 2 (else branch): zero-gradient `memberF` write for skipped/non-load blocks. -/
noncomputable def stZeroWrite :
    VerifiedRegion (fun x : B1State S =>
      let y := x.2.2
      let zi : ZeroWriteIn := (x.2.1.2.1, x.2.1.2.2, y.2.2.2.1.1.2.1.1,
        y.2.2.2.1.1.1.2.1.2.2.2.1, y.2.2.2.1.1.1.2.2.2.2, y.2.2.2.1.2.1.1)
      (y.1, y.2.1, (List.range x.2.1.2.2).foldl (zeroWriteStep zi) y.2.2.1,
        y.2.2.2.1, y.2.2.2.2) : B1State S → Loop S) := by
  let w := Wire.id (B1State S)
  let lp := w.snd.snd
  let c := lp.snd.snd.snd.fst.fst
  let z := lp.snd.snd.snd.fst.snd
  let zi := Wire.pair w.snd.fst.snd.fst (Wire.pair w.snd.fst.snd.snd
    (Wire.pair c.snd.fst.fst (Wire.pair c.fst.snd.fst.snd.snd.snd.fst
      (Wire.pair c.fst.snd.snd.snd.snd z.fst.fst))))
  let wIn := Wire.pair (Wire.pair zi lp.snd.snd.fst)
    (Wire.pair lp.fst (Wire.pair lp.snd.fst
      (Wire.pair (Wire.pair c.fst.fst (Wire.pair c.fst.snd.fst
        (Wire.pair c.fst.snd.snd.fst (Wire.pair c.fst.snd.snd.snd.fst c.snd))))
      (Wire.pair (Wire.pair z.fst.snd z.snd) lp.snd.snd.snd.snd))))
  let w' := Wire.id ((ZeroWriteIn × List Parts) ×
    (ℕ × ℕ × ((S × CtxScalars × List BlockHead × List ℕ × W3) ×
      ((List ColumnState × ℕ) × List ℕ) × (ℕ × List ℕ))))
  let r := w'.snd
  let cParts := r.snd.snd.fst
  let ctx := wCtx cParts.fst cParts.snd.fst cParts.snd.snd.fst cParts.snd.snd.snd.fst
    w'.fst.fst.snd.snd.snd.snd.fst cParts.snd.snd.snd.snd
  let mutW := wMut w'.fst.fst.snd.snd.snd.snd.snd r.snd.snd.snd.fst.fst r.snd.snd.snd.fst.snd
  let wOut := wLoop r.fst r.snd.fst w'.fst.snd ctx mutW
    r.snd.snd.snd.snd.fst r.snd.snd.snd.snd.snd
  have hg : Growth (fun x : B1State S => 13 * x.2.1.2.2 + 3) := by
    letI : Growth (fun x : B1State S => x.2.1.2.2) := inferInstance
    letI : Growth (fun x : B1State S => 13 * x.2.1.2.2) := Growth.mul (f := fun _ => 13)
    exact Growth.add (g := fun _ => 3)
  exact (wrapStage wIn (by wires) zeroWriteRegion wOut (by wires)
    (Growth.of_le (g := fun x : B1State S => 13 * x.2.1.2.2 + 3) (fun x => by
      rw [zeroWriteRegion_cost]; exact le_rfl))).congr (fun _ => rfl)

@[simp] theorem stZeroWrite_cost (x : B1State S) :
    (stZeroWrite (S := S)).plan.cost x = 13 * x.2.1.2.2 + 5 := by
  change 1 + zeroWriteRegion.plan.cost _ + 1 = _
  rw [zeroWriteRegion_cost]; unfold zeroWriteWork; dsimp only; omega

/-- Stage 2a: margin check over `k ∈ range len` starting from `1`. -/
noncomputable def stMargin [Loader (Ctx3 S)] [Layout.MetricBound (Ctx3 S)] :
    VerifiedRegion (fun x : B1State S =>
      let y := x.2.2
      let mi : MarginIn := (x.2.1.2.1, x.2.1.2.2, y.2.2.2.1.1.2.1.1, y.2.2.2.1.1.2.1.2.1,
        y.2.2.2.1.1.1.2.1.2.2.2.1.1, y.2.2.2.1.1.1.2.2.2.2, y.2.2.2.1.2.1.1)
      ((List.range x.2.1.2.2).foldl (marginStep mi) 1, x.2.1, y) : B1State S → B1State S) := by
  let sSet1 : VerifiedRegion (fun x : B1State S => (1, x.2)) :=
    constOneRegion.first ((ℕ × ℕ × ℕ) × Loop S)
  let w := Wire.id (B1State S)
  let lp := w.snd.snd
  let c := lp.snd.snd.snd.fst.fst
  let z := lp.snd.snd.snd.fst.snd
  let mi := Wire.pair w.snd.fst.snd.fst (Wire.pair w.snd.fst.snd.snd
    (Wire.pair c.snd.fst.fst (Wire.pair c.snd.fst.snd.fst
      (Wire.pair c.fst.snd.fst.snd.snd.snd.fst.fst
        (Wire.pair c.fst.snd.snd.snd.snd z.fst.fst)))))
  let wIn := Wire.pair (Wire.pair mi w.fst)
    (Wire.pair w.snd.fst (Wire.pair lp.fst (Wire.pair lp.snd.fst (Wire.pair lp.snd.snd.fst
      (Wire.pair (Wire.pair c.fst.fst (Wire.pair c.fst.snd.fst
        (Wire.pair c.fst.snd.snd.fst (Wire.pair c.fst.snd.snd.snd.fst c.snd))))
      (Wire.pair (Wire.pair z.fst.snd z.snd) lp.snd.snd.snd.snd))))))
  let w' := Wire.id ((MarginIn × ℕ) ×
    ((ℕ × ℕ × ℕ) × ℕ × ℕ × List Parts ×
      ((S × CtxScalars × List BlockHead × List ℕ × W3) ×
        ((List ColumnState × ℕ) × List ℕ) × (ℕ × List ℕ))))
  let r := w'.snd
  let cParts := r.snd.snd.snd.snd.fst
  let ctx := wCtx cParts.fst cParts.snd.fst cParts.snd.snd.fst cParts.snd.snd.snd.fst
    w'.fst.fst.snd.snd.snd.snd.snd.fst cParts.snd.snd.snd.snd
  let mutW := wMut w'.fst.fst.snd.snd.snd.snd.snd.snd
    r.snd.snd.snd.snd.snd.fst.fst r.snd.snd.snd.snd.snd.fst.snd
  let lpOut := wLoop r.snd.fst r.snd.snd.fst r.snd.snd.snd.fst ctx mutW
    r.snd.snd.snd.snd.snd.snd.fst r.snd.snd.snd.snd.snd.snd.snd
  let wOut := Wire.pair w'.fst.snd (Wire.pair r.fst lpOut)
  have hg : Growth (fun x : B1State S => 4 * x.2.1.2.2 + 3) := by
    letI : Growth (fun x : B1State S => x.2.1.2.2) := inferInstance
    letI : Growth (fun x : B1State S => 4 * x.2.1.2.2) := Growth.mul (f := fun _ => 4)
    exact Growth.add (g := fun _ => 3)
  let sFold := wrapStage wIn (by wires) marginRegion wOut (by wires)
    (Growth.of_le (g := fun x : B1State S => 4 * x.2.1.2.2 + 3) (fun _ => le_rfl))
  exact (sSet1.thenDo sFold).congr (fun _ => rfl)

@[simp] theorem stMargin_cost [Loader (Ctx3 S)] [Layout.MetricBound (Ctx3 S)] (x : B1State S) :
    (stMargin (S := S)).plan.cost x = 4 * x.2.1.2.2 + 6 := by
  change 1 + (1 + (4 * x.2.1.2.2 + 3) + 1) = _
  omega

/-- Stage 2b (else branch): sentinel write for margin-flagged blocks. -/
noncomputable def stSentinel :
    VerifiedRegion (fun x : B1State S =>
      let y := x.2.2
      let si : SentinelIn := (x.2.1.2.1, x.2.1.2.2, y.2.2.2.1.1.2.2.1.2.2,
        y.2.2.2.1.1.1.2.2.2.2)
      (y.1, y.2.1, (List.range x.2.1.2.2).foldl (sentinelStep si) y.2.2.1,
        y.2.2.2.1, y.2.2.2.2) : B1State S → Loop S) := by
  let w := Wire.id (B1State S)
  let lp := w.snd.snd
  let c := lp.snd.snd.snd.fst.fst
  let si := Wire.pair w.snd.fst.snd.fst (Wire.pair w.snd.fst.snd.snd
    (Wire.pair c.snd.snd.fst.snd.snd c.fst.snd.snd.snd.snd))
  let wIn := Wire.pair (Wire.pair si lp.snd.snd.fst)
    (Wire.pair lp.fst (Wire.pair lp.snd.fst
      (Wire.pair (Wire.pair c.fst.fst (Wire.pair c.fst.snd.fst
        (Wire.pair c.fst.snd.snd.fst (Wire.pair c.fst.snd.snd.snd.fst c.snd))))
      (Wire.pair lp.snd.snd.snd.fst.snd lp.snd.snd.snd.snd))))
  let w' := Wire.id ((SentinelIn × List Parts) ×
    (ℕ × ℕ × ((S × CtxScalars × List BlockHead × List ℕ × W3) × Mutable × (ℕ × List ℕ))))
  let r := w'.snd
  let cParts := r.snd.snd.fst
  let ctx := wCtx cParts.fst cParts.snd.fst cParts.snd.snd.fst cParts.snd.snd.snd.fst
    w'.fst.fst.snd.snd.snd cParts.snd.snd.snd.snd
  let wOut := wLoop r.fst r.snd.fst w'.fst.snd ctx r.snd.snd.snd.fst
    r.snd.snd.snd.snd.fst r.snd.snd.snd.snd.snd
  have hg : Growth (fun x : B1State S => 4 * x.2.1.2.2 + 3) := by
    letI : Growth (fun x : B1State S => x.2.1.2.2) := inferInstance
    letI : Growth (fun x : B1State S => 4 * x.2.1.2.2) := Growth.mul (f := fun _ => 4)
    exact Growth.add (g := fun _ => 3)
  exact (wrapStage wIn (by wires) sentinelRegion wOut (by wires)
    (Growth.of_le (g := fun x : B1State S => 4 * x.2.1.2.2 + 3) (fun _ => le_rfl))).congr
    (fun _ => rfl)

@[simp] theorem stSentinel_cost (x : B1State S) :
    (stSentinel (S := S)).plan.cost x = 4 * x.2.1.2.2 + 5 := by
  change 1 + (4 * x.2.1.2.2 + 3) + 1 = _
  omega

/-- Stage 3a: build raw unreduced request coordinates. -/
noncomputable def stRawReq :
    VerifiedRegion (fun x : B1State S =>
      let y := x.2.2
      let ri : RawReqIn := (x.2.1.2.1, x.2.1.2.2, y.2.2.2.1.1.2.1.1,
        y.2.2.2.1.1.1.2.1.2.2.2.1.1, y.2.2.2.1.1.1.2.2.2.2, y.2.2.2.1.2.1.1)
      ((List.range x.2.1.2.2).map (rawReqEntry ri), x.2.1, y) :
      B1State S → List Ratio × (ℕ × ℕ × ℕ) × Loop S) := by
  let w := Wire.id (B1State S)
  let lp := w.snd.snd
  let c := lp.snd.snd.snd.fst.fst
  let z := lp.snd.snd.snd.fst.snd
  let ri := Wire.pair w.snd.fst.snd.fst (Wire.pair w.snd.fst.snd.snd
    (Wire.pair c.snd.fst.fst (Wire.pair c.fst.snd.fst.snd.snd.snd.fst.fst
      (Wire.pair c.fst.snd.snd.snd.snd z.fst.fst))))
  let wIn := Wire.pair ri
    (Wire.pair w.snd.fst (Wire.pair lp.fst (Wire.pair lp.snd.fst (Wire.pair lp.snd.snd.fst
      (Wire.pair (Wire.pair c.fst.fst (Wire.pair c.fst.snd.fst
        (Wire.pair c.fst.snd.snd.fst (Wire.pair c.fst.snd.snd.snd.fst c.snd))))
      (Wire.pair (Wire.pair z.fst.snd z.snd) lp.snd.snd.snd.snd))))))
  let w' := Wire.id ((RawReqIn × List Ratio) ×
    ((ℕ × ℕ × ℕ) × ℕ × ℕ × List Parts ×
      ((S × CtxScalars × List BlockHead × List ℕ × W3) ×
        ((List ColumnState × ℕ) × List ℕ) × (ℕ × List ℕ))))
  let r := w'.snd
  let cParts := r.snd.snd.snd.snd.fst
  let ctx := wCtx cParts.fst cParts.snd.fst cParts.snd.snd.fst cParts.snd.snd.snd.fst
    w'.fst.fst.snd.snd.snd.snd.fst cParts.snd.snd.snd.snd
  let mutW := wMut w'.fst.fst.snd.snd.snd.snd.snd
    r.snd.snd.snd.snd.snd.fst.fst r.snd.snd.snd.snd.snd.fst.snd
  let lpOut := wLoop r.snd.fst r.snd.snd.fst r.snd.snd.snd.fst ctx mutW
    r.snd.snd.snd.snd.snd.snd.fst r.snd.snd.snd.snd.snd.snd.snd
  let wOut := Wire.pair w'.fst.snd (Wire.pair r.fst lpOut)
  have hg : Growth (fun x : B1State S => 3 * x.2.1.2.2 + 4) := by
    letI : Growth (fun x : B1State S => x.2.1.2.2) := inferInstance
    letI : Growth (fun x : B1State S => 3 * x.2.1.2.2) := Growth.mul (f := fun _ => 3)
    exact Growth.add (g := fun _ => 4)
  exact (wrapStage wIn (by wires) rawReqRegion wOut (by wires)
    (Growth.of_le (g := fun x : B1State S => 3 * x.2.1.2.2 + 4) (fun _ => le_rfl))).congr
    (fun _ => rfl)

@[simp] theorem stRawReq_cost (x : B1State S) :
    (stRawReq (S := S)).plan.cost x = 3 * x.2.1.2.2 + 6 := by
  change 1 + (3 * x.2.1.2.2 + 4) + 1 = _
  omega

/-- Stage 3b: reduce request coordinates in place. -/
noncomputable def stReduce :
    VerifiedRegion (fun x : List Ratio × (ℕ × ℕ × ℕ) × Loop S =>
      (x.1.map reduce, x.2)) :=
  reduceListRegion.first ((ℕ × ℕ × ℕ) × Loop S)

@[simp] theorem stReduce_cost (x : List Ratio × (ℕ × ℕ × ℕ) × Loop S) :
    (stReduce (S := S)).plan.cost x = reduceListRegion.plan.cost x.1 := rfl

/-- Stage 3c: call the evaluator via `evalInCtx E`. -/
noncomputable def stEval :
    VerifiedRegion (fun x : List Ratio × (ℕ × ℕ × ℕ) × Loop S =>
      let y := x.2.2
      let w3 := y.2.2.2.1.1.2
      let req : Eval.Request := (x.2.1.1, w3.2.2.1, w3.2.2.2.1, w3.2.2.2.2, x.1)
      ((E.run (y.2.2.2.1.1.1.1, req)).2, x.2.1, y) :
      List Ratio × (ℕ × ℕ × ℕ) × Loop S → Eval.Answer × (ℕ × ℕ × ℕ) × Loop S) := by
  let w := Wire.id (List Ratio × (ℕ × ℕ × ℕ) × Loop S)
  let lp := w.snd.snd
  let c := lp.snd.snd.snd.fst.fst
  let req := Wire.pair w.snd.fst.fst (Wire.pair c.snd.snd.snd.fst
    (Wire.pair c.snd.snd.snd.snd.fst (Wire.pair c.snd.snd.snd.snd.snd w.fst)))
  let wIn := Wire.pair (Wire.pair req c)
    (Wire.pair w.snd.fst (Wire.pair lp.fst (Wire.pair lp.snd.fst (Wire.pair lp.snd.snd.fst
      (Wire.pair lp.snd.snd.snd.fst.snd lp.snd.snd.snd.snd)))))
  let w' := Wire.id ((Eval.Answer × Ctx3 S) ×
    ((ℕ × ℕ × ℕ) × ℕ × ℕ × List Parts × Mutable × (ℕ × List ℕ)))
  let r := w'.snd
  let lpOut := wLoop r.snd.fst r.snd.snd.fst r.snd.snd.snd.fst w'.fst.snd
    r.snd.snd.snd.snd.fst r.snd.snd.snd.snd.snd.fst r.snd.snd.snd.snd.snd.snd
  let wOut := Wire.pair w'.fst.fst (Wire.pair r.fst lpOut)
  have hg : Growth (fun x : List Ratio × (ℕ × ℕ × ℕ) × Loop S =>
      (evalInCtx E).plan.cost
        ((x.2.1.1, x.2.2.2.2.2.1.1.2.2.2.1, x.2.2.2.2.2.1.1.2.2.2.2.1,
          x.2.2.2.2.2.1.1.2.2.2.2.2, x.1), x.2.2.2.2.2.1.1)) :=
    growth_comp_lin (evalInCtx E).growth 5 fun x => by
      have hmem : ∀ u ∈ words ((x.2.1.1, x.2.2.2.2.2.1.1.2.2.2.1, x.2.2.2.2.2.1.1.2.2.2.2.1,
          x.2.2.2.2.2.1.1.2.2.2.2.2, x.1), x.2.2.2.2.2.1.1), u ∈ words x := by
        intro u hu
        change u ∈ ([x.2.1.1] ++ ([x.2.2.2.2.2.1.1.2.2.2.1] ++ ([x.2.2.2.2.2.1.1.2.2.2.2.1] ++
          ([x.2.2.2.2.2.1.1.2.2.2.2.2] ++ words x.1)))) ++ words x.2.2.2.2.2.1.1 at hu
        change u ∈ words x.1 ++ (([x.2.1.1] ++ ([x.2.1.2.1] ++ [x.2.1.2.2])) ++
          ([x.2.2.1] ++ ([x.2.2.2.1] ++ (words x.2.2.2.2.1 ++
            ((words x.2.2.2.2.2.1.1 ++ words x.2.2.2.2.2.1.2) ++
              words x.2.2.2.2.2.2)))))
        simp only [List.mem_append, List.mem_singleton] at hu ⊢
        rcases hu with (((rfl | (rfl | (rfl | (rfl | h1)))) | hc))
        · right; left; left; rfl
        · right; right; right; right; right; left; left
          change x.2.2.2.2.2.1.1.2.2.2.1 ∈ words x.2.2.2.2.2.1.1.1 ++ words x.2.2.2.2.2.1.1.2
          simp only [List.mem_append]; right
          change x.2.2.2.2.2.1.1.2.2.2.1 ∈ words x.2.2.2.2.2.1.1.2.1 ++
            (words x.2.2.2.2.2.1.1.2.2.1 ++ ([x.2.2.2.2.2.1.1.2.2.2.1] ++ _))
          simp
        · right; right; right; right; right; left; left
          change x.2.2.2.2.2.1.1.2.2.2.2.1 ∈ words x.2.2.2.2.2.1.1.1 ++ words x.2.2.2.2.2.1.1.2
          simp only [List.mem_append]; right
          change x.2.2.2.2.2.1.1.2.2.2.2.1 ∈ words x.2.2.2.2.2.1.1.2.1 ++
            (words x.2.2.2.2.2.1.1.2.2.1 ++ ([x.2.2.2.2.2.1.1.2.2.2.1] ++
              ([x.2.2.2.2.2.1.1.2.2.2.2.1] ++ _)))
          simp
        · right; right; right; right; right; left; left
          change x.2.2.2.2.2.1.1.2.2.2.2.2 ∈ words x.2.2.2.2.2.1.1.1 ++ words x.2.2.2.2.2.1.1.2
          simp only [List.mem_append]; right
          change x.2.2.2.2.2.1.1.2.2.2.2.2 ∈ words x.2.2.2.2.2.1.1.2.1 ++
            (words x.2.2.2.2.2.1.1.2.2.1 ++ ([x.2.2.2.2.2.1.1.2.2.2.1] ++
              ([x.2.2.2.2.2.1.1.2.2.2.2.1] ++ [x.2.2.2.2.2.1.1.2.2.2.2.2])))
          simp
        · left; exact h1
        · right; right; right; right; right; left; left; exact hc
      have hlen : (words ((x.2.1.1, x.2.2.2.2.2.1.1.2.2.2.1, x.2.2.2.2.2.1.1.2.2.2.2.1,
          x.2.2.2.2.2.1.1.2.2.2.2.2, x.1), x.2.2.2.2.2.1.1)).length ≤ (words x).length + 4 := by
        change ([x.2.1.1] ++ ([x.2.2.2.2.2.1.1.2.2.2.1] ++ ([x.2.2.2.2.2.1.1.2.2.2.2.1] ++
          ([x.2.2.2.2.2.1.1.2.2.2.2.2] ++ words x.1))) ++ words x.2.2.2.2.2.1.1).length ≤
          (words x.1 ++ (([x.2.1.1] ++ ([x.2.1.2.1] ++ [x.2.1.2.2])) ++
            ([x.2.2.1] ++ ([x.2.2.2.1] ++ (words x.2.2.2.2.1 ++
              ((words x.2.2.2.2.2.1.1 ++ words x.2.2.2.2.2.1.2) ++
                words x.2.2.2.2.2.2)))))).length + 4
        simp only [List.length_append, List.length_singleton]
        omega
      refine WordMetric.metric_le
        (fun u hu => (le_inputMetric x (hmem u hu)).trans (by omega)) ?_
      have hxl : (words x).length ≤ inputMetric x := length_le_inputMetric x
      change (words ((x.2.1.1, x.2.2.2.2.2.1.1.2.2.2.1, x.2.2.2.2.2.1.1.2.2.2.2.1,
          x.2.2.2.2.2.1.1.2.2.2.2.2, x.1), x.2.2.2.2.2.1.1)).length ≤ _
      omega
  exact (wrapStage wIn (by wires) (evalInCtx E) wOut (by wires) hg).congr (fun _ => rfl)

@[simp] theorem stEval_cost (x : List Ratio × (ℕ × ℕ × ℕ) × Loop S) :
    (stEval E).plan.cost x =
      E.region.plan.cost (x.2.2.2.2.2.1.1.1.1,
        (x.2.1.1, x.2.2.2.2.2.1.1.2.2.2.1, x.2.2.2.2.2.1.1.2.2.2.2.1,
          x.2.2.2.2.2.1.1.2.2.2.2.2, x.1)) + 4 := by
  unfold stEval
  simp only [VerifiedRegion.congr_cost, wrapStage_cost, evalInCtx_cost]
  omega

/-- Stage 3d: value check on `ans.1`. -/
noncomputable def stValCheck :
    VerifiedRegion (fun x : Eval.Answer × (ℕ × ℕ × ℕ) × Loop S =>
      let y := x.2.2
      let w3 := y.2.2.2.1.1.2
      ((valCheckAct (w3.2.1.1, w3.2.1.2.1, w3.2.2.2.1, w3.1.2.2, x.1.1, y.2.2.2.2.2)).2,
        x.1, x.2.1, y) :
      Eval.Answer × (ℕ × ℕ × ℕ) × Loop S → B3State S) := by
  let w := Wire.id (Eval.Answer × (ℕ × ℕ × ℕ) × Loop S)
  let lp := w.snd.snd
  let w3 := lp.snd.snd.snd.fst.fst.snd
  let vi := Wire.pair w3.snd.fst.fst (Wire.pair w3.snd.fst.snd.fst
    (Wire.pair w3.snd.snd.snd.fst (Wire.pair w3.fst.snd.snd
      (Wire.pair w.fst.fst lp.snd.snd.snd.snd.snd))))
  let wIn := Wire.pair vi
    (Wire.pair w.fst (Wire.pair w.snd.fst
      (Wire.pair lp.fst (Wire.pair lp.snd.fst (Wire.pair lp.snd.snd.fst
        (Wire.pair lp.snd.snd.snd.fst lp.snd.snd.snd.snd.fst))))))
  let w' := Wire.id ((List ℕ × ℕ) ×
    (Eval.Answer × (ℕ × ℕ × ℕ) × ℕ × ℕ × List Parts × (Ctx3 S × Mutable) × ℕ))
  let r := w'.snd
  let lpOut := wLoop r.snd.snd.fst r.snd.snd.snd.fst r.snd.snd.snd.snd.fst
    r.snd.snd.snd.snd.snd.fst.fst r.snd.snd.snd.snd.snd.fst.snd
    r.snd.snd.snd.snd.snd.snd w'.fst.fst
  let wOut := Wire.pair w'.fst.snd (Wire.pair r.fst (Wire.pair r.snd.fst lpOut))
  exact (wrapStage wIn (by wires) valCheckRegion wOut (by wires)
    (show Growth (fun _ : Eval.Answer × (ℕ × ℕ × ℕ) × Loop S => (1 : ℕ)) from inferInstance)).congr
    (fun _ => rfl)

@[simp] theorem stValCheck_cost (x : Eval.Answer × (ℕ × ℕ × ℕ) × Loop S) :
    (stValCheck (S := S)).plan.cost x = 3 := rfl

/-- Stage 3e: gradient entries check over `k ∈ range len`, seeded with `ok0`. -/
noncomputable def stGradCheck :
    VerifiedRegion (fun x : B3State S =>
      let y := x.2.2.2
      let gi : GradCheckIn := (x.2.2.1.2.2, y.2.2.2.1.1.2.2.1.1, y.2.2.2.2.2, x.2.1.2)
      ((List.range x.2.2.1.2.2).foldl (gradCheckStep gi) x.1, x.2.1, x.2.2.1, y) :
      B3State S → B3State S) := by
  let w := Wire.id (B3State S)
  let lp := w.snd.snd.snd
  let w3 := lp.snd.snd.snd.fst.fst.snd
  let gi := Wire.pair w.snd.snd.fst.snd.snd (Wire.pair w3.snd.fst.fst
    (Wire.pair lp.snd.snd.snd.snd.snd w.snd.fst.snd))
  let wIn := Wire.pair (Wire.pair gi w.fst)
    (Wire.pair w.snd.fst.fst (Wire.pair w.snd.snd.fst
      (Wire.pair lp.fst (Wire.pair lp.snd.fst (Wire.pair lp.snd.snd.fst
        (Wire.pair lp.snd.snd.snd.fst lp.snd.snd.snd.snd.fst))))))
  let w' := Wire.id ((GradCheckIn × ℕ) ×
    ((Parts × ℕ) × (ℕ × ℕ × ℕ) × ℕ × ℕ × List Parts × (Ctx3 S × Mutable) × ℕ))
  let r := w'.snd
  let ans := Wire.pair r.fst w'.fst.fst.snd.snd.snd
  let lpOut := wLoop r.snd.snd.fst r.snd.snd.snd.fst r.snd.snd.snd.snd.fst
    r.snd.snd.snd.snd.snd.fst.fst r.snd.snd.snd.snd.snd.fst.snd
    r.snd.snd.snd.snd.snd.snd w'.fst.fst.snd.snd.fst
  let wOut := Wire.pair w'.fst.snd (Wire.pair ans (Wire.pair r.snd.fst lpOut))
  have hg : Growth (fun x : B3State S => 4 * x.2.2.1.2.2 + 3) := by
    letI : Growth (fun x : B3State S => x.2.2.1.2.2) := inferInstance
    letI : Growth (fun x : B3State S => 4 * x.2.2.1.2.2) := Growth.mul (f := fun _ => 4)
    exact Growth.add (g := fun _ => 3)
  exact (wrapStage wIn (by wires) gradCheckRegion wOut (by wires)
    (Growth.of_le (g := fun x : B3State S => 4 * x.2.2.1.2.2 + 3) (fun _ => le_rfl))).congr
    (fun _ => rfl)

@[simp] theorem stGradCheck_cost (x : B3State S) :
    (stGradCheck (S := S)).plan.cost x = 4 * x.2.2.1.2.2 + 5 := by
  change 1 + (4 * x.2.2.1.2.2 + 3) + 1 = _
  omega

/-- Stage 3f (then branch): write decoded-gradient `memberF` estimates. -/
noncomputable def stGradWrite :
    VerifiedRegion (fun x : B3State S =>
      let y := x.2.2.2
      let w3 := y.2.2.2.1.1.2
      let gwi : GradWriteIn := (x.2.2.1.2.1, x.2.2.1.2.2, w3.1.1,
        (w3.2.1.1, w3.2.1.2.1, w3.2.2.2.1), y.2.2.2.1.1.1.2.1.2.2.2.1,
        y.2.2.2.2.2, y.2.2.2.1.1.1.2.2.2.2, y.2.2.2.1.2.1.1, x.2.1.2)
      (y.1, y.2.1, (List.range x.2.2.1.2.2).foldl (gradWriteStep gwi) y.2.2.1,
        y.2.2.2.1, y.2.2.2.2) : B3State S → Loop S) := by
  let w := Wire.id (B3State S)
  let lp := w.snd.snd.snd
  let c := lp.snd.snd.snd.fst.fst
  let z := lp.snd.snd.snd.fst.snd
  let w3 := c.snd
  let gwi := Wire.pair w.snd.snd.fst.snd.fst (Wire.pair w.snd.snd.fst.snd.snd
    (Wire.pair w3.fst.fst (Wire.pair (Wire.pair w3.snd.fst.fst
      (Wire.pair w3.snd.fst.snd.fst w3.snd.snd.snd.fst))
      (Wire.pair c.fst.snd.fst.snd.snd.snd.fst
        (Wire.pair lp.snd.snd.snd.snd.snd (Wire.pair c.fst.snd.snd.snd.snd
          (Wire.pair z.fst.fst w.snd.fst.snd)))))))
  let wIn := Wire.pair (Wire.pair gwi lp.snd.snd.fst)
    (Wire.pair lp.fst (Wire.pair lp.snd.fst
      (Wire.pair (Wire.pair c.fst.fst (Wire.pair c.fst.snd.fst
        (Wire.pair c.fst.snd.snd.fst (Wire.pair c.fst.snd.snd.snd.fst c.snd))))
      (Wire.pair (Wire.pair z.fst.snd z.snd) lp.snd.snd.snd.snd.fst))))
  let w' := Wire.id ((GradWriteIn × List Parts) ×
    (ℕ × ℕ × ((S × CtxScalars × List BlockHead × List ℕ × W3) ×
      ((List ColumnState × ℕ) × List ℕ) × ℕ)))
  let r := w'.snd
  let cParts := r.snd.snd.fst
  let ctx := wCtx cParts.fst cParts.snd.fst cParts.snd.snd.fst cParts.snd.snd.snd.fst
    w'.fst.fst.snd.snd.snd.snd.snd.snd.fst cParts.snd.snd.snd.snd
  let mutW := wMut w'.fst.fst.snd.snd.snd.snd.snd.snd.snd.fst
    r.snd.snd.snd.fst.fst r.snd.snd.snd.fst.snd
  let wOut := wLoop r.fst r.snd.fst w'.fst.snd ctx mutW
    r.snd.snd.snd.snd w'.fst.fst.snd.snd.snd.snd.snd.fst
  have hg : Growth (fun x : B3State S => 13 * x.2.2.1.2.2 + 3) := by
    letI : Growth (fun x : B3State S => x.2.2.1.2.2) := inferInstance
    letI : Growth (fun x : B3State S => 13 * x.2.2.1.2.2) := Growth.mul (f := fun _ => 13)
    exact Growth.add (g := fun _ => 3)
  exact (wrapStage wIn (by wires) gradWriteRegion wOut (by wires)
    (Growth.of_le (g := fun x : B3State S => 13 * x.2.2.1.2.2 + 3) (fun x => by
      rw [gradWriteRegion_cost]; exact le_rfl))).congr (fun _ => rfl)

@[simp] theorem stGradWrite_cost (x : B3State S) :
    (stGradWrite (S := S)).plan.cost x = 13 * x.2.2.1.2.2 + 5 := by
  change 1 + gradWriteRegion.plan.cost _ + 1 = _
  rw [gradWriteRegion_cost]; unfold gradWriteWork; dsimp only; omega

/-- Stage 3f (else branch): sentinel write for reply-flagged blocks. -/
noncomputable def stSentinel3 :
    VerifiedRegion (fun x : B3State S =>
      let y := x.2.2.2
      let si : SentinelIn := (x.2.2.1.2.1, x.2.2.1.2.2, y.2.2.2.1.1.2.2.1.2.2,
        y.2.2.2.1.1.1.2.2.2.2)
      (y.1, y.2.1, (List.range x.2.2.1.2.2).foldl (sentinelStep si) y.2.2.1,
        y.2.2.2.1, y.2.2.2.2) : B3State S → Loop S) := by
  let w := Wire.id (B3State S)
  let lp := w.snd.snd.snd
  let c := lp.snd.snd.snd.fst.fst
  let si := Wire.pair w.snd.snd.fst.snd.fst (Wire.pair w.snd.snd.fst.snd.snd
    (Wire.pair c.snd.snd.fst.snd.snd c.fst.snd.snd.snd.snd))
  let wIn := Wire.pair (Wire.pair si lp.snd.snd.fst)
    (Wire.pair lp.fst (Wire.pair lp.snd.fst
      (Wire.pair (Wire.pair c.fst.fst (Wire.pair c.fst.snd.fst
        (Wire.pair c.fst.snd.snd.fst (Wire.pair c.fst.snd.snd.snd.fst c.snd))))
      (Wire.pair lp.snd.snd.snd.fst.snd lp.snd.snd.snd.snd))))
  let w' := Wire.id ((SentinelIn × List Parts) ×
    (ℕ × ℕ × ((S × CtxScalars × List BlockHead × List ℕ × W3) × Mutable × (ℕ × List ℕ))))
  let r := w'.snd
  let cParts := r.snd.snd.fst
  let ctx := wCtx cParts.fst cParts.snd.fst cParts.snd.snd.fst cParts.snd.snd.snd.fst
    w'.fst.fst.snd.snd.snd cParts.snd.snd.snd.snd
  let wOut := wLoop r.fst r.snd.fst w'.fst.snd ctx r.snd.snd.snd.fst
    r.snd.snd.snd.snd.fst r.snd.snd.snd.snd.snd
  have hg : Growth (fun x : B3State S => 4 * x.2.2.1.2.2 + 3) := by
    letI : Growth (fun x : B3State S => x.2.2.1.2.2) := inferInstance
    letI : Growth (fun x : B3State S => 4 * x.2.2.1.2.2) := Growth.mul (f := fun _ => 4)
    exact Growth.add (g := fun _ => 3)
  exact (wrapStage wIn (by wires) sentinelRegion wOut (by wires)
    (Growth.of_le (g := fun x : B3State S => 4 * x.2.2.1.2.2 + 3) (fun _ => le_rfl))).congr
    (fun _ => rfl)

@[simp] theorem stSentinel3_cost (x : B3State S) :
    (stSentinel3 (S := S)).plan.cost x = 4 * x.2.2.1.2.2 + 5 := by
  change 1 + (4 * x.2.2.1.2.2 + 3) + 1 = _
  omega

/-- Final stage of one block: decrement `rem`, increment `i`. -/
noncomputable def stTick :
    VerifiedRegion (fun y : Loop S => (y.1 - 1, y.2.1 + 1, y.2.2) : Loop S → Loop S) := by
  let w := Wire.id (Loop S)
  let wIn := Wire.pair (Wire.pair w.fst w.snd.fst) w.snd.snd
  let w' := Wire.id ((ℕ × ℕ) × (List Parts × (Ctx3 S × Mutable) × (ℕ × List ℕ)))
  let wOut := Wire.pair w'.fst.fst (Wire.pair w'.fst.snd w'.snd)
  exact (wrapStage wIn (by wires) Exit.Pass.tickRegion wOut (by wires)
    (show Growth (fun _ : Loop S => (1 : ℕ)) from inferInstance)).congr (fun _ => rfl)

@[simp] theorem stTick_cost (y : Loop S) : (stTick (S := S)).plan.cost y = 3 := rfl

/-! ## Assembling `stepRegion E` -/

/-- Explicit source function of one block step. -/
def stepBank (y : Loop S) : List Parts :=
  let orig := y.2.2.2.1
  let x := orig.1
  let z := orig.2
  let memLen := y.2.2.2.2.1
  let table := y.2.2.2.2.2
  let w3 := x.2
  let res := (sliceAct (y.2.1, x.1.2.2.1, x.1.2.2.2.1, memLen)).2
  let bid := res.1
  let st := res.2.2.1
  let len := res.2.2.2.1
  let skip := res.2.2.2.2
  if skip = 0 then
    let mi : MarginIn := (st, len, w3.1.1, w3.1.2.1, x.1.2.1.2.2.2.1.1, x.1.2.2.2.2, z.1.1)
    let mok := (List.range len).foldl (marginStep mi) 1
    if mok = 1 then
      let ri : RawReqIn := (st, len, w3.1.1, x.1.2.1.2.2.2.1.1, x.1.2.2.2.2, z.1.1)
      let rawCoords := (List.range len).map (rawReqEntry ri)
      let redCoords := rawCoords.map reduce
      let req : Eval.Request := (bid, w3.2.2.1, w3.2.2.2.1, w3.2.2.2.2, redCoords)
      let ans := (E.run (x.1.1, req)).2
      let ok0 := (valCheckAct (w3.2.1.1, w3.2.1.2.1, w3.2.2.2.1, w3.1.2.2, ans.1, table)).2
      let gi : GradCheckIn := (len, w3.2.1.1, table, ans.2)
      let ok := (List.range len).foldl (gradCheckStep gi) ok0
      if ok = 1 then
        let gwi : GradWriteIn := (st, len, w3.1.1, (w3.2.1.1, w3.2.1.2.1, w3.2.2.2.1),
          x.1.2.1.2.2.2.1, table, x.1.2.2.2.2, z.1.1, ans.2)
        (List.range len).foldl (gradWriteStep gwi) y.2.2.1
      else
        let si : SentinelIn := (st, len, w3.2.1.2.2, x.1.2.2.2.2)
        (List.range len).foldl (sentinelStep si) y.2.2.1
    else
      let si : SentinelIn := (st, len, w3.2.1.2.2, x.1.2.2.2.2)
      (List.range len).foldl (sentinelStep si) y.2.2.1
  else
    let zi : ZeroWriteIn := (st, len, w3.1.1, x.1.2.1.2.2.2.1, x.1.2.2.2.2, z.1.1)
    (List.range len).foldl (zeroWriteStep zi) y.2.2.1

def stepF (y : Loop S) : Loop S :=
  (y.1 - 1, y.2.1 + 1, stepBank E y, y.2.2.2.1, y.2.2.2.2)

variable [Loader (Ctx3 S)] [Layout.MetricBound (Ctx3 S)]

noncomputable def stReplyBranch :
    VerifiedRegion (fun x : B3State S =>
      if x.1 = 1 then fn (stGradWrite (S := S)) x else fn (stSentinel3 (S := S)) x) :=
  VerifiedRegion.branch (fun x : B3State S => x.1 = 1) (oneProbe _)
    (opq (stGradWrite (S := S))) (opq (stSentinel3 (S := S)))

noncomputable def stEvalBranch : VerifiedRegion (fun x : B1State S =>
    let r1 := fn (stRawReq (S := S)) x
    let r2 := fn (stReduce (S := S)) r1
    let r3 := fn (stEval E) r2
    let r4 := fn (stValCheck (S := S)) r3
    let r5 := fn (stGradCheck (S := S)) r4
    fn (stReplyBranch (S := S)) r5) :=
  (((((opq (stRawReq (S := S))).thenDo (opq (stReduce (S := S)))).thenDo
    (opq (stEval E))).thenDo (opq (stValCheck (S := S)))).thenDo
    (opq (stGradCheck (S := S)))).thenDo (opq (stReplyBranch (S := S)))

noncomputable def stMarginBranch : VerifiedRegion (fun x : B1State S =>
    if x.1 = 1 then fn (stEvalBranch E) x else fn (stSentinel (S := S)) x) :=
  VerifiedRegion.branch (fun x : B1State S => x.1 = 1) (oneProbe _)
    (opq (stEvalBranch E)) (opq (stSentinel (S := S)))

noncomputable def stLoadBranch : VerifiedRegion (fun x : B1State S =>
    fn (stMarginBranch E) (fn (stMargin (S := S)) x)) :=
  (opq (stMargin (S := S))).thenDo (opq (stMarginBranch E))

noncomputable def stSkipBranch : VerifiedRegion (fun x : B1State S =>
    if x.1 = 0 then fn (stLoadBranch E) x else fn (stZeroWrite (S := S)) x) :=
  VerifiedRegion.branch (fun x : B1State S => x.1 = 0) (zeroProbe _)
    (opq (stLoadBranch E)) (opq (stZeroWrite (S := S)))

noncomputable def stepRegion : VerifiedRegion (stepF E) :=
  (((opq (stSlice (S := S))).thenDo (opq (stSkipBranch E))).thenDo
    (opq (stTick (S := S)))).congr (fun y => by
      dsimp only [fn, stepF, stepBank, stSkipBranch, stLoadBranch, stMarginBranch, stEvalBranch,
        stReplyBranch, stSlice, stZeroWrite, stMargin, stSentinel, stRawReq, stReduce, stEval,
        stValCheck, stGradCheck, stGradWrite, stSentinel3, stTick]
      split_ifs <;> rfl)

theorem stReplyBranch_cost (x : B3State S) :
    (stReplyBranch (S := S)).plan.cost x ≤ 13 * x.2.2.1.2.2 + 6 := by
  unfold stReplyBranch
  rw [VerifiedRegion.branch_cost]
  simp only [opq_cost, stGradWrite_cost, stSentinel3_cost]
  split_ifs <;> omega

theorem stEvalBranch_cost (x : B1State S) :
    let y := x.2.2
    let ri : RawReqIn := (x.2.1.2.1, x.2.1.2.2, y.2.2.2.1.1.2.1.1,
      y.2.2.2.1.1.1.2.1.2.2.2.1.1, y.2.2.2.1.1.1.2.2.2.2, y.2.2.2.1.2.1.1)
    let rawCoords := (List.range x.2.1.2.2).map (rawReqEntry ri)
    let w3 := y.2.2.2.1.1.2
    let req : Eval.Request := (x.2.1.1, w3.2.2.1, w3.2.2.2.1, w3.2.2.2.2, rawCoords.map reduce)
    (stEvalBranch E).plan.cost x ≤
      E.region.plan.cost (y.2.2.2.1.1.1.1, req) +
        (rawCoords.map fun a => reduceWork a + 4).sum + 20 * x.2.1.2.2 + 27 := by
  unfold stEvalBranch
  simp only [VerifiedRegion.thenDo_cost, opq_cost, stRawReq_cost, stReduce_cost, stEval_cost,
    stValCheck_cost, stGradCheck_cost]
  have hr := stReplyBranch_cost (S := S) (fn stGradCheck (fn stValCheck
    (fn (stEval E) (fn stReduce (fn stRawReq x)))))
  have hred := reduceListRegion_cost ((fn stRawReq x).1)
  change 3 * x.2.1.2.2 + 6 + reduceListRegion.plan.cost _ +
    (E.region.plan.cost _ + 4) + 3 + (4 * x.2.1.2.2 + 5) +
    (stReplyBranch (S := S)).plan.cost _ ≤ _
  dsimp only [fn, stRawReq, stReduce, stEval, stValCheck, stGradCheck] at hr hred ⊢
  omega

theorem stepRegion_cost (y : Loop S) :
    let orig := y.2.2.2.1
    let x := orig.1
    let z := orig.2
    let memLen := y.2.2.2.2.1
    let res := (sliceAct (y.2.1, x.1.2.2.1, x.1.2.2.2.1, memLen)).2
    let bid := res.1
    let st := res.2.2.1
    let len := res.2.2.2.1
    let skip := res.2.2.2.2
    let mi : MarginIn := (st, len, x.2.1.1, x.2.1.2.1, x.1.2.1.2.2.2.1.1, x.1.2.2.2.2, z.1.1)
    let mok := (List.range len).foldl (marginStep mi) 1
    let ri : RawReqIn := (st, len, x.2.1.1, x.1.2.1.2.2.2.1.1, x.1.2.2.2.2, z.1.1)
    let rawCoords := (List.range len).map (rawReqEntry ri)
    let req : Eval.Request := (bid, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2, rawCoords.map reduce)
    (stepRegion E).plan.cost y ≤
      (if skip = 0 ∧ mok = 1 then
        E.region.plan.cost (x.1.1, req) +
          (rawCoords.map fun a => reduceWork a + 4).sum + 24 * len + 41
      else 13 * len + 20) := by
  dsimp only
  unfold stepRegion
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, opq_cost, stSlice_cost,
    stTick_cost]
  unfold stSkipBranch
  rw [VerifiedRegion.branch_cost]
  simp only [opq_cost]
  set s0 := fn (stSlice (S := S)) y
  have hs0 : s0 = ((sliceAct (y.2.1, y.2.2.2.1.1.1.2.2.1, y.2.2.2.1.1.1.2.2.2.1,
      y.2.2.2.2.1)).2.2.2.2.2,
    ((sliceAct (y.2.1, y.2.2.2.1.1.1.2.2.1, y.2.2.2.1.1.1.2.2.2.1, y.2.2.2.2.1)).2.1,
     (sliceAct (y.2.1, y.2.2.2.1.1.1.2.2.1, y.2.2.2.1.1.1.2.2.2.1, y.2.2.2.2.1)).2.2.2.1,
     (sliceAct (y.2.1, y.2.2.2.1.1.1.2.2.1, y.2.2.2.1.1.1.2.2.2.1, y.2.2.2.2.1)).2.2.2.2.1),
    y) := rfl
  by_cases hskip : s0.1 = 0
  · rw [if_pos hskip]
    unfold stLoadBranch stMarginBranch
    simp only [VerifiedRegion.thenDo_cost, VerifiedRegion.branch_cost, opq_cost, stMargin_cost,
      stSentinel_cost]
    set s1 := fn (stMargin (S := S)) s0
    by_cases hmok : s1.1 = 1
    · rw [if_pos hmok]
      have hev := stEvalBranch_cost E s1
      dsimp only [s1, s0, fn, stMargin, stSlice] at hskip hmok hev ⊢
      rw [if_pos ⟨hskip, hmok⟩]
      omega
    · rw [if_neg hmok]
      dsimp only [s1, s0, fn, stMargin, stSlice] at hskip hmok ⊢
      rw [if_neg (fun h => hmok h.2)]
      omega
  · rw [if_neg hskip]
    rw [stZeroWrite_cost]
    dsimp only [s0, fn, stSlice] at hskip ⊢
    rw [if_neg (fun h => hskip h.1)]
    omega

/-! ## Exactness of `stepF` against `blockWrites'` -/

theorem foldl_marginStep_iff (x : MarginIn) :
    (List.range x.2.1).foldl (marginStep x) 1 = 1 ↔
      ∀ k < x.2.1, marginOk x.2.2.2.1
        (factorR x.2.2.1 x.2.2.2.2.1
          (Coordinates.read x.2.2.2.2.2.2 (Coordinates.read x.2.2.2.2.2.1 (x.1 + k)).1)) := by
  have hgen : ∀ (m acc : ℕ),
      (List.range m).foldl (marginStep x) acc = 1 ↔
        acc = 1 ∧ ∀ k < m, marginOk x.2.2.2.1
          (factorR x.2.2.1 x.2.2.2.2.1
            (Coordinates.read x.2.2.2.2.2.2 (Coordinates.read x.2.2.2.2.2.1 (x.1 + k)).1)) := by
    intro m
    induction m with
    | zero => intro acc; simp
    | succ m ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      unfold marginStep
      dsimp only
      split_ifs with h
      · simp only [true_iff]
        obtain ⟨h1, h2⟩ := (ih acc).mp h.1
        refine ⟨h1, fun k hk => ?_⟩
        by_cases hkm : k < m
        · exact h2 k hkm
        · have : k = m := by omega
          subst this; exact h.2
      · simp only [false_iff]
        intro ⟨hacc, hall⟩
        exact h ⟨(ih acc).mpr ⟨hacc, fun k hk => hall k (by omega)⟩, hall m (Nat.lt_succ_self m)⟩
  simpa using hgen x.2.1 1

theorem foldl_gradCheckStep_iff (x : GradCheckIn) (acc : ℕ) :
    (List.range x.1).foldl (gradCheckStep x) acc = 1 ↔
      acc = 1 ∧ ∀ k < x.1, floatOk x.2.1 x.2.2.1 (Coordinates.read x.2.2.2 k) := by
  have hgen : ∀ (m : ℕ),
      (List.range m).foldl (gradCheckStep x) acc = 1 ↔
        acc = 1 ∧ ∀ k < m, floatOk x.2.1 x.2.2.1 (Coordinates.read x.2.2.2 k) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      unfold gradCheckStep
      dsimp only
      split_ifs with h
      · simp only [true_iff]
        obtain ⟨h1, h2⟩ := ih.mp h.1
        refine ⟨h1, fun k hk => ?_⟩
        by_cases hkm : k < m
        · exact h2 k hkm
        · have : k = m := by omega
          subst this; exact h.2
      · simp only [false_iff]
        intro ⟨hacc, hall⟩
        exact h ⟨ih.mpr ⟨hacc, fun k hk => hall k (by omega)⟩, hall m (Nat.lt_succ_self m)⟩
  exact hgen x.1

private theorem foldl_range_congr {B : Type} (n : ℕ) (f g : B → ℕ → B)
    (h : ∀ b k, k < n → f b k = g b k) (init : B) :
    (List.range n).foldl f init = (List.range n).foldl g init := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih (fun b k hk => h b k (by omega)), h _ n (Nat.lt_succ_self n)]

private theorem foldl_range_eq_mapIdx_foldl {A : Type} (xs : List A) (f : ℕ → A → ℕ × Parts)
    (bank : List Parts) :
    (List.range xs.length).foldl
      (fun b k => if hk : k < xs.length then b.set (f k (xs[k]'hk)).1 (f k (xs[k]'hk)).2 else b)
      bank =
    (xs.mapIdx f).foldl (fun b p => b.set p.1 p.2) bank := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ xs.length),
      (List.range m).foldl
        (fun b k => if hk : k < xs.length then b.set (f k (xs[k]'hk)).1 (f k (xs[k]'hk)).2 else b)
        bank =
      ((xs.mapIdx f).take m).foldl (fun b p => b.set p.1 p.2) bank := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih (by omega), dif_pos (by omega)]
      have hlen : (xs.mapIdx f).length = xs.length := List.length_mapIdx
      rw [List.take_succ_eq_append_getElem (by omega), List.foldl_append, List.foldl_cons,
        List.foldl_nil, List.getElem_mapIdx]
  have h := hgen xs.length le_rfl
  rw [List.take_of_length_le (by simp)] at h
  exact h

private theorem foldl_range_eq_map_foldl {A : Type} (xs : List A) (f : A → ℕ × Parts)
    (bank : List Parts) :
    (List.range xs.length).foldl
      (fun b k => if hk : k < xs.length then b.set (f (xs[k]'hk)).1 (f (xs[k]'hk)).2 else b)
      bank =
    (xs.map f).foldl (fun b p => b.set p.1 p.2) bank := by
  have h := foldl_range_eq_mapIdx_foldl xs (fun _ a => f a) bank
  have hm : xs.mapIdx (fun _ a => f a) = xs.map f := by
    refine List.ext_getElem (by simp) fun i h1 h2 => by simp
  rwa [hm] at h

theorem floatQ'_eq_passes (M T S : ℕ) (w : SignedWords) :
    floatQ' M T S w =
      if floatOk M (powTable M T) w then
        some (decode (floatRatio M T S (powTable M T) w))
      else none := by
  have hok : floatOk M (powTable M T) w ↔ (floatQ' M T S w).isSome = true :=
    floatOk_iff M T S w
  have hdec : decode (floatRatio M T S (powTable M T) w) = (floatQ' M T S w).getD 0 :=
    decode_floatRatio M T S w
  cases hf : floatQ' M T S w with
  | none =>
    rw [hf] at hok
    have hnf : ¬floatOk M (powTable M T) w := by simp [hok]
    rw [if_neg hnf]
  | some v =>
    rw [hf] at hok hdec
    have hok1 : floatOk M (powTable M T) w := hok.mpr rfl
    rw [if_pos hok1, hdec]; rfl

theorem mapM_range_some_iff {A : Type} (f : ℕ → Option A) (l : ℕ) :
    (∃ gs, (List.range l).mapM f = some gs) ↔ ∀ k < l, (f k).isSome := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.range_succ, List.mapM_append]
    simp only [List.mapM_cons, List.mapM_nil, bind_pure_comp, Functor.map]
    constructor
    · rintro ⟨gs, hgs⟩ k hk
      cases h1 : (List.range l).mapM f with
      | none => rw [h1] at hgs; simp at hgs
      | some gs1 =>
        rw [h1] at hgs
        cases h2 : f l with
        | none => rw [h2] at hgs; simp at hgs
        | some v =>
          by_cases hkl : k < l
          · exact ih.mp ⟨gs1, h1⟩ k hkl
          · have : k = l := by omega
            subst this; simp [h2]
    · intro hall
      obtain ⟨gs1, hgs1⟩ := ih.mpr (fun k hk => hall k (by omega))
      cases h2 : f l with
      | none => have := hall l (Nat.lt_succ_self l); simp [h2] at this
      | some v => exact ⟨gs1 ++ [v], by simp [hgs1]⟩

theorem mapM_range_getElem {A : Type} (f : ℕ → Option A) (l : ℕ) {gs : List A}
    (h : (List.range l).mapM f = some gs) :
    ∃ hlen : gs.length = l, ∀ k (hk : k < l), f k = some (gs[k]'(hlen.symm ▸ hk)) := by
  induction l generalizing gs with
  | zero =>
    simp only [List.range_zero, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun k hk => by omega⟩
  | succ l ih =>
    rw [List.range_succ, List.mapM_append] at h
    cases h1 : (List.range l).mapM f with
    | none => rw [h1] at h; simp at h
    | some gs1 =>
      rw [h1] at h
      simp only [List.mapM_cons, List.mapM_nil, bind_pure_comp, Functor.map] at h
      cases h2 : f l with
      | none => rw [h2] at h; simp at h
      | some v =>
        rw [h2] at h
        simp at h
        subst h
        obtain ⟨hlen1, hget1⟩ := ih h1
        refine ⟨by simp [hlen1], fun k hk => ?_⟩
        by_cases hkl : k < l
        · rw [List.getElem_append_left (by omega)]
          exact hget1 k hkl
        · have : k = l := by omega
          subst this
          have hge : gs1.length ≤ k := by omega
          rw [List.getElem_append_right hge]
          simp only [hlen1, Nat.sub_self, List.getElem_cons_zero]
          exact h2

theorem calls'_iff_flags (x : Ctx3 S) (z : Mutable) (i : ℕ) :
    let segs := x.1.2.2.2
    let res := (sliceAct (i, x.1.2.2.1, segs.1, segs.2.length)).2
    let mi : MarginIn := (res.2.2.1, res.2.2.2.1, x.2.1.1, x.2.1.2.1,
      x.1.2.1.2.2.2.1.1, segs.2, z.1.1)
    (res.2.2.2.2 = 0 ∧ (List.range res.2.2.2.1).foldl (marginStep mi) 1 = 1) ↔
      calls' x z i = true := by
  dsimp only [sliceAct]
  set segs := x.1.2.2.2
  have hst : (if i = 0 then 0 else Coordinates.read segs.1 (i - 1)) = Segments.start segs i := rfl
  have hsp : Coordinates.read segs.1 i = Segments.stop segs i := rfl
  have hlen : min (Segments.stop segs i - Segments.start segs i)
      (segs.2.length - Segments.start segs i) = (rowsAt' x i).length :=
    (slice_length_eq segs i).symm
  have hhead : Coordinates.read x.1.2.2.1 i = headAt' x i := rfl
  rw [hhead, hst, hsp, hlen]
  rw [foldl_marginStep_iff]
  unfold calls'
  rw [decide_eq_true_eq]
  have hrow : ∀ k (hk : k < (rowsAt' x i).length),
      Coordinates.read segs.2 (Segments.start segs i + k) = (rowsAt' x i)[k]'hk :=
    fun k hk => (slice_getElem_eq segs i k hk).symm
  have hskip_iff : (if (headAt' x i).2.1 = 0 ∨ (rowsAt' x i).length = 0 then 1 else 0) = 0 ↔
      (headAt' x i).2.1 ≠ 0 ∧ rowsAt' x i ≠ [] := by
    split_ifs with h
    · simp only [List.length_eq_zero_iff] at h
      simp only [one_ne_zero, false_iff, not_and, not_not]
      rcases h with h1 | h2
      · intro hne; exact absurd h1 hne
      · intro _; exact h2
    · simp only [List.length_eq_zero_iff, not_or] at h
      simp [h]
  rw [hskip_iff, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h m hm
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
    have hk' := h k hk
    rw [hrow k hk] at hk'
    have hiff := (marginOk_iff x.2.1.2.1 (factorR_valid _ _ _)).mp hk'
    rw [decode_factorR] at hiff
    exact hiff
  · intro h k hk
    rw [hrow k hk]
    refine (marginOk_iff x.2.1.2.1 (factorR_valid _ _ _)).mpr ?_
    rw [decode_factorR]
    exact h _ (List.getElem_mem hk)

theorem rawReq_reduce_eq (x : Ctx3 S) (z : Mutable) (i : ℕ) :
    let segs := x.1.2.2.2
    let st := Segments.start segs i
    let len := (rowsAt' x i).length
    let ri : RawReqIn := (st, len, x.2.1.1, x.1.2.1.2.2.2.1.1, segs.2, z.1.1)
    ((List.range len).map (rawReqEntry ri)).map reduce =
      (rowsAt' x i).map fun m => encode (Engine.RationalWords.decode m.2.1 * factor' x z m) := by
  dsimp only
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  have hk : k < (rowsAt' x i).length := by simpa using h2
  simp only [List.getElem_map, List.getElem_range]
  unfold rawReqEntry
  dsimp only
  rw [← slice_getElem_eq x.1.2.2.2 i k hk]
  rw [reduce_eq, decode_aMul, decode_safeRatio, decode_factorR]
  rfl

theorem stepBank_eq_blockWrites (y : Loop S)
    (hml : y.2.2.2.2.1 = y.2.2.2.1.1.1.2.2.2.2.length)
    (htab : y.2.2.2.2.2 = powTable y.2.2.2.1.1.2.2.1.1 y.2.2.2.1.1.2.2.1.2.1) :
    stepBank E y = (blockWrites' E y.2.2.2.1.1 y.2.2.2.1.2 y.2.1).foldl
      (fun b p => b.set p.1 p.2) y.2.2.1 := by
  rcases y with ⟨rem, i, bank, ⟨x, z⟩, ⟨memLen, table⟩⟩
  dsimp only at hml htab ⊢
  subst hml; subst htab
  set segs := x.1.2.2.2
  have hst : (if i = 0 then 0 else Coordinates.read segs.1 (i - 1)) = Segments.start segs i := rfl
  have hsp : Coordinates.read segs.1 i = Segments.stop segs i := rfl
  have hlen' : min (Segments.stop segs i - Segments.start segs i)
      (segs.2.length - Segments.start segs i) = (rowsAt' x i).length :=
    (slice_length_eq segs i).symm
  have hhead : Coordinates.read x.1.2.2.1 i = headAt' x i := rfl
  have hrow : ∀ k (hk : k < (rowsAt' x i).length),
      Coordinates.read segs.2 (Segments.start segs i + k) = (rowsAt' x i)[k]'hk :=
    fun k hk => (slice_getElem_eq segs i k hk).symm
  have hmemF : ∀ (m : CtxMember) (gR : Ratio),
      SignedRatio.convert x.2.1.1
        (memberFRaw x.2.1.1 x.1.2.1.2.2.2.1.1 x.1.2.1.2.2.2.1.2.1 x.1.2.1.2.2.2.1.2.2
          (Coordinates.read z.1.1 m.1) m gR) =
      SignedRatio.convert x.2.1.1 (encode (memberF' x z m (decode gR))) := by
    intro m gR
    rw [convert_eq_encode, decode_memberFRaw]
    rfl
  unfold stepBank
  dsimp only [sliceAct]
  rw [hhead, hst, hsp, hlen']
  by_cases hskip : (headAt' x i).2.1 = 0 ∨ (rowsAt' x i).length = 0
  · have hskip1 : (if (headAt' x i).2.1 = 0 ∨ (rowsAt' x i).length = 0 then 1 else 0) ≠ 0 := by
      rw [if_pos hskip]; decide
    rw [if_neg hskip1]
    have hbg : blockGrad' E x z i = some (List.replicate (rowsAt' x i).length 0) := by
      unfold blockGrad'
      have h' : (headAt' x i).2.1 = 0 ∨ rowsAt' x i = [] := by
        simpa [List.length_eq_zero_iff] using hskip
      rw [if_pos h']
    unfold blockWrites'
    rw [hbg, ← foldl_range_eq_mapIdx_foldl]
    refine foldl_range_congr _ _ _ (fun b k hk => ?_) bank
    rw [dif_pos hk]
    unfold zeroWriteStep
    dsimp only
    rw [hrow k hk, hmemF]
    have hget0 : (List.replicate (rowsAt' x i).length (0 : ℚ)).getD k 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, hk]
    have hd0 : decode ((0, 0), 1) = 0 := by
      rw [decode_eq]; simp [MachineKit.Signed.domain_decode]
    rw [hget0, hd0]
  · have hskip0 : (if (headAt' x i).2.1 = 0 ∨ (rowsAt' x i).length = 0 then 1 else 0) = 0 := by
      rw [if_neg hskip]
    rw [if_pos hskip0]
    have hnskip : ¬((headAt' x i).2.1 = 0 ∨ rowsAt' x i = []) := by
      simpa [List.length_eq_zero_iff] using hskip
    have hcalls_iff := calls'_iff_flags x z i
    dsimp only [sliceAct] at hcalls_iff
    rw [hhead, hst, hsp, hlen', hskip0] at hcalls_iff
    set mi : MarginIn := (Segments.start segs i, (rowsAt' x i).length, x.2.1.1, x.2.1.2.1,
      x.1.2.1.2.2.2.1.1, x.1.2.2.2.2, z.1.1)
    by_cases hmok : (List.range (rowsAt' x i).length).foldl (marginStep mi) 1 = 1
    · rw [if_pos hmok]
      have hcalls : calls' x z i = true := hcalls_iff.mp ⟨rfl, hmok⟩
      set ri : RawReqIn := (Segments.start segs i, (rowsAt' x i).length, x.2.1.1,
        x.1.2.1.2.2.2.1.1, x.1.2.2.2.2, z.1.1)
      have hreq : ((headAt' x i).1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2,
          ((List.range (rowsAt' x i).length).map (rawReqEntry ri)).map reduce) =
          request' x z i := by
        unfold request'; congr 1; congr 1; congr 1; congr 1
        exact rawReq_reduce_eq x z i
      rw [hreq]
      set ans := (E.run (x.1.1, request' x z i)).2
      have hbg : blockGrad' E x z i = decodeReply' x.2 (rowsAt' x i).length ans := by
        unfold blockGrad'; rw [if_neg hnskip, if_pos hcalls]
      -- Equivalence of valCheck + gradCheck with decodeReply'
      set ok0 := (valCheckAct (x.2.2.1.1, x.2.2.1.2.1, x.2.2.2.2.1, x.2.1.2.2,
        ans.1, powTable x.2.2.1.1 x.2.2.1.2.1)).2
      have hok0_iff : ok0 = 1 ↔ ∃ v, floatQ' x.2.2.1.1 x.2.2.1.2.1 x.2.2.2.2.1 (0, ans.1) = some v ∧
          v ≤ (x.2.1.2.2 : ℚ) := by
        change (if floatOk x.2.2.1.1 (powTable x.2.2.1.1 x.2.2.1.2.1) (0, ans.1) ∧
            ratioLeNat (floatRatio x.2.2.1.1 x.2.2.1.2.1 x.2.2.2.2.1
              (powTable x.2.2.1.1 x.2.2.1.2.1) (0, ans.1)) x.2.1.2.2 then 1 else 0) = 1 ↔ _
        rw [floatQ'_eq_passes]
        by_cases hf : floatOk x.2.2.1.1 (powTable x.2.2.1.1 x.2.2.1.2.1) (0, ans.1)
        · rw [if_pos hf]
          by_cases hle : ratioLeNat (floatRatio x.2.2.1.1 x.2.2.1.2.1 x.2.2.2.2.1
              (powTable x.2.2.1.1 x.2.2.1.2.1) (0, ans.1)) x.2.1.2.2
          · rw [if_pos ⟨hf, hle⟩]
            simp only [true_iff]
            exact ⟨_, rfl, (ratioLeNat_iff (floatRatio_valid _ _ _ _ _) x.2.1.2.2).mp hle⟩
          · rw [if_neg (fun h => hle h.2)]
            simp only [Nat.zero_ne_one, false_iff, not_exists, not_and]
            intro v hv hvle
            have hveq : v = decode (floatRatio x.2.2.1.1 x.2.2.1.2.1 x.2.2.2.2.1
                (powTable x.2.2.1.1 x.2.2.1.2.1) (0, ans.1)) := Option.some.inj hv.symm
            subst hveq
            exact hle ((ratioLeNat_iff (floatRatio_valid _ _ _ _ _) x.2.1.2.2).mpr hvle)
        · rw [if_neg hf, if_neg (fun h => hf h.1)]
          simp
      set gi : GradCheckIn := ((rowsAt' x i).length, x.2.2.1.1,
        powTable x.2.2.1.1 x.2.2.1.2.1, ans.2)
      by_cases hrep : (List.range (rowsAt' x i).length).foldl (gradCheckStep gi) ok0 = 1
      · rw [if_pos hrep]
        obtain ⟨hok0, hgrads⟩ := (foldl_gradCheckStep_iff gi ok0).mp hrep
        dsimp only [gi] at hgrads
        obtain ⟨v, hv, hvle⟩ := hok0_iff.mp hok0
        have hall_some : ∀ k < (rowsAt' x i).length,
            (floatQ' x.2.2.1.1 x.2.2.1.2.1 x.2.2.2.2.1 (ans.2.getD k default)).isSome := by
          intro k hk
          have hgk : floatOk x.2.2.1.1 (powTable x.2.2.1.1 x.2.2.1.2.1) (ans.2.getD k default) :=
            hgrads k hk
          rw [floatQ'_eq_passes, if_pos hgk]
          rfl
        obtain ⟨gs, hgs⟩ := (mapM_range_some_iff _ _).mpr hall_some
        obtain ⟨hgslen, hgsget⟩ := mapM_range_getElem _ _ hgs
        have hdecRep : decodeReply' x.2 (rowsAt' x i).length ans = some gs := by
          unfold decodeReply'; rw [hv]; dsimp only; rw [if_pos hvle, hgs]
        unfold blockWrites'
        rw [hbg, hdecRep, ← foldl_range_eq_mapIdx_foldl]
        refine foldl_range_congr _ _ _ (fun b k hk => ?_) bank
        rw [dif_pos hk]
        unfold gradWriteStep
        dsimp only
        rw [hrow k hk, hmemF]
        have hgk : floatOk x.2.2.1.1 (powTable x.2.2.1.1 x.2.2.1.2.1) (ans.2.getD k default) :=
          hgrads k hk
        have hfk := hgsget k hk
        rw [floatQ'_eq_passes, if_pos hgk] at hfk
        have hgsk : gs.getD k 0 = decode (floatRatio x.2.2.1.1 x.2.2.1.2.1 x.2.2.2.2.1
            (powTable x.2.2.1.1 x.2.2.1.2.1) (Coordinates.read ans.2 k)) := by
          have hk' : k < gs.length := hgslen.symm ▸ hk
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
          exact (Option.some.inj hfk).symm
        rw [hgsk]
      · rw [if_neg hrep]
        have hdecNone : decodeReply' x.2 (rowsAt' x i).length ans = none := by
          unfold decodeReply'
          cases hv : floatQ' x.2.2.1.1 x.2.2.1.2.1 x.2.2.2.2.1 (0, ans.1) with
          | none => rfl
          | some v =>
            dsimp only
            by_cases hvle : v ≤ (x.2.1.2.2 : ℚ)
            · rw [if_pos hvle]
              cases hgs : (List.range (rowsAt' x i).length).mapM
                  (fun j => floatQ' x.2.2.1.1 x.2.2.1.2.1 x.2.2.2.2.1 (ans.2.getD j default)) with
              | none => rfl
              | some gs =>
                exfalso
                have hall := (mapM_range_some_iff _ _).mp ⟨gs, hgs⟩
                have hok0' : ok0 = 1 := hok0_iff.mpr ⟨v, hv, hvle⟩
                apply hrep
                refine (foldl_gradCheckStep_iff gi ok0).mpr ⟨hok0', fun k hk => ?_⟩
                have hfk := hall k hk
                rw [floatQ'_eq_passes] at hfk
                by_contra hnf
                have hnf' : ¬floatOk x.2.2.1.1 (powTable x.2.2.1.1 x.2.2.1.2.1)
                    (ans.2.getD k default) := hnf
                rw [if_neg hnf'] at hfk
                simp at hfk
            · rw [if_neg hvle]
        unfold blockWrites'
        rw [hbg, hdecNone, ← foldl_range_eq_map_foldl]
        refine foldl_range_congr _ _ _ (fun b k hk => ?_) bank
        rw [dif_pos hk]
        unfold sentinelStep
        dsimp only
        rw [hrow k hk]
    · rw [if_neg hmok]
      have hncalls : calls' x z i = false := by
        cases hc : calls' x z i
        · rfl
        · exact absurd (hcalls_iff.mpr hc).2 hmok
      have hbg : blockGrad' E x z i = none := by
        unfold blockGrad'; rw [if_neg hnskip, hncalls]; rfl
      unfold blockWrites'
      rw [hbg, ← foldl_range_eq_map_foldl]
      refine foldl_range_congr _ _ _ (fun b k hk => ?_) bank
      rw [dif_pos hk]
      unfold sentinelStep
      dsimp only
      rw [hrow k hk]

/-! ## Outer block loop (`VerifiedRegion.countdown`) -/

def loopRem (y : Loop S) : ℕ := y.1
def loopNever (_ : Loop S) : ℕ := 0
instance : Growth (loopRem (S := S)) := by unfold loopRem; infer_instance

noncomputable def loopProbe : CheckedProbe (Countdown.more (loopRem (S := S)) loopNever) := by
  have h : Countdown.more (loopRem (S := S)) loopNever = fun y : Loop S => 0 < y.1 := by
    funext y; simp [Countdown.more, loopRem, loopNever]
  rw [h]
  exact posProbe _

noncomputable def evalOutBound : OutputBound (evalInCtxF E) := by
  letI := (evalInCtx E).growth
  exact Classical.choice ((evalInCtx E).code.outputBound (evalInCtx E).plan.correct)

def reqCap (m : ℕ) : ℕ := 3 * m + rb^[3] (m + 2) + 2

theorem reqCap_mono {a b : ℕ} (h : a ≤ b) : reqCap a ≤ reqCap b := by
  unfold reqCap
  have := rb_iter_mono 3 (show a + 2 ≤ b + 2 by omega)
  omega

theorem growth_reqCap {A : Type} [Formalgo.Code A ℕ] {f : A → ℕ} (hf : Growth f) :
    Growth (fun x => reqCap (f x)) := by
  letI := hf
  unfold reqCap
  have hf2 : Growth (fun x => f x + 2) := Growth.add (g := fun _ => 2)
  have hrb := growth_rb_iter 3 hf2
  letI : Growth (fun x => 3 * f x) := Growth.mul (f := fun _ => 3) (g := f)
  letI : Growth (fun x => 3 * f x + rb^[3] (f x + 2)) := Growth.add (g := fun x => rb^[3] (f x + 2))
  exact Growth.add (g := fun _ => 2)

section LoopBound

variable (ob : OutputBound (evalInCtxF E))

def loopValCap (m : ℕ) : ℕ := mfCap (ob.cap.eval (reqCap m) 0 + m + 2)

theorem loopValCap_mono {a b : ℕ} (h : a ≤ b) : loopValCap E ob a ≤ loopValCap E ob b := by
  unfold loopValCap
  refine mfCap_mono ?_
  have := ob.cap.mono (i := 0) (j := 0) (reqCap_mono h) le_rfl
  omega

theorem loopValCap_ge (m : ℕ) : m + 2 ≤ loopValCap E ob m := by
  unfold loopValCap
  have := mfCap_ge (ob.cap.eval (reqCap m) 0 + m + 2)
  omega

def loopEnv : Envelope where
  eval m k := loopValCap E ob m + k
  mono hm hk := Nat.add_le_add (loopValCap_mono E ob hm) hk
  covers m k := by have := loopValCap_ge E ob m; omega
  small := by
    intro A _ f g hf hg
    have hrc := growth_reqCap hf
    have hob := ob.cap.small hrc (show Growth (fun _ : A => (0 : ℕ)) from inferInstance)
    letI := hob
    letI := hf
    have h1 : Growth (fun x => ob.cap.eval (reqCap (f x)) 0 + f x) := Growth.add (g := f)
    letI := h1
    have h2 : Growth (fun x => ob.cap.eval (reqCap (f x)) 0 + f x + 2) :=
      Growth.add (g := fun _ => 2)
    have hmf : Growth (fun x => loopValCap E ob (f x)) := growth_mfCap h2
    letI := hmf
    exact MachineKit.Control.Growth.add (f := fun x => loopValCap E ob (f x)) (g := g)

def loopInv (m k : ℕ) (y : Loop S) : Prop :=
  SizeOK m y.2.2.2.1 ∧ SizeOK m y.2.2.2.2 ∧
    y.1 < m ∧ y.2.1 ≤ m + k ∧
    y.2.2.1.length < m ∧ 2 * y.2.2.1.length < m ∧
    ∀ p ∈ y.2.2.1, p.1 < loopValCap E ob m ∧ p.2 < loopValCap E ob m

private theorem sizeOK_heads_mem {n : ℕ} {xs : List BlockHead} (h : SizeOK n xs)
    {hd : BlockHead} (hmem : hd ∈ xs) : hd.1 < n := by
  have hrows : SizeOK n (MachineKit.Control.rows xs) := ⟨h.fits, h.bounded⟩
  unfold MachineKit.Control.rows at hrows
  have hall := (SizeOK.list_iff.mp (SizeOK.pair_iff.mp hrows).2).2
  exact hall hd.1 (List.mem_flatMap.mpr ⟨hd, hmem, by simp [words, Formalgo.Code.encode]⟩)

private theorem foldl_step_preserves_parts {B : ℕ} (step : List Parts → ℕ → List Parts)
    (hstep : ∀ b k, (step b k).length = b.length ∧
      ((∀ p ∈ b, p.1 < B ∧ p.2 < B) → ∀ p ∈ step b k, p.1 < B ∧ p.2 < B))
    (ks : List ℕ) (bank : List Parts) (hb : ∀ p ∈ bank, p.1 < B ∧ p.2 < B) :
    (ks.foldl step bank).length = bank.length ∧
      ∀ p ∈ ks.foldl step bank, p.1 < B ∧ p.2 < B := by
  induction ks generalizing bank with
  | nil => exact ⟨rfl, hb⟩
  | cons k ks ih =>
    have hlen : (step bank k).length = bank.length := (hstep bank k).1
    have hmem : ∀ p ∈ step bank k, p.1 < B ∧ p.2 < B := (hstep bank k).2 hb
    obtain ⟨hl, hm⟩ := ih (step bank k) hmem
    exact ⟨hl.trans hlen, hm⟩

private theorem stepBank_bound {m : ℕ} {y : Loop S}
    (horig : SizeOK m y.2.2.2.1) (haux : SizeOK m y.2.2.2.2)
    (hbank : ∀ p ∈ y.2.2.1, p.1 < loopValCap E ob m ∧ p.2 < loopValCap E ob m) :
    (stepBank E y).length = y.2.2.1.length ∧
      ∀ p ∈ stepBank E y, p.1 < loopValCap E ob m ∧ p.2 < loopValCap E ob m := by
  rcases y with ⟨rem, i, bank, ⟨x, z⟩, ⟨memLen, table⟩⟩
  dsimp only at horig haux hbank ⊢
  obtain ⟨hctx, hz⟩ := SizeOK.pair_iff.mp horig
  obtain ⟨hml, htab⟩ := SizeOK.pair_iff.mp haux
  have hml' : memLen < m := SizeOK.nat_iff.mp hml
  have htab' : ∀ v ∈ table, v < m := (SizeOK.list_iff.mp htab).2
  obtain ⟨hctx1, hw3⟩ := SizeOK.pair_iff.mp hctx
  obtain ⟨_, hbd⟩ := SizeOK.pair_iff.mp hctx1
  obtain ⟨hsc, hbd2⟩ := SizeOK.pair_iff.mp hbd
  obtain ⟨hheads, hsegs⟩ := SizeOK.pair_iff.mp hbd2
  obtain ⟨_, hmems⟩ := SizeOK.pair_iff.mp hsegs
  obtain ⟨_, hsc2⟩ := SizeOK.pair_iff.mp hsc
  obtain ⟨_, hsc3⟩ := SizeOK.pair_iff.mp hsc2
  obtain ⟨_, hsc4⟩ := SizeOK.pair_iff.mp hsc3
  obtain ⟨hR3, _⟩ := SizeOK.pair_iff.mp hsc4
  obtain ⟨hhR, hατ⟩ := SizeOK.pair_iff.mp hR3
  obtain ⟨hαR, hτR⟩ := SizeOK.pair_iff.mp hατ
  obtain ⟨hw1, hw23⟩ := SizeOK.pair_iff.mp hw3
  obtain ⟨hn, _⟩ := SizeOK.pair_iff.mp hw1
  obtain ⟨hw2, hw3'⟩ := SizeOK.pair_iff.mp hw23
  obtain ⟨_, hw2b⟩ := SizeOK.pair_iff.mp hw2
  obtain ⟨_, hV⟩ := SizeOK.pair_iff.mp hw2b
  obtain ⟨hbits, hw3b⟩ := SizeOK.pair_iff.mp hw3'
  obtain ⟨hS, hwidth⟩ := SizeOK.pair_iff.mp hw3b
  obtain ⟨hz1, _⟩ := SizeOK.pair_iff.mp hz
  obtain ⟨hprims, _⟩ := SizeOK.pair_iff.mp hz1
  have hn_lt : x.2.1.1 < m := SizeOK.nat_iff.mp hn
  have hV_lt : x.2.2.1.2.2 < m := SizeOK.nat_iff.mp hV
  have hS_lt : x.2.2.2.2.1 < m := SizeOK.nat_iff.mp hS
  have hbits_lt : x.2.2.2.1 < m := SizeOK.nat_iff.mp hbits
  have hwidth_lt : x.2.2.2.2.2 < m := SizeOK.nat_iff.mp hwidth
  have hcap_ge : m + 2 ≤ loopValCap E ob m := loopValCap_ge E ob m
  have hread_m : ∀ idx, RatioLt (m + 2) (Coordinates.read x.1.2.2.2.2 idx).2.1 ∧
      RatioLt (m + 2) (Coordinates.read x.1.2.2.2.2 idx).2.2.1 ∧
      RatioLt (m + 2) (Coordinates.read x.1.2.2.2.2 idx).2.2.2.1 ∧
      RatioLt (m + 2) (Coordinates.read x.1.2.2.2.2 idx).2.2.2.2 := by
    intro idx
    unfold Coordinates.read
    cases he : x.1.2.2.2.2[idx]? with
    | none =>
      change RatioLt (m + 2) ((0, 0), 0) ∧ RatioLt (m + 2) ((0, 0), 0) ∧
        RatioLt (m + 2) ((0, 0), 0) ∧ RatioLt (m + 2) ((0, 0), 0)
      unfold RatioLt; dsimp only; omega
    | some mem =>
      have hmem := sizeOK_ctxMembers_mem hmems (List.mem_of_getElem? he)
      exact ⟨hmem.2.1.mono (by omega), hmem.2.2.1.mono (by omega),
        hmem.2.2.2.1.mono (by omega), hmem.2.2.2.2.mono (by omega)⟩
  have hread_p : ∀ idx, (Coordinates.read z.1.1 idx).1 < m + 2 ∧
      (Coordinates.read z.1.1 idx).2 < m + 2 := by
    intro idx
    unfold Coordinates.read
    cases he : z.1.1[idx]? with
    | none => change 0 < m + 2 ∧ 0 < m + 2; omega
    | some pt =>
      have hpt := ((sizeOK_parts_iff m _).mp hprims).2.2 pt (List.mem_of_getElem? he)
      change pt.1 < m + 2 ∧ pt.2 < m + 2; omega
  have hsent : ∀ st len,
      let si : SentinelIn := (st, len, x.2.2.1.2.2, x.1.2.2.2.2)
      ((List.range len).foldl (sentinelStep si) bank).length = bank.length ∧
        ∀ p ∈ (List.range len).foldl (sentinelStep si) bank,
          p.1 < loopValCap E ob m ∧ p.2 < loopValCap E ob m := by
    intro st len
    refine foldl_step_preserves_parts (sentinelStep _) (fun b k => ⟨by simp [sentinelStep],
      fun hb p hp => ?_⟩) _ bank hbank
    rcases List.mem_or_eq_of_mem_set hp with hp | rfl
    · exact hb p hp
    · change x.2.2.1.2.2 < loopValCap E ob m ∧ 0 < loopValCap E ob m; omega
  unfold stepBank
  dsimp only
  split_ifs with hskip hmok hok
  · -- gradWrite case: first bound req, then ans via ob.size, then gradWriteStep
    set res := (sliceAct (i, x.1.2.2.1, x.1.2.2.2.1, memLen)).2
    set len := res.2.2.2.1
    set st := res.2.2.1
    set bid := res.1
    set ri : RawReqIn := (st, len, x.2.1.1, x.1.2.1.2.2.2.1.1, x.1.2.2.2.2, z.1.1)
    set rawCoords := (List.range len).map (rawReqEntry ri)
    set redCoords := rawCoords.map reduce
    set req : Eval.Request := (bid, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2, redCoords)
    have hlen_le : len ≤ memLen := Nat.min_le_right _ _ |>.trans (Nat.sub_le _ _)
    have hbid_lt : bid < m := by
      change (Coordinates.read x.1.2.2.1 i).1 < m
      unfold Coordinates.read
      cases he : x.1.2.2.1[i]? with
      | none => change 0 < m; omega
      | some hd => exact sizeOK_heads_mem hheads (List.mem_of_getElem? he)
    have hreq_ok : SizeOK (reqCap m) (req, x) := by
      have hrc_ge : m ≤ reqCap m := by unfold reqCap; omega
      refine SizeOK.pair_iff.mpr ⟨?_, hctx.widen hrc_ge⟩
      refine SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
        SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
          SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
            SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega), ?_⟩⟩⟩⟩
      refine Exit.Region.sizeOK_ratios (reqCap m) redCoords
        (by simp [redCoords, rawCoords]; unfold reqCap; omega) (fun r hr => ?_)
      simp only [redCoords, rawCoords, List.mem_map, List.mem_range] at hr
      obtain ⟨r0, ⟨k, _, rfl⟩, rfl⟩ := hr
      unfold rawReqEntry
      dsimp only
      have hrm := (hread_m (st + k)).1
      have hrp := hread_p (Coordinates.read x.1.2.2.2.2 (st + k)).1
      have hs_h := safeRatio_lt (B := m + 2) (by omega) ((sizeOK_ratio_lt hhR).mono (by omega))
      have hs_q := safeRatio_lt (B := m + 2) (by omega) hrm
      have hs_xp : RatioLt (m + 2)
          (safeRatio (Coordinates.read z.1.1 (Coordinates.read x.1.2.2.2.2 (st + k)).1, x.2.1.1)) :=
        safeRatio_lt (B := m + 2) (by omega) ⟨hrp.1, hrp.2, by omega⟩
      have h1 : RatioLt (rb (m + 2)) ((1, 0), 1) := by unfold RatioLt rb; dsimp only; omega
      have h_f := aAdd_lt h1 (aMul_lt hs_h hs_xp)
      have h_raw := aMul_lt (hs_q.mono ((rb_ge _).trans (rb_ge _))) h_f
      have h3eq : rb (rb (rb (m + 2))) = rb^[3] (m + 2) := rfl
      rw [h3eq] at h_raw
      set r0 := aMul (safeRatio (Coordinates.read x.1.2.2.2.2 (st + k)).2.1)
        (factorR x.2.1.1 x.1.2.1.2.2.2.1.1
          (Coordinates.read z.1.1 (Coordinates.read x.1.2.2.2.2 (st + k)).1))
      have h_raw' : RatioLt (rb^[3] (m + 2)) r0 := h_raw
      have hred : (reduce r0).1.1 < rb^[3] (m + 2) + 1 ∧
          (reduce r0).1.2 < rb^[3] (m + 2) + 1 ∧
          (reduce r0).2 < rb^[3] (m + 2) + 1 := by
        unfold reduce
        split_ifs
        · change 0 < rb^[3] (m + 2) + 1 ∧ 0 < rb^[3] (m + 2) + 1 ∧ 1 < rb^[3] (m + 2) + 1
          have := rb_iter_ge 3 (m + 2); omega
        · have hmag1 : (FixedGrid.normalize r0.1).1 ≤ r0.1.1 := by
            unfold FixedGrid.normalize; dsimp only; omega
          have hmag2 : (FixedGrid.normalize r0.1).2 ≤ r0.1.2 := by
            unfold FixedGrid.normalize; dsimp only; omega
          have ht1 : (FixedGrid.trunc ((magnitude (FixedGrid.normalize r0.1)).gcd r0.2)
              (FixedGrid.normalize r0.1)).1 ≤ (FixedGrid.normalize r0.1).1 := Nat.div_le_self _ _
          have ht2 : (FixedGrid.trunc ((magnitude (FixedGrid.normalize r0.1)).gcd r0.2)
              (FixedGrid.normalize r0.1)).2 ≤ (FixedGrid.normalize r0.1).2 := Nat.div_le_self _ _
          have hd : r0.2 / (magnitude (FixedGrid.normalize r0.1)).gcd r0.2 ≤ r0.2 :=
            Nat.div_le_self _ _
          have h1 := h_raw'.1; have h2 := h_raw'.2.1; have h3 := h_raw'.2.2
          dsimp only; omega
      have hrc_le : rb^[3] (m + 2) + 1 ≤ reqCap m := by unfold reqCap; omega
      exact ⟨hred.1.trans_le hrc_le, hred.2.1.trans_le hrc_le, hred.2.2.trans_le hrc_le⟩
    have hans_ok : SizeOK (ob.cap.eval (reqCap m) 0) (E.run (x.1.1, req)).2 :=
      (SizeOK.pair_iff.mp (ob.size hreq_ok)).1
    have hgrads_ok : SizeOK (ob.cap.eval (reqCap m) 0) (E.run (x.1.1, req)).2.2 :=
      (SizeOK.pair_iff.mp hans_ok).2
    set B := ob.cap.eval (reqCap m) 0 + m + 2
    refine foldl_step_preserves_parts (gradWriteStep _) (fun b k => ⟨by simp [gradWriteStep],
      fun hb p hp => ?_⟩) _ bank hbank
    rcases List.mem_or_eq_of_mem_set hp with hp | rfl
    · exact hb p hp
    · have hgw_lt : (Coordinates.read (E.run (x.1.1, req)).2.2 k).2.2 < B + 2 := by
        unfold Coordinates.read
        cases he : (E.run (x.1.1, req)).2.2[k]? with
        | none => change 0 < B + 2; omega
        | some w =>
          have h := (sizeOK_floats_mem hgrads_ok (List.mem_of_getElem? he)).2.2.2
          change w.2.2 < B + 2; omega
      have htabB : ∀ v ∈ table, v < B + 2 := fun v hv => by have := htab' v hv; omega
      have hg : RatioLt (rb (B + 2)) (floatRatio x.2.2.1.1 x.2.2.1.2.1 x.2.2.2.2.1 table
          (Coordinates.read (E.run (x.1.1, req)).2.2 k)) :=
        floatRatio_lt (by omega) (by omega) htabB hgw_lt
      have hm_k := hread_m (st + k)
      have hp_k := hread_p (Coordinates.read x.1.2.2.2.2 (st + k)).1
      have hgeB : m + 2 ≤ rb (B + 2) := (show m + 2 ≤ B + 2 by omega).trans (rb_ge (B + 2))
      have hmf := memberFRaw_lt (B := rb (B + 2)) (rb_ge_two _)
        (lt_of_lt_of_le (show x.2.1.1 < m + 2 by omega) hgeB)
        ⟨lt_of_lt_of_le hp_k.1 hgeB, lt_of_lt_of_le hp_k.2 hgeB⟩
        ((sizeOK_ratio_lt hhR).mono (by omega))
        ((sizeOK_ratio_lt hαR).mono (by omega))
        ((sizeOK_ratio_lt hτR).mono (by omega))
        hg (hm_k.1.mono hgeB) (hm_k.2.1.mono hgeB) (hm_k.2.2.1.mono hgeB) (hm_k.2.2.2.mono hgeB)
      have h8eq : rb^[7] (rb (B + 2)) = rb^[8] (B + 2) := by rw [← Function.iterate_succ_apply]
      rw [h8eq] at hmf
      have hcv := convert_lt (B := rb^[8] (B + 2))
        (lt_of_lt_of_le (show x.2.1.1 < B + 2 by omega) (rb_iter_ge 8 (B + 2))) hmf
      have hBcap : loopValCap E ob m = mfCap B := rfl
      rw [hBcap]; unfold mfCap
      exact ⟨hcv.1.trans_le (by omega), hcv.2.trans_le (by omega)⟩
  · exact hsent _ _
  · exact hsent _ _
  · -- zeroWrite case
    set res := (sliceAct (i, x.1.2.2.1, x.1.2.2.2.1, memLen)).2
    set st := res.2.2.1
    set B := ob.cap.eval (reqCap m) 0 + m + 2
    refine foldl_step_preserves_parts (zeroWriteStep _) (fun b k => ⟨by simp [zeroWriteStep],
      fun hb p hp => ?_⟩) _ bank hbank
    rcases List.mem_or_eq_of_mem_set hp with hp | rfl
    · exact hb p hp
    · have hm_k := hread_m (st + k)
      have hp_k := hread_p (Coordinates.read x.1.2.2.2.2 (st + k)).1
      have hzero : RatioLt (B + 2) ((0, 0), 1) := by unfold RatioLt; dsimp only; omega
      have hmB : m + 2 ≤ B + 2 := by omega
      have hB2 : 2 ≤ B + 2 := by omega
      have hnB : x.2.1.1 < B + 2 := by omega
      have hmf := memberFRaw_lt (B := B + 2) hB2 hnB
        ⟨lt_of_lt_of_le hp_k.1 hmB, lt_of_lt_of_le hp_k.2 hmB⟩
        ((sizeOK_ratio_lt hhR).mono (by omega))
        ((sizeOK_ratio_lt hαR).mono (by omega))
        ((sizeOK_ratio_lt hτR).mono (by omega))
        hzero (hm_k.1.mono hmB) (hm_k.2.1.mono hmB) (hm_k.2.2.1.mono hmB) (hm_k.2.2.2.mono hmB)
      set R8 := rb^[8] (B + 2)
      have h78 : rb^[7] (B + 2) ≤ R8 := by
        simpa only [R8, Function.iterate_succ_apply'] using rb_ge (rb^[7] (B + 2))
      have hcv := convert_lt (B := R8)
        (lt_of_lt_of_le hnB (rb_iter_ge 8 (B + 2))) (hmf.mono h78)
      have hBcap : loopValCap E ob m = mfCap B := rfl
      rw [hBcap]; unfold mfCap
      change _ < R8 * R8 + B + 2 ∧ _ < R8 * R8 + B + 2
      exact ⟨hcv.1.trans_le (by omega), hcv.2.trans_le (by omega)⟩

def loopBound : IterationBound (Kernel.call (stepF E) (stepRegion E).plan.cost) where
  cap := loopEnv E ob
  inv := loopInv E ob
  start := by
    intro m y h
    obtain ⟨hrem, h2⟩ := SizeOK.pair_iff.mp h
    obtain ⟨hi, h3⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨hbank, h4⟩ := SizeOK.pair_iff.mp h3
    obtain ⟨horig, haux⟩ := SizeOK.pair_iff.mp h4
    obtain ⟨hl, h2l, hp⟩ := (sizeOK_parts_iff m y.2.2.1).mp hbank
    have hge := loopValCap_ge E ob m
    exact ⟨horig, haux, SizeOK.nat_iff.mp hrem,
      (SizeOK.nat_iff.mp hi).le.trans (Nat.le_add_right _ _),
      hl, h2l, fun p hpm => by have := hp p hpm; omega⟩
  step := by
    intro m k x y j hinv hr
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨horig, haux, hrem, hi, hl, h2l, hp⟩ := hinv
    obtain ⟨hslen, hsp⟩ := stepBank_bound E ob horig haux hp
    exact ⟨horig, haux, by change x.1 - 1 < m; omega,
      by change x.2.1 + 1 ≤ m + (k + 1); omega,
      by change (stepBank E x).length < m; omega,
      by change 2 * (stepBank E x).length < m; omega, hsp⟩
  fits := by
    intro m k y _ hinv
    rcases y with ⟨rem, i, bank, orig, aux⟩
    obtain ⟨horig, haux, hrem, hi, hl, h2l, hp⟩ := hinv
    dsimp only at horig haux hrem hi hl h2l hp
    have hge := loopValCap_ge E ob m
    change SizeOK (loopValCap E ob m + k) (rem, i, bank, orig, aux)
    refine SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
      SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
        SizeOK.pair_iff.mpr ⟨(sizeOK_parts_iff _ _).mpr ⟨by omega, by omega,
            fun p hpm => by have := hp p hpm; omega⟩,
          SizeOK.pair_iff.mpr ⟨horig.widen (by omega), haux.widen (by omega)⟩⟩⟩⟩

end LoopBound

theorem loop_run_never (k : ℕ) (y : Loop S) :
    Countdown.run loopNever (stepF E) k y = (stepF E)^[k] y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [Countdown.run, loopNever, if_pos rfl, ih]; rfl

noncomputable def loopRegion : VerifiedRegion (fun y : Loop S => (stepF E)^[y.1] y) :=
  (VerifiedRegion.countdown loopRem loopNever (stepF E) (stepRegion E) loopProbe
    (fun _ _ => rfl) (loopBound E (evalOutBound E))).congr (fun y => loop_run_never E y.1 y)

theorem loopRegion_cost (y : Loop S) :
    (loopRegion E).plan.cost y =
      Countdown.charge loopNever (stepF E) (stepRegion E).plan.cost y.1 y := rfl

/-! ## Prefix `preRegion`, suffix `postRegion`, and full `fullRegion` -/

abbrev PreIn (S : Type) := Ctx3 S × Mutable
abbrev P1 (S : Type) := (ℕ × ℕ × ℕ) × PreIn S
abbrev P2 (S : Type) := List Parts × (ℕ × ℕ) × PreIn S
abbrev P3 (S : Type) := (ℕ × ℕ) × List Parts × (ℕ × ℕ) × PreIn S
abbrev P4 (S : Type) := ℕ × ℕ × List Parts × (ℕ × ℕ) × PreIn S
abbrev P6 (S : Type) := ((ℕ × ℕ) × List ℕ) × List Parts × (ℕ × ℕ) × PreIn S
abbrev P7 (S : Type) := List ℕ × List Parts × (ℕ × ℕ) × PreIn S

noncomputable def pLen :
    VerifiedRegion (fun y : PreIn S =>
      ((y.1.1.2.2.1.length, y.1.1.2.2.2.2.length, y.2.1.1.length), y) : PreIn S → P1 S) := by
  let w := Wire.id (PreIn S)
  let c := w.fst
  let z := w.snd
  let li := Wire.pair c.fst.snd.snd.fst (Wire.pair c.fst.snd.snd.snd.snd z.fst.fst)
  let wIn := Wire.pair li
    (Wire.pair (Wire.pair c.fst.fst (Wire.pair c.fst.snd.fst
      (Wire.pair c.fst.snd.snd.snd.fst c.snd)))
    (Wire.pair z.fst.snd z.snd))
  let w' := Wire.id ((LenIn × (ℕ × ℕ × ℕ)) ×
    ((S × CtxScalars × List ℕ × W3) × ((List ColumnState × ℕ) × List ℕ)))
  let r := w'.snd
  let ctx := wCtx r.fst.fst r.fst.snd.fst w'.fst.fst.fst r.fst.snd.snd.fst
    w'.fst.fst.snd.fst r.fst.snd.snd.snd
  let mutW := wMut w'.fst.fst.snd.snd r.snd.fst r.snd.snd
  let wOut := Wire.pair w'.fst.snd (Wire.pair ctx mutW)
  exact (wrapStage wIn (by wires) lenRegion wOut (by wires)
    (show Growth (fun _ : PreIn S => (1 : ℕ)) from inferInstance)).congr (fun _ => rfl)

@[simp] theorem pLen_cost (y : PreIn S) : (pLen (S := S)).plan.cost y = 3 := rfl

noncomputable def pBank :
    VerifiedRegion (fun x : P1 S =>
      ((List.range x.1.2.2).map (zeroBankEntry x.1.2.2), (x.1.1, x.1.2.1), x.2) : P1 S → P2 S) := by
  let w := Wire.id (P1 S)
  let wIn := Wire.pair w.fst.snd.snd (Wire.pair (Wire.pair w.fst.fst w.fst.snd.fst) w.snd)
  let w' := Wire.id ((ℕ × List Parts) × ((ℕ × ℕ) × PreIn S))
  let wOut := Wire.pair w'.fst.snd w'.snd
  have hg : Growth (fun x : P1 S => 3 * x.1.2.2 + 4) := by
    letI : Growth (fun x : P1 S => x.1.2.2) := inferInstance
    letI : Growth (fun x : P1 S => 3 * x.1.2.2) := Growth.mul (f := fun _ => 3)
    exact Growth.add (g := fun _ => 4)
  exact (wrapStage wIn (by wires) zeroBankRegion wOut (by wires)
    (Growth.of_le (g := fun x : P1 S => 3 * x.1.2.2 + 4) (fun _ => le_rfl))).congr (fun _ => rfl)

@[simp] theorem pBank_cost (x : P1 S) : (pBank (S := S)).plan.cost x = 3 * x.1.2.2 + 6 := by
  change 1 + (3 * x.1.2.2 + 4) + 1 = _; omega

noncomputable def pMaxCap :
    VerifiedRegion (fun x : P2 S =>
      (maxCapAct (x.2.2.1.2.2.1.1, x.2.2.1.2.2.1.2.1), x) : P2 S → P3 S) := by
  let w := Wire.id (P2 S)
  let w3 := w.snd.snd.fst.snd
  let wIn := Wire.pair (Wire.pair w3.snd.fst.fst w3.snd.fst.snd.fst) w
  let w' := Wire.id ((ℕ × ℕ) × P2 S)
  let wOut := Wire.id ((ℕ × ℕ) × P2 S)
  exact (wrapStage wIn (by wires) maxCapRegion wOut (by wires)
    (show Growth (fun _ : P2 S => (1 : ℕ)) from inferInstance)).congr (fun _ => rfl)

@[simp] theorem pMaxCap_cost (x : P2 S) : (pMaxCap (S := S)).plan.cost x = 3 := rfl

noncomputable def pLog :
    VerifiedRegion (fun x : P3 S => (Nat.log2 x.1.1, x.1.2, x.2) : P3 S → P4 S) := by
  let w := Wire.id (P3 S)
  let wIn := Wire.pair w.fst.fst (Wire.pair w.fst.snd w.snd)
  let w' := Wire.id (ℕ × ℕ × P2 S)
  let wOut := Wire.id (ℕ × ℕ × P2 S)
  have hg : Growth (fun x : P3 S => 2 * Nat.log2 x.1.1 + 3) := by
    letI : Growth (fun x : P3 S => x.1.1) := inferInstance
    letI : Growth (fun x : P3 S => 2 * x.1.1) := Growth.mul (f := fun _ => 2)
    letI : Growth (fun x : P3 S => 2 * x.1.1 + 3) := Growth.add (g := fun _ => 3)
    exact Growth.of_le (g := fun x : P3 S => 2 * x.1.1 + 3) (fun x => by
      have := Nat.log2_le_self x.1.1; omega)
  exact (wrapStage wIn (by wires) Exit.Pass.logRegion wOut (by wires)
    (Growth.of_le (g := fun x : P3 S => 2 * Nat.log2 x.1.1 + 3) (fun _ => le_rfl))).congr
    (fun _ => rfl)

@[simp] theorem pLog_cost (x : P3 S) : (pLog (S := S)).plan.cost x = 2 * Nat.log2 x.1.1 + 5 := by
  change 1 + (2 * Nat.log2 x.1.1 + 3) + 1 = _; omega

noncomputable def pAdd2 :
    VerifiedRegion (fun x : P4 S => (x.1 + 2, x.2) : P4 S → P4 S) := by
  let w := Wire.id (P4 S)
  let wIn := Wire.id (P4 S)
  let wOut := Wire.id (P4 S)
  exact (wrapStage wIn (by wires) Exit.Pass.add2Region wOut (by wires)
    (show Growth (fun _ : P4 S => (1 : ℕ)) from inferInstance)).congr (fun _ => rfl)

@[simp] theorem pAdd2_cost (x : P4 S) : (pAdd2 (S := S)).plan.cost x = 3 := rfl

noncomputable def pTabFill :
    VerifiedRegion (fun x : P4 S =>
      (((x.1, x.2.1), (List.range x.1).map (Exit.Pass.tableEntry (x.1, x.2.1))), x.2.2) :
      P4 S → P6 S) := by
  let w := Wire.id (P4 S)
  let wIn := Wire.pair (Wire.pair w.fst w.snd.fst) w.snd.snd
  let wOut := Wire.id (P6 S)
  have hg : Growth (fun x : P4 S => 3 * x.1 + 4) := by
    letI : Growth (fun x : P4 S => x.1) := inferInstance
    letI : Growth (fun x : P4 S => 3 * x.1) := Growth.mul (f := fun _ => 3)
    exact Growth.add (g := fun _ => 4)
  exact (wrapStage wIn (by wires) Exit.Pass.tableFillRegion wOut (by wires)
    (Growth.of_le (g := fun x : P4 S => 3 * x.1 + 4) (fun _ => le_rfl))).congr (fun _ => rfl)

@[simp] theorem pTabFill_cost (x : P4 S) : (pTabFill (S := S)).plan.cost x = 3 * x.1 + 6 := by
  change 1 + (3 * x.1 + 4) + 1 = _; omega

noncomputable def pTab :
    VerifiedRegion (fun x : P6 S =>
      ((List.range x.1.1.1).foldl (Exit.Pass.tableStep x.1.1) x.1.2, x.2) : P6 S → P7 S) := by
  let wIn := Wire.id (P6 S)
  let w' := Wire.id (((ℕ × ℕ) × List ℕ) × P2 S)
  let wOut := Wire.pair w'.fst.snd w'.snd
  have hg : Growth (fun x : P6 S => 4 * x.1.1.1 + 3) := by
    letI : Growth (fun x : P6 S => x.1.1.1) := inferInstance
    letI : Growth (fun x : P6 S => 4 * x.1.1.1) := Growth.mul (f := fun _ => 4)
    exact Growth.add (g := fun _ => 3)
  exact (wrapStage wIn (by wires) Exit.Pass.tableRegion wOut (by wires)
    (Growth.of_le (g := fun x : P6 S => 4 * x.1.1.1 + 3) (fun _ => le_rfl))).congr (fun _ => rfl)

@[simp] theorem pTab_cost (x : P6 S) : (pTab (S := S)).plan.cost x = 4 * x.1.1.1 + 5 := by
  change 1 + (4 * x.1.1.1 + 3) + 1 = _; omega

noncomputable def pInit :
    VerifiedRegion (fun x : P7 S =>
      (x.2.2.1.1, 0, x.2.1, x.2.2.2, (x.2.2.1.2, x.1)) : P7 S → Loop S) := by
  let w := Wire.id (P7 S)
  let wOut := wLoop w.snd.snd.fst.fst (Wire.zero (P7 S)) w.snd.fst w.snd.snd.snd.fst
    w.snd.snd.snd.snd w.snd.snd.fst.snd w.fst
  exact (wired wOut (by wires)).congr (fun _ => rfl)

@[simp] theorem pInit_cost (x : P7 S) : (pInit (S := S)).plan.cost x = 1 := rfl

def preF (y : PreIn S) : Loop S :=
  (y.1.1.2.2.1.length, 0, List.replicate y.2.1.1.length (0, 0), y,
    (y.1.1.2.2.2.2.length, powTable y.1.2.2.1.1 y.1.2.2.1.2.1))

noncomputable def preRegion : VerifiedRegion (preF (S := S)) :=
  (((((((opq (pLen (S := S))).thenDo (opq (pBank (S := S)))).thenDo
    (opq (pMaxCap (S := S)))).thenDo (opq (pLog (S := S)))).thenDo
    (opq (pAdd2 (S := S)))).thenDo (opq (pTabFill (S := S)))).thenDo
    (opq (pTab (S := S)))).thenDo (opq (pInit (S := S))) |>.congr (fun y => by
      dsimp only [fn, preF, pLen, pBank, pMaxCap, pLog, pAdd2, pTabFill, pTab, pInit,
        maxCapAct, powTable]
      rw [zeroBank_eq])

theorem preRegion_cost (y : PreIn S) :
    (preRegion (S := S)).plan.cost y ≤
      3 * y.2.1.1.length + 9 * Nat.log2 (max y.1.2.2.1.1 y.1.2.2.1.2.1) + 46 := by
  unfold preRegion
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, opq_cost, pLen_cost,
    pBank_cost, pMaxCap_cost, pLog_cost, pAdd2_cost, pTabFill_cost, pTab_cost, pInit_cost]
  dsimp only [fn, pLen, pBank, pMaxCap, pLog, pAdd2, pTabFill, pTab, pInit, maxCapAct]
  omega

noncomputable def postRegion :
    VerifiedRegion (fun y : Loop S => (y.2.2.2.1, y.2.2.1) : Loop S → PreIn S × List Parts) := by
  let w := Wire.id (Loop S)
  let wOut := Wire.pair w.snd.snd.snd.fst w.snd.snd.fst
  exact (wired wOut (by wires)).congr (fun _ => rfl)

@[simp] theorem postRegion_cost (y : Loop S) : (postRegion (S := S)).plan.cost y = 1 := rfl

theorem iterate_stepF_props (k : ℕ) (y : Loop S)
    (hml : y.2.2.2.2.1 = y.2.2.2.1.1.1.2.2.2.2.length)
    (htab : y.2.2.2.2.2 = powTable y.2.2.2.1.1.2.2.1.1 y.2.2.2.1.1.2.2.1.2.1) :
    ((stepF E)^[k] y).2.1 = y.2.1 + k ∧
    ((stepF E)^[k] y).2.2.2.1 = y.2.2.2.1 ∧
    ((stepF E)^[k] y).2.2.2.2 = y.2.2.2.2 ∧
    ((stepF E)^[k] y).2.2.1 =
      (List.range k).foldl
        (fun bank j => (blockWrites' E y.2.2.2.1.1 y.2.2.2.1.2 (y.2.1 + j)).foldl
          (fun b p => b.set p.1 p.2) bank)
        y.2.2.1 := by
  induction k with
  | zero => exact ⟨by simp, rfl, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hi, horig, haux, hbank⟩ := ih
    rw [Function.iterate_succ_apply', List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    set st := (stepF E)^[k] y
    have hst_ml : st.2.2.2.2.1 = st.2.2.2.1.1.1.2.2.2.2.length := by rw [haux, horig]; exact hml
    have hst_tab : st.2.2.2.2.2 = powTable st.2.2.2.1.1.2.2.1.1 st.2.2.2.1.1.2.2.1.2.1 := by
      rw [haux, horig]; exact htab
    have hsb := stepBank_eq_blockWrites E st hst_ml hst_tab
    rw [horig, hi, hbank] at hsb
    exact ⟨by change st.2.1 + 1 = y.2.1 + (k + 1); omega,
      by change st.2.2.2.1 = _; exact horig,
      by change st.2.2.2.2 = _; exact haux,
      by change stepBank E st = _; exact hsb⟩

noncomputable def fullRegion :
    VerifiedRegion (fun y : PreIn S => (y, residualF' E y)) :=
  (((opq (preRegion (S := S))).thenDo (opq (loopRegion E))).thenDo
    (opq (postRegion (S := S)))).congr (fun y => by
      dsimp only [fn, preRegion, loopRegion, postRegion]
      have h := iterate_stepF_props E y.1.1.2.2.1.length (preF y) rfl rfl
      have h1 : ((stepF E)^[y.1.1.2.2.1.length] (preF y)).2.2.2.1 = y := h.2.1
      have h2 : ((stepF E)^[y.1.1.2.2.1.length] (preF y)).2.2.1 = residualF' E y := by
        simpa only [preF, Nat.zero_add, residualF'] using h.2.2.2
      exact Prod.ext h1 h2)

/-! ## Cost bound under `ResBounded`-style word bounds -/

private theorem fits_add_raw {a b : Ratio} {w v : ℕ} (ha : Fits a w) (hb : Fits b v) :
    Fits (aAdd a b) (w + v + 1) := by
  have h1 : b.2 * magnitude a.1 ≤ 2 ^ (w + v) := by
    rw [Nat.add_comm w v, Nat.pow_add]; exact Nat.mul_le_mul hb.den ha.num
  have h2 : a.2 * magnitude b.1 ≤ 2 ^ (w + v) := by
    rw [Nat.pow_add]; exact Nat.mul_le_mul ha.den hb.num
  unfold aAdd addRaw
  refine ⟨?_, ?_⟩
  · apply (FixedGrid.add_magnitude _ _).trans
    rw [FixedGrid.scale_magnitude, FixedGrid.scale_magnitude, Nat.pow_succ]
    dsimp only
    omega
  · change a.2 * b.2 ≤ _
    have h : a.2 * b.2 ≤ 2 ^ (w + v) := by
      rw [Nat.pow_add]; exact Nat.mul_le_mul ha.den hb.den
    exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem fits_mul_raw {a b : Ratio} {w v : ℕ} (ha : Fits a w) (hb : Fits b v) :
    Fits (aMul a b) (w + v) := by
  unfold aMul mulRaw
  exact Fits.mul ha hb

private theorem aMul_canonical (a b : Ratio) :
    (aMul a b).1.1 = 0 ∨ (aMul a b).1.2 = 0 :=
  FixedGrid.normalize_canonical _

private theorem log2_le_of_le_pow {a b : ℕ} (h : a ≤ 2 ^ b) : a.log2 ≤ b := by
  rw [Nat.log2_eq_log_two]
  calc Nat.log 2 a ≤ Nat.log 2 (2 ^ b) := Nat.log_mono_right h
    _ = b := Nat.log_pow (by decide) b

private theorem reduceWork_rawReq_le {w n : ℕ} {hR : Ratio} {m : CtxMember} {p : Parts}
    (hn : n ≤ 2 ^ w) (hh : Fits hR w) (hm : Fits m.2.1 w) (hp : magnitude p ≤ 2 ^ w) :
    reduceWork (aMul (safeRatio m.2.1) (factorR n hR p)) ≤ 36 * w + 35 := by
  have hsp : Fits (safeRatio (p, n)) w := by
    refine safeRatio_fits ⟨hp, hn⟩
  have hf1 : Fits (aMul (safeRatio hR) (safeRatio (p, n))) (w + w) :=
    fits_mul_raw (safeRatio_fits hh) hsp
  have h1 : Fits ((1, 0), 1) 0 := ⟨by simp [magnitude], by simp⟩
  have hf2 : Fits (factorR n hR p) (2 * w + 1) := by
    unfold factorR
    have := fits_add_raw h1 hf1
    simpa only [Nat.zero_add, show w + w + 1 = 2 * w + 1 by omega] using this
  have hraw : Fits (aMul (safeRatio m.2.1) (factorR n hR p)) (3 * w + 1) := by
    have := fits_mul_raw (safeRatio_fits hm) hf2
    simpa only [show w + (2 * w + 1) = 3 * w + 1 by omega] using this
  have hcan := aMul_canonical (safeRatio m.2.1) (factorR n hR p)
  set r := aMul (safeRatio m.2.1) (factorR n hR p)
  have hsum_eq : r.1.1 + r.1.2 = magnitude r.1 := by
    unfold magnitude
    rcases hcan with h0 | h0 <;> simp [h0]
  have hl1 : (r.1.1 + r.1.2).log2 ≤ 3 * w + 1 := by
    rw [hsum_eq]; exact log2_le_of_le_pow hraw.num
  have hl2 : r.2.log2 ≤ 3 * w + 1 := log2_le_of_le_pow hraw.den
  unfold reduceWork
  omega

private theorem charge_le_range (price : Loop S → ℕ) (k : ℕ) (y : Loop S) (c : ℕ → ℕ)
    (h : ∀ j < k, price ((stepF E)^[j] y) ≤ c j) :
    Countdown.charge loopNever (stepF E) price k y ≤
      (∑ j ∈ Finset.range k, (c j + 2)) + 1 := by
  induction k generalizing y c with
  | zero => simp [Countdown.charge]
  | succ k ih =>
    rw [Countdown.charge, loopNever, if_pos rfl, Finset.sum_range_succ']
    have h0 := h 0 (Nat.succ_pos _)
    have hrest := ih (stepF E y) (fun j => c (j + 1)) (fun j hj => by
      have := h (j + 1) (by omega)
      simpa only [Function.iterate_succ_apply] using this)
    simp only [Function.iterate_zero, id_eq] at h0
    omega

theorem fullRegion_cost (y : PreIn S) (w : ℕ)
    (hn : y.1.2.1.1 ≤ 2 ^ w) (hM : y.1.2.2.1.1 ≤ 2 ^ w) (hT : y.1.2.2.1.2.1 ≤ 2 ^ w)
    (hh : Fits y.1.1.2.1.2.2.2.1.1 w)
    (hm : ∀ m ∈ y.1.1.2.2.2.2, Fits m.2.1 w)
    (hp : ∀ p ∈ y.2.1.1, magnitude p ≤ 2 ^ w) :
    (fullRegion E).plan.cost y ≤
      ∑ i ∈ Finset.range y.1.1.2.2.1.length, callCost' E y i +
        100 * (y.2.1.1.length + y.1.1.2.2.1.length +
          ∑ i ∈ Finset.range y.1.1.2.2.1.length, (rowsAt' y.1 i).length + 1) * (w + 1) ^ 1 := by
  set q := y.1.1.2.2.1.length
  set N := y.2.1.1.length
  have hfull : (fullRegion E).plan.cost y =
      (preRegion (S := S)).plan.cost y + (loopRegion E).plan.cost (preF y) + 1 := by
    unfold fullRegion
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, opq_cost, postRegion_cost]
    rfl
  rw [hfull]
  have hpre := preRegion_cost (S := S) y
  have hlogMT : Nat.log2 (max y.1.2.2.1.1 y.1.2.2.1.2.1) ≤ w :=
    log2_le_of_le_pow (max_le hM hT)
  have hloop : (loopRegion E).plan.cost (preF y) ≤
      (∑ i ∈ Finset.range q,
        (callCost' E y i + (rowsAt' y.1 i).length * (36 * w + 63) + 43)) + 1 := by
    rw [loopRegion_cost]
    refine (charge_le_range E (stepRegion E).plan.cost q (preF y)
      (fun i => callCost' E y i + (rowsAt' y.1 i).length * (36 * w + 63) + 41)
      (fun i hi => ?_)).trans (Nat.add_le_add_right (Finset.sum_le_sum fun i _ => by omega) 1)
    have hprops := iterate_stepF_props E i (preF y) rfl rfl
    set st := (stepF E)^[i] (preF y)
    have hst_i : st.2.1 = i := by simpa only [preF, Nat.zero_add] using hprops.1
    have hst_orig : st.2.2.2.1 = y := hprops.2.1
    have hst_aux : st.2.2.2.2 = (y.1.1.2.2.2.2.length, powTable y.1.2.2.1.1 y.1.2.2.1.2.1) :=
      hprops.2.2.1
    have hsc := stepRegion_cost E st
    dsimp only at hsc
    rw [hst_i, hst_orig, hst_aux] at hsc
    dsimp only at hsc
    have hlen_eq : (sliceAct (i, y.1.1.2.2.1, y.1.1.2.2.2.1, y.1.1.2.2.2.2.length)).2.2.2.2.1 =
        (rowsAt' y.1 i).length := by
      dsimp only [sliceAct]
      exact (slice_length_eq y.1.1.2.2.2 i).symm
    have hst_eq : (sliceAct (i, y.1.1.2.2.1, y.1.1.2.2.2.1, y.1.1.2.2.2.2.length)).2.2.2.1 =
        Segments.start y.1.1.2.2.2 i := rfl
    have hbid_eq : (sliceAct (i, y.1.1.2.2.1, y.1.1.2.2.2.1, y.1.1.2.2.2.2.length)).2.1 =
        (headAt' y.1 i).1 := rfl
    have hcalls := calls'_iff_flags y.1 y.2 i
    refine hsc.trans ?_
    split_ifs with hc
    · have hct : calls' y.1 y.2 i = true := hcalls.mp hc
      set ri0 : RawReqIn := ((sliceAct (i, y.1.1.2.2.1, y.1.1.2.2.2.1, y.1.1.2.2.2.2.length)).2.2.2.1,
        (sliceAct (i, y.1.1.2.2.1, y.1.1.2.2.2.1, y.1.1.2.2.2.2.length)).2.2.2.2.1,
        y.1.2.1.1, y.1.1.2.1.2.2.2.1.1, y.1.1.2.2.2.2, y.2.1.1)
      have hreq : ((sliceAct (i, y.1.1.2.2.1, y.1.1.2.2.2.1, y.1.1.2.2.2.2.length)).2.1,
          y.1.2.2.2.1, y.1.2.2.2.2.1, y.1.2.2.2.2.2,
          ((List.range (sliceAct (i, y.1.1.2.2.1, y.1.1.2.2.2.1,
            y.1.1.2.2.2.2.length)).2.2.2.2.1).map (rawReqEntry ri0)).map reduce) =
          request' y.1 y.2 i := by
        dsimp only [ri0]
        rw [hbid_eq, hst_eq, hlen_eq]
        unfold request'; congr 1; congr 1; congr 1; congr 1
        exact rawReq_reduce_eq y.1 y.2 i
      rw [hreq]
      have hcc : E.region.plan.cost (y.1.1.1, request' y.1 y.2 i) = callCost' E y i := by
        unfold callCost'; rw [if_pos hct]
      rw [hcc]
      dsimp only [ri0]
      rw [hst_eq, hlen_eq]
      -- Bound sum of reduceWork + 4 over rawReqEntry
      set rawL := (List.range (rowsAt' y.1 i).length).map
        (rawReqEntry (Segments.start y.1.1.2.2.2 i, (rowsAt' y.1 i).length, y.1.2.1.1,
          y.1.1.2.1.2.2.2.1.1, y.1.1.2.2.2.2, y.2.1.1))
      have hrawL_len : rawL.length = (rowsAt' y.1 i).length := by simp [rawL]
      have hsum_le : (rawL.map fun a => reduceWork a + 4).sum ≤
          (rowsAt' y.1 i).length * (36 * w + 39) := by
        have h1 : ∀ a ∈ rawL, reduceWork a + 4 ≤ 36 * w + 39 := by
          intro a ha
          simp only [rawL, List.mem_map, List.mem_range] at ha
          obtain ⟨k, hk, rfl⟩ := ha
          unfold rawReqEntry; dsimp only
          have hm_k : Fits (Coordinates.read y.1.1.2.2.2.2
              (Segments.start y.1.1.2.2.2 i + k)).2.1 w := by
            unfold Coordinates.read
            cases he : y.1.1.2.2.2.2[Segments.start y.1.1.2.2.2 i + k]? with
            | none => change Fits ((0, 0), 0) w; exact ⟨by simp [magnitude], by simp⟩
            | some mem => exact hm mem (List.mem_of_getElem? he)
          have hp_k : magnitude (Coordinates.read y.2.1.1
              (Coordinates.read y.1.1.2.2.2.2 (Segments.start y.1.1.2.2.2 i + k)).1) ≤ 2 ^ w := by
            set idx := (Coordinates.read y.1.1.2.2.2.2 (Segments.start y.1.1.2.2.2 i + k)).1
            unfold Coordinates.read
            cases he : y.2.1.1[idx]? with
            | none => change magnitude (0, 0) ≤ 2 ^ w; simp [magnitude]
            | some pt => exact hp pt (List.mem_of_getElem? he)
          have hrw := reduceWork_rawReq_le hn hh hm_k hp_k
          omega
        have hlist_sum : ∀ (xs : List Ratio), (∀ a ∈ xs, reduceWork a + 4 ≤ 36 * w + 39) →
            (xs.map fun a => reduceWork a + 4).sum ≤ xs.length * (36 * w + 39) := by
          intro xs
          induction xs with
          | nil => intro _; simp
          | cons hd tl ih =>
            intro hall
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have hhd := hall hd (List.mem_cons_self ..)
            have htl := ih fun a ha => hall a (List.mem_cons_of_mem _ ha)
            nlinarith
        exact (hlist_sum rawL h1).trans (by rw [hrawL_len])
      have hmul_eq : (rowsAt' y.1 i).length * (36 * w + 39) + 24 * (rowsAt' y.1 i).length =
          (rowsAt' y.1 i).length * (36 * w + 63) := by ring
      omega
    · rw [hlen_eq]
      have : (rowsAt' y.1 i).length * 13 ≤ (rowsAt' y.1 i).length * (36 * w + 63) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
  have hsum_split : ∑ i ∈ Finset.range q,
      (callCost' E y i + (rowsAt' y.1 i).length * (36 * w + 63) + 43) =
      (∑ i ∈ Finset.range q, callCost' E y i) +
      (∑ i ∈ Finset.range q, (rowsAt' y.1 i).length) * (36 * w + 63) + 43 * q := by
    simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_comm q 43]
  rw [hsum_split] at hloop
  set L := ∑ i ∈ Finset.range q, (rowsAt' y.1 i).length
  rw [pow_one]
  have hL : L * (36 * w + 63) ≤ 63 * L * (w + 1) := by nlinarith
  have hN : 3 * N ≤ 100 * N * (w + 1) := by nlinarith
  have hq : 43 * q ≤ 100 * q * (w + 1) := by nlinarith
  have hc : 9 * w + 48 ≤ 100 * (w + 1) := by omega
  nlinarith

end Source
end BlockFlow.Word.Residual.Region
