import BlockFlow.Word.BlockStep
import BlockFlow.Word.Trial.Copy

/-! # Lifts of the block-step callback and context copy to `FullCtx` -/

set_option autoImplicit false

namespace BlockFlow.Word.Setup.Lift

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Formalgo Formalgo.Lib.IR MachineKit.Control MachineKit.Portable
open BlockFlow.Word.Eval BlockFlow.Word.Trial BlockFlow.Word.BlockStep
open BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine.FlagRetry.Glue BlockFlow.Word.Trial.ContextLoop BlockFlow.Word.Trial.HeadCopy

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

abbrev ResWords := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

abbrev FullCtx (S : Type) := Ctx S × ResWords

/-- Copy a scalar-only type (`Layout.count = 0`) in one routing step. -/
noncomputable def scalarCopy (A : Type) [MachineKit.Control.Layout A] [Formalgo.Code A ℕ]
    (h : MachineKit.Control.Layout.count (A := A) = 0) :
    VerifiedRegion (fun x : A => (x, x)) :=
  wired ((Wire.id A).pair (Wire.id A)) (by
    change (List.range (MachineKit.Control.Layout.count (A := A)) ++
      List.range (MachineKit.Control.Layout.count (A := A))).Nodup
    rw [h]
    simp)

theorem scalarCopy_cost (A : Type) [MachineKit.Control.Layout A] [Formalgo.Code A ℕ]
    (h : MachineKit.Control.Layout.count (A := A) = 0) (x : A) :
    (scalarCopy A h).plan.cost x = 1 := rfl

private noncomputable def rawRowsCopy :
    VerifiedRegion (fun x : ℕ × List ℕ => (x, x)) :=
  prodCopy natCopy natList

private theorem rawRowsCopy_cost (x : ℕ × List ℕ) :
    rawRowsCopy.plan.cost x = 3 * x.2.length + 7 := by
  have h1 : ∀ n, natCopy.plan.cost n = 1 := natCopy_cost
  have h2 : ∀ l, natList.plan.cost l = 3 * l.length + 4 := fun _ => rfl
  simp only [rawRowsCopy, prodCopy_cost, h1, h2]
  omega

private theorem rows_payload_le_metric {A B : Type} [Formalgo.Code A ℕ] [Formalgo.Code B ℕ]
    (xs : List (A × B)) : (MachineKit.Control.rows xs).2.length ≤ inputMetric xs := by
  have h1 := length_le_inputMetric xs
  have h2 : (Formalgo.Code.encode (Value := ℕ) xs).length =
      (MachineKit.Control.rows xs).2.length + 1 := by
    change (xs.length :: (MachineKit.Control.rows xs).2).length = _
    simp
  omega

/-- Copy any packed record list `List (A × B)` by copying its underlying `(length, payload)`
representation `(ℕ × List ℕ)`, with zero macro overhead. -/
noncomputable def copyRowList (A B : Type) [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] :
    VerifiedRegion (fun xs : List (A × B) => (xs, xs)) where
  plan :=
    ⟨Kernel.call (fun xs => (xs, xs)) (fun xs => rawRowsCopy.plan.cost (MachineKit.Control.rows xs)),
     fun xs => rawRowsCopy.plan.cost (MachineKit.Control.rows xs) + 1,
     fun xs => ⟨(xs, xs), rawRowsCopy.plan.cost (MachineKit.Control.rows xs) + 1,
       Kernel.call_run _ _ xs, rfl, le_rfl⟩⟩
  growth := by
    refine ⟨8, 1, fun xs => ?_⟩
    change rawRowsCopy.plan.cost (MachineKit.Control.rows xs) + 1 ≤ 8 * (inputMetric xs + 2) ^ 1
    rw [rawRowsCopy_cost]
    have hlen := rows_payload_le_metric xs
    simp only [pow_one]
    omega
  limit := rawRowsCopy.limit
  code :=
    { stmt := rawRowsCopy.code.stmt
      formed := rawRowsCopy.code.formed
      factor := rawRowsCopy.code.factor
      range := rawRowsCopy.code.range
      sound := by
        intro W xs y k st hrun hr
        obtain ⟨rfl, rfl⟩ := hrun
        have hr' : Resident rawRowsCopy.limit W (MachineKit.Control.rows xs) st :=
          ⟨hr.room, hr.input, hr.output, hr.heap, hr.space, hr.bounded, hr.fits, hr.values⟩
        obtain ⟨y', j, h1, h2, h3⟩ := rawRowsCopy.plan.correct (MachineKit.Control.rows xs)
        subst h2
        obtain ⟨out, steps, hrun', hres', hsteps⟩ := rawRowsCopy.code.sound h1 hr'
        have hle : j ≤ rawRowsCopy.plan.cost (MachineKit.Control.rows xs) + 1 :=
          h3.trans (Nat.le_succ _)
        have hmono : rawRowsCopy.code.range.eval W j ≤
            rawRowsCopy.code.range.eval W
              (rawRowsCopy.plan.cost (MachineKit.Control.rows xs) + 1) :=
          rawRowsCopy.code.range.mono le_rfl hle
        have hres'' := hres'.widen hmono
        refine ⟨out, steps, hrun'.widen hmono,
          ⟨hres''.room, hres''.input, hres''.output, hres''.heap, hres''.space,
           hres''.bounded, hres''.fits, hres''.values⟩,
          hsteps.trans (Nat.mul_le_mul_left _ hle)⟩ }

theorem copyRowList_cost (A B : Type) [Formalgo.Code A ℕ] [Formalgo.Code B ℕ]
    (xs : List (A × B)) :
    (copyRowList A B).plan.cost xs = 3 * (MachineKit.Control.rows xs).2.length + 8 := by
  change rawRowsCopy.plan.cost (MachineKit.Control.rows xs) + 1 = _
  rw [rawRowsCopy_cost]

/-- Lift a verified region producing the raw `(length, payload)` representation of `f x`
to a verified region producing `f x : List (A × B)`, with identical cost and zero macro
compilation on `List (A × B)`. -/
noncomputable def liftRowsRegion {X A B : Type}
    [MachineKit.Control.Layout X] [Formalgo.Code X ℕ]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ]
    (f : X → List (A × B))
    (reg : VerifiedRegion (fun x : X => (x, MachineKit.Control.rows (f x)))) :
    VerifiedRegion (fun x : X => (x, f x)) where
  plan :=
    ⟨Kernel.call (fun x => (x, f x)) reg.plan.cost, fun x => reg.plan.cost x + 1,
     fun x => ⟨(x, f x), reg.plan.cost x + 1, Kernel.call_run _ _ x, rfl, le_rfl⟩⟩
  growth := by
    letI := reg.growth
    infer_instance
  limit := reg.limit
  code :=
    { stmt := reg.code.stmt
      formed := reg.code.formed
      factor := reg.code.factor
      range := reg.code.range
      sound := by
        intro W x y k st hrun hr
        obtain ⟨rfl, rfl⟩ := hrun
        obtain ⟨y', j, h1, h2, h3⟩ := reg.plan.correct x
        subst h2
        obtain ⟨out, steps, hrun', hres', hsteps⟩ := reg.code.sound h1 hr
        have hle : j ≤ reg.plan.cost x + 1 := h3.trans (Nat.le_succ _)
        have hmono : reg.code.range.eval W j ≤ reg.code.range.eval W (reg.plan.cost x + 1) :=
          reg.code.range.mono le_rfl hle
        have hres'' := hres'.widen hmono
        refine ⟨out, steps, hrun'.widen hmono,
          ⟨hres''.room, hres''.input, hres''.output, hres''.heap, hres''.space,
           hres''.bounded, hres''.fits, hres''.values⟩,
          hsteps.trans (Nat.mul_le_mul_left _ hle)⟩ }

theorem liftRowsRegion_cost {X A B : Type}
    [MachineKit.Control.Layout X] [Formalgo.Code X ℕ]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ]
    (f : X → List (A × B))
    (reg : VerifiedRegion (fun x : X => (x, MachineKit.Control.rows (f x)))) (x : X) :
    (liftRowsRegion f reg).plan.cost x = reg.plan.cost x + 1 := rfl

/-- Reinterpret a region producing `(rows (f x), g x)` as a region producing `(f x, g x)`. -/
noncomputable def castRowsRegion {X Y A B : Type}
    [MachineKit.Control.Layout X] [Formalgo.Code X ℕ]
    [MachineKit.Control.Layout Y]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ]
    {raw : X → (ℕ × List ℕ) × Y}
    (reg : VerifiedRegion raw)
    (f : X → List (A × B))
    (hrows : ∀ x, MachineKit.Control.rows (f x) = (raw x).1) :
    VerifiedRegion (fun x : X => (f x, (raw x).2)) where
  plan :=
    ⟨Kernel.call (fun x => (f x, (raw x).2)) reg.plan.cost, fun x => reg.plan.cost x + 1,
     fun x => ⟨(f x, (raw x).2), reg.plan.cost x + 1, Kernel.call_run _ _ x, rfl, le_rfl⟩⟩
  growth := by
    letI := reg.growth
    infer_instance
  limit := reg.limit
  code :=
    { stmt := reg.code.stmt
      formed := reg.code.formed
      factor := reg.code.factor
      range := reg.code.range
      sound := by
        intro W x y k st hrun hr
        obtain ⟨rfl, rfl⟩ := hrun
        obtain ⟨y', j, h1, h2, h3⟩ := reg.plan.correct x
        subst h2
        obtain ⟨out, steps, hrun', hres', hsteps⟩ := reg.code.sound h1 hr
        have hle : j ≤ reg.plan.cost x + 1 := h3.trans (Nat.le_succ _)
        have hmono : reg.code.range.eval W j ≤ reg.code.range.eval W (reg.plan.cost x + 1) :=
          reg.code.range.mono le_rfl hle
        have hres'' := hres'.widen hmono
        have hpair : (MachineKit.Control.rows (f x), (raw x).2) = raw x :=
          Prod.ext (hrows x) rfl
        have hres''' : Resident reg.limit (reg.code.range.eval W (reg.plan.cost x + 1))
            (MachineKit.Control.rows (f x), (raw x).2) out := by
          rw [hpair]; exact hres''
        refine ⟨out, steps, hrun'.widen hmono,
          ⟨hres'''.room, hres'''.input, hres'''.output, hres'''.heap, hres'''.space,
           hres'''.bounded, hres'''.fits, hres'''.values⟩,
          hsteps.trans (Nat.mul_le_mul_left _ hle)⟩ }

theorem castRowsRegion_cost {X Y A B : Type}
    [MachineKit.Control.Layout X] [Formalgo.Code X ℕ]
    [MachineKit.Control.Layout Y]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ]
    {raw : X → (ℕ × List ℕ) × Y}
    (reg : VerifiedRegion raw)
    (f : X → List (A × B))
    (hrows : ∀ x, MachineKit.Control.rows (f x) = (raw x).1) (x : X) :
    (castRowsRegion reg f hrows).plan.cost x = reg.plan.cost x + 1 := rfl

theorem flatMap_words_eq_range {R : Type} [Formalgo.Code R ℕ]
    (W N : ℕ) (hW : 0 < W) (g : ℕ → R) (h : ℕ → ℕ)
    (hlen : ∀ i < N, (MachineKit.Control.words (g i)).length = W)
    (hget : ∀ i (hi : i < N), ∀ s (hs : s < W),
      h (W * i + s) = (MachineKit.Control.words (g i))[s]'(by rw [hlen i hi]; exact hs)) :
    (List.range (W * N)).map h = ((List.range N).map g).flatMap MachineKit.Control.words := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hmul : W * (N + 1) = W * N + W := Nat.mul_succ W N
    rw [hmul, List.range_add, List.map_append, List.range_succ, List.map_append,
      List.map_singleton, List.flatMap_append, List.flatMap_singleton]
    congr 1
    · exact ih (fun i hi => hlen i (by omega)) (fun i hi s hs => hget i (by omega) s hs)
    · apply List.ext_getElem
      · simp [hlen N (Nat.lt_succ_self N)]
      · intro s hs1 hs2
        have hs : s < W := by simpa using hs1
        simp only [List.getElem_map, List.getElem_range]
        exact hget N (Nat.lt_succ_self N) s hs

noncomputable def blockDataCopy : VerifiedRegion (fun x : BlockData => (x, x)) :=
  prodCopy (scalarCopy CtxScalars rfl)
    (prodCopy (copyRowList ℕ (ℕ × ℕ × ℕ))
      (prodCopy natList (copyRowList ℕ (Ratio × Ratio × Ratio × Ratio))))

noncomputable def restCtxCopy : VerifiedRegion (fun x : BlockData × ResWords => (x, x)) :=
  prodCopy blockDataCopy (scalarCopy ResWords rfl)

theorem restCtxCopy_cost_eq (x : BlockData × ResWords) :
    restCtxCopy.plan.cost x =
      3 * (MachineKit.Control.rows x.1.2.1).2.length +
      3 * x.1.2.2.1.length +
      3 * (MachineKit.Control.rows x.1.2.2.2).2.length + 30 := by
  have h1 : ∀ l : List BlockHead, (copyRowList ℕ (ℕ × ℕ × ℕ)).plan.cost l =
      3 * (MachineKit.Control.rows l).2.length + 8 := copyRowList_cost _ _
  have h2 : ∀ l, natList.plan.cost l = 3 * l.length + 4 := fun _ => rfl
  have h3 : ∀ l : List CtxMember,
      (copyRowList ℕ (Ratio × Ratio × Ratio × Ratio)).plan.cost l =
      3 * (MachineKit.Control.rows l).2.length + 8 := copyRowList_cost _ _
  simp only [restCtxCopy, blockDataCopy, prodCopy_cost, scalarCopy_cost, h1, h2, h3]
  omega

theorem restCtxCopy_cost : ∃ C : ℕ, ∀ x : BlockData × ResWords,
    restCtxCopy.plan.cost x ≤ C * inputMetric x + C := by
  refine ⟨30, fun x => ?_⟩
  rw [restCtxCopy_cost_eq]
  have a1 : (MachineKit.Control.rows x.1.2.1).2.length ≤ inputMetric x :=
    (((rows_payload_le_metric x.1.2.1).trans (fst_le x.1.2)).trans (snd_le x.1)).trans (fst_le x)
  have a2 : x.1.2.2.1.length ≤ inputMetric x :=
    ((((len_le x.1.2.2.1).trans (fst_le x.1.2.2)).trans (snd_le x.1.2)).trans
      (snd_le x.1)).trans (fst_le x)
  have a3 : (MachineKit.Control.rows x.1.2.2.2).2.length ≤ inputMetric x :=
    ((((rows_payload_le_metric x.1.2.2.2).trans (snd_le x.1.2.2)).trans (snd_le x.1.2)).trans
      (snd_le x.1)).trans (fst_le x)
  omega

theorem restCtxCopy_growth_full {S : Type} [Formalgo.Code S ℕ] :
    Growth (fun x : FullCtx S => restCtxCopy.plan.cost (x.1.2, x.2)) := by
  refine ⟨30, 1, fun x => ?_⟩
  rw [restCtxCopy_cost_eq]
  have a1 : (MachineKit.Control.rows x.1.2.2.1).2.length ≤ inputMetric x :=
    ((((rows_payload_le_metric x.1.2.2.1).trans (fst_le x.1.2.2)).trans (snd_le x.1.2)).trans
      (snd_le x.1)).trans (fst_le x)
  have a2 : x.1.2.2.2.1.length ≤ inputMetric x :=
    (((((len_le x.1.2.2.2.1).trans (fst_le x.1.2.2.2)).trans (snd_le x.1.2.2)).trans
      (snd_le x.1.2)).trans (snd_le x.1)).trans (fst_le x)
  have a3 : (MachineKit.Control.rows x.1.2.2.2.2).2.length ≤ inputMetric x :=
    (((((rows_payload_le_metric x.1.2.2.2.2).trans (snd_le x.1.2.2.2)).trans
      (snd_le x.1.2.2)).trans (snd_le x.1.2)).trans (snd_le x.1)).trans (fst_le x)
  simp only [pow_one]
  omega

/-- Copy `FullCtx S = (S × BlockData) × ResWords` from a store copy `copyS`,
without requiring `Loader S` or `MetricBound S`. -/
noncomputable def copyFullCtx {S : Type} [MachineKit.Control.Layout S] [Formalgo.Code S ℕ]
    (copyS : VerifiedRegion (fun s : S => (s, s))) :
    VerifiedRegion (fun x : FullCtx S => (x, x)) :=
  let w0 : Wire (fun x : FullCtx S => (x.1.1, (x.1.2, x.2))) :=
    let w := Wire.id (FullCtx S)
    w.fst.fst.pair (w.fst.snd.pair w.snd)
  let w1 : Wire (fun y : (S × S) × (BlockData × ResWords) => (y.2, y.1)) :=
    let w := Wire.id ((S × S) × (BlockData × ResWords))
    w.snd.pair w.fst
  let w2 : Wire (fun y : ((BlockData × ResWords) × (BlockData × ResWords)) × (S × S) =>
      (((y.2.1, y.1.1.1), y.1.1.2), ((y.2.2, y.1.2.1), y.1.2.2))) :=
    let w := Wire.id (((BlockData × ResWords) × (BlockData × ResWords)) × (S × S))
    ((w.snd.fst.pair w.fst.fst.fst).pair w.fst.fst.snd).pair
      ((w.snd.snd.pair w.fst.snd.fst).pair w.fst.snd.snd)
  letI := copyS.growth
  letI : Growth (fun x : FullCtx S => copyS.plan.cost x.1.1) := by
    have h1 : Growth (fun y : Ctx S => copyS.plan.cost y.1) :=
      Growth.fst (B := BlockData) copyS.plan.cost
    exact Growth.fst (B := ResWords) (fun y : Ctx S => copyS.plan.cost y.1)
  letI : Growth (fun x : FullCtx S => restCtxCopy.plan.cost (x.1.2, x.2)) :=
    restCtxCopy_growth_full
  let c0 := wired w0 (by unfold w0; wire_nodup)
  letI : Growth (fun x : FullCtx S => 1 + copyS.plan.cost x.1.1) := Growth.add
  let c1 := seq c0 (copyS.first (BlockData × ResWords))
    (fun x => 1 + copyS.plan.cost x.1.1) (fun _ => le_rfl)
  letI : Growth (fun x : FullCtx S => 1 + copyS.plan.cost x.1.1 + 1) := Growth.add
  let c2 := seq c1 (wired w1 (by unfold w1; wire_nodup))
    (fun x => 1 + copyS.plan.cost x.1.1 + 1) (fun _ => le_rfl)
  letI : Growth (fun x : FullCtx S => 1 + copyS.plan.cost x.1.1 + 1 +
      restCtxCopy.plan.cost (x.1.2, x.2)) := Growth.add
  let c3 := seq c2 (restCtxCopy.first (S × S))
    (fun x => 1 + copyS.plan.cost x.1.1 + 1 + restCtxCopy.plan.cost (x.1.2, x.2)) (fun _ => le_rfl)
  letI : Growth (fun x : FullCtx S => 1 + copyS.plan.cost x.1.1 + 1 +
      restCtxCopy.plan.cost (x.1.2, x.2) + 1) := Growth.add
  (seq c3 (wired w2 (by unfold w2; wire_nodup))
    (fun x => 1 + copyS.plan.cost x.1.1 + 1 + restCtxCopy.plan.cost (x.1.2, x.2) + 1)
    (fun _ => le_rfl)).congr (fun _ => rfl)

theorem copyFullCtx_cost {S : Type} [MachineKit.Control.Layout S] [Formalgo.Code S ℕ]
    (copyS : VerifiedRegion (fun s : S => (s, s))) :
    ∃ A : ℕ, ∀ x : FullCtx S, (copyFullCtx copyS).plan.cost x ≤
      copyS.plan.cost x.1.1 + A * inputMetric (x.1.2, x.2) + A := by
  obtain ⟨C, hC⟩ := restCtxCopy_cost
  refine ⟨C + 3, fun x => ?_⟩
  have h1 : (copyFullCtx copyS).plan.cost x =
      1 + copyS.plan.cost x.1.1 + 1 + restCtxCopy.plan.cost (x.1.2, x.2) + 1 := rfl
  have h2 := hC (x.1.2, x.2)
  have h3 : C * inputMetric (x.1.2, x.2) ≤ (C + 3) * inputMetric (x.1.2, x.2) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Lift a `Ctx S` provider region to `FullCtx S`, preserving `ResWords` via routing. -/
noncomputable def liftProviderRegion {S : Type} [MachineKit.Control.Layout S] [Formalgo.Code S ℕ]
    [Loader (Ctx S)] [MachineKit.Control.Layout.MetricBound (Ctx S)]
    [Loader (FullCtx S)] [MachineKit.Control.Layout.MetricBound (FullCtx S)]
    (E : Evaluator S)
    (base : VerifiedRegion (fun y : Ctx S × TickWords.Selected => (y, provider E y))) :
    VerifiedRegion (fun y : FullCtx S × TickWords.Selected => (y, provider E (y.1.1, y.2))) :=
  let w1 : Wire (fun y : FullCtx S × TickWords.Selected => ((y.1.1, y.2), y.1.2)) :=
    let w := Wire.id (FullCtx S × TickWords.Selected)
    (w.fst.fst.pair w.snd).pair w.fst.snd
  let w2 : Wire (fun y : ((Ctx S × TickWords.Selected) × List Parts) × ResWords =>
      (((y.1.1.1, y.2), y.1.1.2), y.1.2)) :=
    let w := Wire.id (((Ctx S × TickWords.Selected) × List Parts) × ResWords)
    ((w.fst.fst.fst.pair w.snd).pair w.fst.fst.snd).pair w.fst.snd
  (((wired w1 (by unfold w1; wire_nodup)).thenDo
      (base.first ResWords)).thenDo
    (wired w2 (by unfold w2; wire_nodup))).congr (fun _ => rfl)

theorem liftProviderRegion_cost {S : Type} [MachineKit.Control.Layout S] [Formalgo.Code S ℕ]
    [Loader (Ctx S)] [MachineKit.Control.Layout.MetricBound (Ctx S)]
    [Loader (FullCtx S)] [MachineKit.Control.Layout.MetricBound (FullCtx S)]
    (E : Evaluator S)
    (base : VerifiedRegion (fun y : Ctx S × TickWords.Selected => (y, provider E y)))
    (y : FullCtx S × TickWords.Selected) :
    (liftProviderRegion E base).plan.cost y = base.plan.cost (y.1.1, y.2) + 2 := by
  change 1 + base.plan.cost (y.1.1, y.2) + 1 = _
  omega

end BlockFlow.Word.Setup.Lift
