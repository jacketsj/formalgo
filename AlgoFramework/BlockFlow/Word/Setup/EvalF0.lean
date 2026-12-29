import BlockFlow.Word.Setup.Lift
import BlockFlow.Word.Setup.Arith
import BlockFlow.Word.Setup.Blocks
import BlockFlow.Word.Eval
import BlockFlow.Word.BlockStep.Defs
import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.Precision

/-!
# Setup Stage C: computing `|F 0|` sampling words (`primal`) and `BlockHead`s

Given `(s : S, inp : Input)` where `S` is an opaque cost store (`[Layout S] [Code S ℕ]`,
no `[Loader S]` or `[Layout.MetricBound S]`):
1. Pure prep (`C1`): compute exact `⌊nG * |F 0|⌋₊` for flow/slack coordinates `0 .. 2m-1`,
   `maxLoad`, clipped power table `powTable Z` (`Z = max expCap (32*nG*maxLoad*τN*αD*hD + 1)`),
   and `ceilPowTable (J + 3)` for `grid (size + 2) B`.
2. Polymorphic loop (`C2`): iterate `B = 0 .. K-1` moving `s` unchanged (`E.keeps`), skipping
   empty blocks (`blockSize[B] = 0`) and calling `E.region` once per nonempty cost block,
   decoding returned `SignedWords` via `powTable`, lowering by `δ + 1/(16*nG)`, flooring on
   grid `nG`, storing into `primal[2m + j]` and accumulating `costBlockSum[B]`.
3. Pure finish (`C3`): build `blockHeads : List BlockHead` (length `2m + K`) using `ceilTab`
   and `Lift.liftRowsRegion`.
-/

set_option autoImplicit false

namespace BlockFlow.Word.Setup.EvalF0

open Engine Engine.Algorithm Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.FlagRetry.Glue
open Engine.RationalWords (decode)
open Formalgo Formalgo.Lib.IR MachineKit.Control MachineKit.Control.Layout
open BlockFlow.Applications.Circuit.Precision BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Applications.Circuit.Precision.Physical.Width
open BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open BlockFlow.Word.Eval BlockFlow.Word.BlockStep BlockFlow.Word.Exit.Pass
open BlockFlow.Word.Trial.ContextLoop
open BlockFlow.Word.Setup.Lift BlockFlow.Word.Setup.Arith BlockFlow.Word.Setup.Blocks

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

abbrev FineWords := (ℕ × ℕ × ℕ) × Ratio × ℕ

/-- Stage C pure input (everything except `s : S`). -/
abbrev Input :=
  StaticWords × PointWords × StageWords ×
  (ℕ × ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) × FineWords) ×
  (List ℕ × List ℕ × List ℕ × List ℕ)
-- (static, point, stage, (nG, gridBase, stepWords, fine), (groupSize, blockSize, blockEnds, blockLoads))

/-- Stage C output: `(s, (primal, blockHeads))`. -/
abbrev Output (S : Type) := S × (List ℕ × List BlockHead)

/-! ## Generic `CheckedProbe`s for polymorphic `D` (no `[Loader D]`) -/

def headPosProbe (D : Type) [Layout D] : CheckedProbe (fun x : ℕ × D => x.1 ≠ 0) where
  limit := 0
  code :=
    { stmt := .skip
      formed := trivial
      expr := .var 0
      factor := 1
      range := .stable
      sound := by
        intro W x st hr
        refine ⟨st, 1, x.1, ⟨by omega, ?_⟩, hr, ?_, Iff.rfl, le_rfl⟩
        · intro V t _ _ view _
          exact ⟨t, 1, .skip _, view, by omega, le_rfl⟩
        · have h0 : st.env 0 = x.1 := by
            have := hr.values 0 (by
              change 0 < (x.1 :: Layout.fields x.2).length
              simp)
            simpa [Layout.fields] using this
          have hlt : x.1 < W := hr.fits x.1 (by change x.1 ∈ x.1 :: Layout.fields x.2; simp)
          simp [evalExpr, h0, hlt] }

def headLtProbe (D : Type) [Layout D] : CheckedProbe (fun x : (ℕ × ℕ) × D => x.1.1 < x.1.2) where
  limit := 0
  code :=
    { stmt := .skip
      formed := trivial
      expr := .lt (.var 0) (.var 1)
      factor := 1
      range := .stable
      sound := by
        intro W x st hr
        have hlen : 1 < (Layout.fields x).length := by
          change 1 < (x.1.1 :: x.1.2 :: Layout.fields x.2).length
          simp
        have h0 : st.env 0 = x.1.1 := by
          have := hr.values 0 (by omega)
          simpa [Layout.fields] using this
        have h1 : st.env 1 = x.1.2 := by
          have := hr.values 1 hlen
          simpa [Layout.fields] using this
        have hlt0 : x.1.1 < W := hr.fits x.1.1 (by
          change x.1.1 ∈ x.1.1 :: x.1.2 :: Layout.fields x.2; simp)
        have hlt1 : x.1.2 < W := hr.fits x.1.2 (by
          change x.1.2 ∈ x.1.1 :: x.1.2 :: Layout.fields x.2; simp)
        have h1W : 1 < W := by have := hr.room; omega
        have hv : evalExpr W st.env (.lt (.var 0) (.var 1)) =
            some (if x.1.1 < x.1.2 then 1 else 0) := by
          simp [evalExpr, evalBinOp, h0, h1, hlt0, hlt1, h1W]
        refine ⟨st, 1, if x.1.1 < x.1.2 then 1 else 0, ⟨by omega, ?_⟩, hr, hv, ?_, le_rfl⟩
        · intro V t _ _ view _
          exact ⟨t, 1, .skip _, view, by omega, le_rfl⟩
        · by_cases h : x.1.1 < x.1.2 <;> simp [h] }

/-- Polynomial envelope `m + i + C * (m + 2) ^ d`. -/
def polyEnvelope (C d : ℕ) : Envelope where
  eval m i := m + i + C * (m + 2) ^ d
  mono hm hi := Nat.add_le_add (Nat.add_le_add hm hi)
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right hm 2) d))
  covers _ _ := by omega
  small hf hg := by
    letI := hf
    letI := hg
    exact Growth.add (f := fun x => _ + _) (g := fun x => C * (_ + 2) ^ d)

/-! ## Ceiling-power-of-2 table `ceilPowTable N` (`table[k] = 2 ^ Nat.clog 2 k`) -/

def ceilTabStep (N : ℕ) (st : List ℕ × ℕ) (k : ℕ) : List ℕ × ℕ :=
  let cur := if k ≤ st.2 then st.2 else min (2 * st.2) (2 * N + 2)
  (st.1.set k cur, cur)

def ceilPowTable (N : ℕ) : List ℕ :=
  let init := (List.range (N + 1)).map fun _ => (1 : ℕ)
  ((List.range (N + 1)).foldl (ceilTabStep N) (init, 1)).1

private theorem ceilTab_foldl (N k : ℕ) (hk : k ≤ N + 1) :
    let init := (List.range (N + 1)).map fun _ => (1 : ℕ)
    let st := (List.range k).foldl (ceilTabStep N) (init, 1)
    st.1.length = N + 1 ∧
    (k = 0 → st.2 = 1) ∧
    (0 < k → st.2 = 2 ^ Nat.clog 2 (k - 1)) ∧
    ∀ j < k, Coordinates.read st.1 j = 2 ^ Nat.clog 2 j := by
  induction k with
  | zero =>
    refine ⟨by simp, fun _ => rfl, fun h => absurd h (Nat.not_lt_zero _), fun j hj => by omega⟩
  | succ k ih =>
    have hk' : k < N + 1 := Nat.lt_of_succ_le hk
    obtain ⟨hl, h0, hpos, hread⟩ := ih hk'.le
    dsimp only
    rw [List.range_succ (n := k), List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (List.range k).foldl (ceilTabStep N) ((List.range (N + 1)).map fun _ => 1, 1)
    have hcur_eq : (if k ≤ st.2 then st.2 else min (2 * st.2) (2 * N + 2)) = 2 ^ Nat.clog 2 k := by
      cases k with
      | zero =>
        rw [h0 rfl]
        simp
      | succ k' =>
        have hprev : st.2 = 2 ^ Nat.clog 2 k' := hpos (Nat.succ_pos _)
        rw [hprev]
        have hle_k' : k' ≤ 2 ^ Nat.clog 2 k' := Nat.le_pow_clog (by decide) k'
        by_cases hle : k' + 1 ≤ 2 ^ Nat.clog 2 k'
        · rw [if_pos hle]
          have hclog : Nat.clog 2 (k' + 1) = Nat.clog 2 k' := by
            apply le_antisymm
            · exact Nat.clog_le_iff_le_pow (by decide) |>.mpr hle
            · exact Nat.clog_mono_right 2 (Nat.le_succ k')
          rw [hclog]
        · rw [if_neg hle]
          have heq : k' = 2 ^ Nat.clog 2 k' := by omega
          have hclog : Nat.clog 2 (k' + 1) = Nat.clog 2 k' + 1 := by
            apply le_antisymm
            · rw [Nat.clog_le_iff_le_pow (by decide), pow_succ, Nat.mul_comm]
              have h1 : 1 ≤ 2 ^ Nat.clog 2 k' := Nat.one_le_two_pow
              omega
            · by_contra hlt
              have hle' : Nat.clog 2 (k' + 1) ≤ Nat.clog 2 k' := by omega
              have := (Nat.clog_le_iff_le_pow (by decide)).mp hle'
              omega
          have hcap : 2 * 2 ^ Nat.clog 2 k' ≤ 2 * N + 2 := by omega
          rw [Nat.min_eq_left hcap, hclog, pow_succ, Nat.mul_comm]
    unfold ceilTabStep
    dsimp only
    rw [hcur_eq]
    refine ⟨by simp [hl], fun h => by omega, fun _ => by simp, ?_⟩
    intro j hj
    by_cases hjk : j = k
    · subst hjk
      have hlt : j < st.1.length := hl.symm ▸ hk'
      rw [Coordinates.read, List.getElem?_set_self hlt, Option.getD_some]
    · have hne : k ≠ j := Ne.symm hjk
      rw [Coordinates.read, List.getElem?_set_ne hne]
      exact hread j (by omega)

theorem ceilPowTable_spec (N k : ℕ) (hk : k ≤ N) :
    Coordinates.read (ceilPowTable N) k = 2 ^ Nat.clog 2 k :=
  (ceilTab_foldl N (N + 1) le_rfl).2.2.2 k (by omega)

theorem ceilPowTable_length (N : ℕ) : (ceilPowTable N).length = N + 1 :=
  (ceilTab_foldl N (N + 1) le_rfl).1

def ceilInitWork (N : ℕ) : ℕ := 3 * (N + 1) + 4
instance : Growth ceilInitWork := by unfold ceilInitWork; infer_instance

noncomputable def ceilInitRegion :
    VerifiedRegion (fun N : ℕ => (N, (List.range (N + 1)).map fun _ => (1 : ℕ))) :=
  verified_bounded(Algorithm.fillRows (fun N : ℕ => N + 1) (fun _ _ => (1 : ℕ)),
    ceilInitWork, fill_cost (fun N : ℕ => N + 1) (fun _ _ => (1 : ℕ)))

def ceilFoldWork (x : ℕ × (List ℕ × ℕ)) : ℕ := 4 * (x.1 + 1) + 3
instance : Growth ceilFoldWork := by unfold ceilFoldWork; infer_instance

noncomputable def ceilFoldRegion :
    VerifiedRegion (fun x : ℕ × (List ℕ × ℕ) =>
      (x.1, (List.range (x.1 + 1)).foldl (ceilTabStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun N : ℕ => N + 1) ceilTabStep,
    ceilFoldWork, foldPlan_cost (fun N : ℕ => N + 1) ceilTabStep)

noncomputable def ceilPowTableRegion :
    VerifiedRegion (fun N : ℕ => (N, ceilPowTable N)) :=
  let s1 := ceilInitRegion.thenDo (verified_action(fun y : ℕ × List ℕ => (y.1, (y.2, (1 : ℕ)))))
  let s2 := s1.thenDo ceilFoldRegion
  (s2.thenDo (verified_action(fun y : ℕ × (List ℕ × ℕ) => (y.1, y.2.1)))).congr (fun _ => rfl)

theorem ceilPowTableRegion_cost (N : ℕ) :
    ceilPowTableRegion.plan.cost N ≤ 7 * N + 16 := by
  change (3 * (N + 1) + 4) + 1 + (4 * (N + 1) + 3) + 1 ≤ _
  omega

/-! ## Stage C1: exact flow/slack `|F 0|` words, `maxLoad`, `ptab`, `ceilTab` -/

/-- Narrow tuple of exactly the fields read when initializing flow/slack `|F 0|` words. -/
abbrev PrimalInitIn :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) ×
  List (ℕ × ℕ × ℕ) × List Parts × (List ℕ × List ℕ) ×
  (List Parts × List Parts × List Parts) × List (ℕ × ℕ)
-- ((m, J, D, S, nG), ((hN, hD), (αN, αD)), edges, coeff, (flows, slacks), (yBal, yCap, yLoad), lin)

def toPrimalInitIn (inp : Input) : PrimalInitIn :=
  ((inp.1.1.2.1, inp.1.1.2.2.1, inp.1.2.2.2.2.1, inp.2.1.1, inp.2.2.2.1.1),
   inp.2.2.2.1.2.2.1,
   inp.1.2.1, inp.1.2.2.2.2.2.1,
   (inp.2.1.2.1.1, inp.2.1.2.1.2.1),
   inp.2.1.2.2, inp.2.2.1.2)

def flowF0Word (x : PrimalInitIn) (e : ℕ) : ℕ :=
  let D := x.1.2.2.1
  let S := x.1.2.2.2.1
  let nG := x.1.2.2.2.2
  let hN := x.2.1.1.1
  let hD := x.2.1.1.2
  let αN := x.2.1.2.1
  let αD := x.2.1.2.2
  let ed := Coordinates.read x.2.2.1 e
  let cf := Coordinates.read x.2.2.2.1 e
  let fl := Coordinates.read x.2.2.2.2.1.1 e
  let ybH := Coordinates.read x.2.2.2.2.2.1.1 ed.2.1
  let ybT := Coordinates.read x.2.2.2.2.2.1.1 ed.1
  let yc := Coordinates.read x.2.2.2.2.2.1.2.1 e
  let yl := Coordinates.read x.2.2.2.2.2.1.2.2 ed.2.2
  let lc := Coordinates.read x.2.2.2.2.2.2 e
  let p1 := D * (ybH.1 + ybT.2 + yc.1) + (cf.1 * yl.2 + cf.2 * yl.1)
  let p2 := D * (ybH.2 + ybT.1 + yc.2) + (cf.1 * yl.1 + cf.2 * yl.2)
  let numPos := fl * lc.1 * S * D + fl * lc.2 * p2
  let numNeg := S * S * D * lc.2 + fl * lc.2 * p1
  let mag := max numPos numNeg - min numPos numNeg
  (nG * mag * αD * hD) / (S * S * D * lc.2 * αN * hN)

def slackF0Word (x : PrimalInitIn) (e : ℕ) : ℕ :=
  let m := x.1.1
  let S := x.1.2.2.2.1
  let nG := x.1.2.2.2.2
  let hN := x.2.1.1.1
  let hD := x.2.1.1.2
  let αN := x.2.1.2.1
  let αD := x.2.1.2.2
  let sl := Coordinates.read x.2.2.2.2.1.2 e
  let yc := Coordinates.read x.2.2.2.2.2.1.2.1 e
  let lc := Coordinates.read x.2.2.2.2.2.2 (m + e)
  let numPos := sl * lc.1 * S + sl * lc.2 * yc.2
  let numNeg := S * S * lc.2 + sl * lc.2 * yc.1
  let mag := max numPos numNeg - min numPos numNeg
  (nG * mag * αD * hD) / (S * S * lc.2 * αN * hN)

def primalInitEntry (x : PrimalInitIn) (i : ℕ) : ℕ :=
  let m := x.1.1
  if i < m then flowF0Word x i
  else if i < m + m then slackF0Word x (i - m)
  else 0

def primalInitLen (x : PrimalInitIn) : ℕ :=
  x.1.1 + x.1.1 + x.1.2.1

def primalInit (x : PrimalInitIn) : List ℕ :=
  (List.range (primalInitLen x)).map (primalInitEntry x)

def primalInitWork (x : PrimalInitIn) : ℕ := 3 * primalInitLen x + 4
instance : Growth primalInitWork := by unfold primalInitWork primalInitLen; infer_instance

set_option maxHeartbeats 800000 in
noncomputable def primalInitRegion :
    VerifiedRegion (fun x : PrimalInitIn => (x, primalInit x)) :=
  verified_bounded(Algorithm.fillRows primalInitLen primalInitEntry,
    primalInitWork, fill_cost primalInitLen primalInitEntry)

def maxListStep (l : List ℕ) (acc : ℕ) (i : ℕ) : ℕ := max acc (Coordinates.read l i)

def maxLoadOf (l : List ℕ) : ℕ := (List.range l.length).foldl (maxListStep l) 1

def maxListWork (x : List ℕ × ℕ) : ℕ := 4 * x.1.length + 3
instance : Growth maxListWork := by unfold maxListWork; infer_instance

noncomputable def maxListFoldRegion :
    VerifiedRegion (fun x : List ℕ × ℕ => (x.1, (List.range x.1.length).foldl (maxListStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun l : List ℕ => l.length) maxListStep,
    maxListWork, foldPlan_cost (fun l : List ℕ => l.length) maxListStep)

noncomputable def maxLoadRegion : VerifiedRegion (fun l : List ℕ => (l, maxLoadOf l)) :=
  ((verified_action(fun l : List ℕ => (l, (1 : ℕ)))).thenDo maxListFoldRegion).congr (fun _ => rfl)

theorem maxLoadOf_ge (l : List ℕ) :
    1 ≤ maxLoadOf l ∧ ∀ j < l.length, Coordinates.read l j ≤ maxLoadOf l := by
  have aux : ∀ k ≤ l.length,
      let acc := (List.range k).foldl (maxListStep l) 1
      1 ≤ acc ∧ ∀ j < k, Coordinates.read l j ≤ acc := by
    intro k hk
    induction k with
    | zero => exact ⟨le_rfl, fun _ hj => by omega⟩
    | succ k ih =>
      have hk' : k < l.length := Nat.lt_of_succ_le hk
      obtain ⟨h1, hall⟩ := ih hk'.le
      dsimp only
      rw [List.range_succ (n := k), List.foldl_append, List.foldl_cons, List.foldl_nil]
      unfold maxListStep
      refine ⟨h1.trans (le_max_left _ _), fun j hj => ?_⟩
      by_cases hjk : j = k
      · subst hjk; exact le_max_right _ _
      · exact (hall j (by omega)).trans (le_max_left _ _)
  exact aux l.length le_rfl

theorem maxLoadOf_le (l : List ℕ) (B : ℕ) (h1 : 1 ≤ B) (hB : ∀ a ∈ l, a ≤ B) :
    maxLoadOf l ≤ B := by
  have aux : ∀ k ≤ l.length, (List.range k).foldl (maxListStep l) 1 ≤ B := by
    intro k hk
    induction k with
    | zero => exact h1
    | succ k ih =>
      have hk' : k < l.length := Nat.lt_of_succ_le hk
      rw [List.range_succ (n := k), List.foldl_append, List.foldl_cons, List.foldl_nil]
      unfold maxListStep
      refine max_le (ih hk'.le) ?_
      rw [Coordinates.read, List.getElem?_eq_getElem hk', Option.getD_some]
      exact hB _ (List.getElem_mem hk')
  exact aux l.length le_rfl

/-! ## Stage C2: polymorphic evaluator loop over `B = 0 .. K-1` -/

abbrev ScalarsC2 :=
  (ℕ × ℕ × ℕ) × (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ × ℕ) × (ℕ × ℕ) × ℕ)
-- ((m, S_pt, nG), (tauN, tauD), ((hN, hD), (αN, αD)), ((b, S_fine, W_fine), (δ_mag, δ_den), Z))

abbrev ArraysC2 :=
  (List ℕ × List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ) × (List Parts × List (ℕ × ℕ))
-- ((loads, groupSize, ptab), (blockSize, blockEnds, blockLoads), (yLoad, lin))

abbrev StaticC2 := ScalarsC2 × ArraysC2

abbrev LoopRest := List ℕ × List ℕ × StaticC2
-- (primal, costBlockSum, stat)

abbrev LoopState (S : Type) := (ℕ × ℕ) × S × LoopRest
-- ((B, K), s, (primal, costBlockSum, stat))

def decodeFloatMag (S_fine Z : ℕ) (ptab : List ℕ) (fw : SignedWords) : ℕ :=
  let mant := min fw.2.2 (2 * S_fine)
  let epos := fw.2.1.1
  let eneg := fw.2.1.2
  let cap2 := 2 * Z + 2
  if mant = 0 then 0
  else if eneg ≤ epos then
    let sh := epos - eneg
    if sh < ptab.length then mant * min (Coordinates.read ptab sh) cap2 else 0
  else
    let sh := eneg - epos
    if sh < ptab.length then mant else 0

def decodeFloatDen (S_fine Z : ℕ) (ptab : List ℕ) (fw : SignedWords) : ℕ :=
  let mant := min fw.2.2 (2 * S_fine)
  let epos := fw.2.1.1
  let eneg := fw.2.1.2
  let cap2 := 2 * Z + 2
  if mant = 0 then 1
  else if eneg ≤ epos then
    let sh := epos - eneg
    if sh < ptab.length then S_fine else 1
  else
    let sh := eneg - epos
    if sh < ptab.length then S_fine * min (Coordinates.read ptab sh) cap2 else 1

private theorem decodeFloatMag_le (S_fine Z K : ℕ) (hSf : S_fine ≤ K) (hZ : Z + 1 ≤ K)
    (h1K : 1 ≤ K) (ptab : List ℕ) (fw : SignedWords) :
    decodeFloatMag S_fine Z ptab fw ≤ 4 * K ^ 2 := by
  unfold decodeFloatMag
  dsimp only
  have hmant : min fw.2.2 (2 * S_fine) ≤ 2 * K := by omega
  have hcap : 2 * Z + 2 ≤ 2 * K := by omega
  split_ifs
  · exact Nat.zero_le _
  · calc min fw.2.2 (2 * S_fine) * min (Coordinates.read ptab (fw.2.1.1 - fw.2.1.2)) (2 * Z + 2)
      _ ≤ (2 * K) * (2 * K) := Nat.mul_le_mul hmant ((Nat.min_le_right _ _).trans hcap)
      _ = 4 * K ^ 2 := by ring
  · exact Nat.zero_le _
  · nlinarith
  · exact Nat.zero_le _

private theorem decodeFloatDen_le (S_fine Z K : ℕ) (hSf : S_fine ≤ K) (hZ : Z + 1 ≤ K)
    (h1K : 1 ≤ K) (ptab : List ℕ) (fw : SignedWords) :
    decodeFloatDen S_fine Z ptab fw ≤ 2 * K ^ 2 := by
  unfold decodeFloatDen
  dsimp only
  have hcap : 2 * Z + 2 ≤ 2 * K := by omega
  split_ifs
  · nlinarith
  · nlinarith
  · nlinarith
  · calc S_fine * min (Coordinates.read ptab (fw.2.1.2 - fw.2.1.1)) (2 * Z + 2)
      _ ≤ K * (2 * K) := Nat.mul_le_mul hSf ((Nat.min_le_right _ _).trans hcap)
      _ = 2 * K ^ 2 := by ring
  · nlinarith

/-- Decode one returned `SignedWords` entry using `ptab`, clamping `mant` to `2 * S_fine`
and `p2` to `2 * Z + 2` (both inactive on valid replies), and compute the lowered grid floor
for load `j`. -/
def decodeAndFloor (stat : StaticC2) (j : ℕ) (fw : SignedWords) : ℕ :=
  let sc := stat.1
  let ar := stat.2
  let m := sc.1.1
  let S_pt := sc.1.2.1
  let nG := sc.1.2.2
  let tauN := sc.2.1.1
  let tauD := sc.2.1.2
  let hN := sc.2.2.1.1.1
  let hD := sc.2.2.1.1.2
  let αN := sc.2.2.1.2.1
  let αD := sc.2.2.1.2.2
  let S_fine := sc.2.2.2.1.2.1
  let δ_mag := sc.2.2.2.2.1.1
  let δ_den := sc.2.2.2.2.1.2
  let Z := sc.2.2.2.2.2
  let ld := Coordinates.read ar.1.1 j
  let gs := Coordinates.read ar.1.2.1 j
  let ptab := ar.1.2.2
  let yl := Coordinates.read ar.2.2.1 j
  let lc := Coordinates.read ar.2.2.2 (m + m + j)
  let ncPos := (ld * lc.1 * S_pt + ld * lc.2 * yl.2) * αD * hD
  let ncNeg := (gs * S_pt * S_pt * lc.2 + ld * lc.2 * yl.1) * αD * hD
  let ncDen := S_pt * S_pt * lc.2 * αN * hN
  let gMag := decodeFloatMag S_fine Z ptab fw
  let gDen := decodeFloatDen S_fine Z ptab fw
  let ctMag := gMag * ld * tauN * αD * hD
  let ctPos := if fw.1 = 0 then ctMag else 0
  let ctNeg := if fw.1 = 0 then 0 else ctMag
  let ctDen := gDen * S_pt * tauD * αN * hN
  let aPos := ncPos * ctDen + ctPos * ncDen
  let aNeg := ncNeg * ctDen + ctNeg * ncDen
  let aDen := ncDen * ctDen
  let aMag := max aPos aNeg - min aPos aNeg
  (16 * nG * aMag * δ_den - (16 * nG * aDen * δ_mag + aDen * δ_den)) / (16 * aDen * δ_den)

/-- Bound on `decodeAndFloor` for ANY `stat` with `SizeOK M stat`, independent of `fw`! -/
theorem decodeAndFloor_le (M : ℕ) (hM : 1 ≤ M) (stat : StaticC2) (hstat : SizeOK M stat)
    (j : ℕ) (fw : SignedWords) :
    decodeAndFloor stat j fw ≤ 8 * (M + 2) ^ 13 := by
  have hsc := (SizeOK.pair_iff.mp hstat).1
  have har := (SizeOK.pair_iff.mp hstat).2
  have h1 := (SizeOK.pair_iff.mp hsc).1
  have h2 := (SizeOK.pair_iff.mp hsc).2
  have hSpt : stat.1.1.2.1 ≤ M := (SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp h1).2).1).le
  have hnG : stat.1.1.2.2 ≤ M := (SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp h1).2).2).le
  have htauN : stat.1.2.1.1 ≤ M := (SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp h2).1).1).le
  have htauD : stat.1.2.1.2 ≤ M := (SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp h2).1).2).le
  have h22 := (SizeOK.pair_iff.mp h2).2
  have hstep := (SizeOK.pair_iff.mp h22).1
  have hhN : stat.1.2.2.1.1.1 ≤ M := (SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hstep).1).1).le
  have hhD : stat.1.2.2.1.1.2 ≤ M := (SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hstep).1).2).le
  have hαN : stat.1.2.2.1.2.1 ≤ M := (SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hstep).2).1).le
  have hαD : stat.1.2.2.1.2.2 ≤ M := (SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hstep).2).2).le
  have hfine := (SizeOK.pair_iff.mp h22).2
  have hSf : stat.1.2.2.2.1.2.1 ≤ M :=
    (SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hfine).1).2).1).le
  have hZ : stat.1.2.2.2.2.2 ≤ M :=
    (SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hfine).2).2).le
  have hreadNat : ∀ (l : List ℕ), SizeOK M l → ∀ k, Coordinates.read l k ≤ M := by
    intro l hl k
    unfold Coordinates.read
    cases h : l[k]? with
    | none => exact Nat.zero_le M
    | some v =>
      have hv : v < M := (SizeOK.list_iff.mp hl).2 v (List.mem_of_getElem? h)
      simpa using hv.le
  have hreadPair : ∀ (l : List (ℕ × ℕ)), SizeOK M l → ∀ k,
      (Coordinates.read l k).1 ≤ M ∧ (Coordinates.read l k).2 ≤ M := by
    intro l hl k
    have hl' : SizeOK M (MachineKit.Control.rows l) := ⟨hl.fits, hl.bounded⟩
    have hraw := (SizeOK.pair_iff.mp hl').2
    have hmem : ∀ a ∈ (MachineKit.Control.rows l).2, a < M := (SizeOK.list_iff.mp hraw).2
    unfold Coordinates.read
    cases h : l[k]? with
    | none => exact ⟨Nat.zero_le M, Nat.zero_le M⟩
    | some v =>
      have hvin : v ∈ l := List.mem_of_getElem? h
      have h1in : v.1 ∈ (MachineKit.Control.rows l).2 := by
        unfold MachineKit.Control.rows
        refine List.mem_flatMap.mpr ⟨v, hvin, ?_⟩
        change v.1 ∈ [v.1, v.2]; simp
      have h2in : v.2 ∈ (MachineKit.Control.rows l).2 := by
        unfold MachineKit.Control.rows
        refine List.mem_flatMap.mpr ⟨v, hvin, ?_⟩
        change v.2 ∈ [v.1, v.2]; simp
      simpa using ⟨(hmem _ h1in).le, (hmem _ h2in).le⟩
  have hld : Coordinates.read stat.2.1.1 j ≤ M :=
    hreadNat _ (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp har).1).1 j
  have hgs : Coordinates.read stat.2.1.2.1 j ≤ M :=
    hreadNat _ (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp har).1).2).1 j
  have hyl := hreadPair _ (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp har).2).2).1 j
  have hlc := hreadPair _ (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp har).2).2).2
    (stat.1.1.1 + stat.1.1.1 + j)
  unfold decodeAndFloor
  dsimp only
  set nG := stat.1.1.2.2
  set S_pt := stat.1.1.2.1
  set tauN := stat.1.2.1.1
  set tauD := stat.1.2.1.2
  set hN := stat.1.2.2.1.1.1
  set hD := stat.1.2.2.1.1.2
  set αN := stat.1.2.2.1.2.1
  set αD := stat.1.2.2.1.2.2
  set S_fine := stat.1.2.2.2.1.2.1
  set δ_mag := stat.1.2.2.2.2.1.1
  set δ_den := stat.1.2.2.2.2.1.2
  set Z := stat.1.2.2.2.2.2
  set ld := Coordinates.read stat.2.1.1 j
  set gs := Coordinates.read stat.2.1.2.1 j
  set yl := Coordinates.read stat.2.2.2.1 j
  set lc := Coordinates.read stat.2.2.2.2 (stat.1.1.1 + stat.1.1.1 + j)
  set K := M + 2
  have hMK : M ≤ K := by omega
  have h1K : 1 ≤ K := by omega
  set gMag := decodeFloatMag S_fine Z stat.2.1.2.2 fw
  set gDen := decodeFloatDen S_fine Z stat.2.1.2.2 fw
  have hgMag : gMag ≤ 4 * K ^ 2 :=
    decodeFloatMag_le S_fine Z K (hSf.trans hMK) (by omega) h1K stat.2.1.2.2 fw
  have hgDen : gDen ≤ 2 * K ^ 2 :=
    decodeFloatDen_le S_fine Z K (hSf.trans hMK) (by omega) h1K stat.2.1.2.2 fw
  have hncPos : (ld * lc.1 * S_pt + ld * lc.2 * yl.2) * αD * hD ≤ 2 * K ^ 5 := by
    have h1' : ld * lc.1 * S_pt ≤ K ^ 3 := by
      calc ld * lc.1 * S_pt ≤ K * K * K :=
            Nat.mul_le_mul (Nat.mul_le_mul (hld.trans hMK) (hlc.1.trans hMK)) (hSpt.trans hMK)
        _ = K ^ 3 := by ring
    have h2' : ld * lc.2 * yl.2 ≤ K ^ 3 := by
      calc ld * lc.2 * yl.2 ≤ K * K * K :=
            Nat.mul_le_mul (Nat.mul_le_mul (hld.trans hMK) (hlc.2.trans hMK)) (hyl.2.trans hMK)
        _ = K ^ 3 := by ring
    calc (ld * lc.1 * S_pt + ld * lc.2 * yl.2) * αD * hD
      _ ≤ (2 * K ^ 3) * K * K :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (hαD.trans hMK)) (hhD.trans hMK)
      _ = 2 * K ^ 5 := by ring
  have hncNeg : (gs * S_pt * S_pt * lc.2 + ld * lc.2 * yl.1) * αD * hD ≤ 2 * K ^ 6 := by
    have h1' : gs * S_pt * S_pt * lc.2 ≤ K ^ 4 := by
      calc gs * S_pt * S_pt * lc.2 ≤ K * K * K * K :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hgs.trans hMK) (hSpt.trans hMK))
              (hSpt.trans hMK)) (hlc.2.trans hMK)
        _ = K ^ 4 := by ring
    have h2' : ld * lc.2 * yl.1 ≤ K ^ 4 := by
      have h34 : K ^ 3 ≤ K ^ 4 := Nat.pow_le_pow_right h1K (by decide)
      calc ld * lc.2 * yl.1 ≤ K * K * K :=
            Nat.mul_le_mul (Nat.mul_le_mul (hld.trans hMK) (hlc.2.trans hMK)) (hyl.1.trans hMK)
        _ = K ^ 3 := by ring
        _ ≤ K ^ 4 := h34
    calc (gs * S_pt * S_pt * lc.2 + ld * lc.2 * yl.1) * αD * hD
      _ ≤ (2 * K ^ 4) * K * K :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (hαD.trans hMK)) (hhD.trans hMK)
      _ = 2 * K ^ 6 := by ring
  have hncDen : S_pt * S_pt * lc.2 * αN * hN ≤ K ^ 5 := by
    calc S_pt * S_pt * lc.2 * αN * hN ≤ K * K * K * K * K :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hSpt.trans hMK)
            (hSpt.trans hMK)) (hlc.2.trans hMK)) (hαN.trans hMK)) (hhN.trans hMK)
      _ = K ^ 5 := by ring
  have hctMag : gMag * ld * tauN * αD * hD ≤ 4 * K ^ 6 := by
    calc gMag * ld * tauN * αD * hD ≤ (4 * K ^ 2) * K * K * K * K :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hgMag (hld.trans hMK))
            (htauN.trans hMK)) (hαD.trans hMK)) (hhD.trans hMK)
      _ = 4 * K ^ 6 := by ring
  have hctDen : gDen * S_pt * tauD * αN * hN ≤ 2 * K ^ 6 := by
    calc gDen * S_pt * tauD * αN * hN ≤ (2 * K ^ 2) * K * K * K * K :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hgDen (hSpt.trans hMK))
            (htauD.trans hMK)) (hαN.trans hMK)) (hhN.trans hMK)
      _ = 2 * K ^ 6 := by ring
  set ncPos := (ld * lc.1 * S_pt + ld * lc.2 * yl.2) * αD * hD
  set ncNeg := (gs * S_pt * S_pt * lc.2 + ld * lc.2 * yl.1) * αD * hD
  set ncDen := S_pt * S_pt * lc.2 * αN * hN
  set ctMag := gMag * ld * tauN * αD * hD
  set ctPos := if fw.1 = 0 then ctMag else 0
  set ctNeg := if fw.1 = 0 then 0 else ctMag
  set ctDen := gDen * S_pt * tauD * αN * hN
  have hctPos : ctPos ≤ 4 * K ^ 6 := by unfold ctPos; split_ifs <;> omega
  have hctNeg : ctNeg ≤ 4 * K ^ 6 := by unfold ctNeg; split_ifs <;> omega
  have haPos : ncPos * ctDen + ctPos * ncDen ≤ 8 * K ^ 11 := by
    have h1' : ncPos * ctDen ≤ (2 * K ^ 5) * (2 * K ^ 6) := Nat.mul_le_mul hncPos hctDen
    have h2' : ctPos * ncDen ≤ (4 * K ^ 6) * K ^ 5 := Nat.mul_le_mul hctPos hncDen
    have : (2 * K ^ 5) * (2 * K ^ 6) + (4 * K ^ 6) * K ^ 5 = 8 * K ^ 11 := by ring
    omega
  have haNeg : ncNeg * ctDen + ctNeg * ncDen ≤ 8 * K ^ 12 := by
    have h1' : ncNeg * ctDen ≤ (2 * K ^ 6) * (2 * K ^ 6) := Nat.mul_le_mul hncNeg hctDen
    have h2' : ctNeg * ncDen ≤ (4 * K ^ 6) * K ^ 5 := Nat.mul_le_mul hctNeg hncDen
    have h3' : K ^ 5 ≤ K ^ 6 := Nat.pow_le_pow_right h1K (by decide)
    have h4' : (4 * K ^ 6) * K ^ 5 ≤ (4 * K ^ 6) * K ^ 6 := Nat.mul_le_mul_left _ h3'
    have : (2 * K ^ 6) * (2 * K ^ 6) + (4 * K ^ 6) * K ^ 6 = 8 * K ^ 12 := by ring
    omega
  set aDen := ncDen * ctDen
  set aMag := max (ncPos * ctDen + ctPos * ncDen) (ncNeg * ctDen + ctNeg * ncDen) -
    min (ncPos * ctDen + ctPos * ncDen) (ncNeg * ctDen + ctNeg * ncDen)
  have haMag : aMag ≤ 8 * K ^ 12 := by
    have h11 : 8 * K ^ 11 ≤ 8 * K ^ 12 :=
      Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right h1K (by decide))
    have : max (ncPos * ctDen + ctPos * ncDen) (ncNeg * ctDen + ctNeg * ncDen) ≤ 8 * K ^ 12 :=
      max_le (haPos.trans h11) haNeg
    omega
  rcases Nat.eq_zero_or_pos (16 * aDen * δ_den) with h0 | hpos
  · rw [h0, Nat.div_zero]; exact Nat.zero_le _
  · have hden1 : 1 ≤ aDen := by
      by_contra h; push Not at h; interval_cases aDen; simp at hpos
    have hsub : 16 * nG * aMag * δ_den - (16 * nG * aDen * δ_mag + aDen * δ_den) ≤
        16 * nG * aMag * δ_den := Nat.sub_le _ _
    have hdiv : (16 * nG * aMag * δ_den - (16 * nG * aDen * δ_mag + aDen * δ_den)) /
        (16 * aDen * δ_den) ≤ (16 * nG * aMag * δ_den) / (16 * aDen * δ_den) :=
      Nat.div_le_div_right hsub
    have hsimp : (16 * nG * aMag * δ_den) / (16 * aDen * δ_den) ≤ nG * aMag := by
      have hδ : 0 < δ_den := by
        by_contra h; push Not at h; interval_cases δ_den; simp at hpos
      have h16 : 0 < 16 * δ_den := by omega
      have hrew1 : 16 * nG * aMag * δ_den = (nG * aMag) * (16 * δ_den) := by ring
      have hrew2 : 16 * aDen * δ_den = aDen * (16 * δ_den) := by ring
      rw [hrew1, hrew2, Nat.mul_div_mul_right _ _ h16]
      exact Nat.div_le_self _ _
    have hmul : nG * aMag ≤ K * (8 * K ^ 12) := Nat.mul_le_mul (hnG.trans hMK) haMag
    have hpow : K * (8 * K ^ 12) = 8 * K ^ 13 := by ring
    exact hdiv.trans (hsimp.trans (hmul.trans hpow.le))

/-! ## Pure sub-steps of the loop body: `buildReq` and `updateBlock` -/

abbrev ReqIn := (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (List ℕ × List ℕ)
-- ((B, b, S_fine, W_fine), (start, sz, S_pt), (loads, blockLoads))

def loadRatioList (start sz S_pt : ℕ) (loads blockLoads : List ℕ) : List Ratio :=
  (List.range sz).map fun r =>
    (((Coordinates.read loads (Coordinates.read blockLoads (start + r)), 0), S_pt) : Ratio)

def buildReq (r : ReqIn) : Eval.Request :=
  (r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2,
    loadRatioList r.2.1.1 r.2.1.2.1 r.2.1.2.2 r.2.2.1 r.2.2.2)

def ratioFlatWord (r : ReqIn) (k : ℕ) : ℕ :=
  let idx := k / 3
  let s := k % 3
  if s = 0 then Coordinates.read r.2.2.1 (Coordinates.read r.2.2.2 (r.2.1.1 + idx))
  else if s = 1 then 0
  else r.2.1.2.2

private theorem ratioFlatWord_eq_rows (r : ReqIn) :
    (r.2.1.2.1, (List.range (3 * r.2.1.2.1)).map (ratioFlatWord r)) =
      MachineKit.Control.rows (loadRatioList r.2.1.1 r.2.1.2.1 r.2.1.2.2 r.2.2.1 r.2.2.2) := by
  unfold MachineKit.Control.rows loadRatioList
  simp only [List.length_map, List.length_range]
  congr 1
  refine flatMap_words_eq_range 3 r.2.1.2.1 (by decide)
    (fun idx => (((Coordinates.read r.2.2.1 (Coordinates.read r.2.2.2 (r.2.1.1 + idx)), 0),
      r.2.1.2.2) : Ratio))
    (ratioFlatWord r) (fun _ _ => rfl) (fun i _ s hs => ?_)
  unfold ratioFlatWord
  have hdiv : (3 * i + s) / 3 = i := by omega
  have hmod : (3 * i + s) % 3 = s := by omega
  rw [hdiv, hmod]
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> rfl

def ratioRawWork (r : ReqIn) : ℕ := 3 * (3 * r.2.1.2.1) + 4
instance : Growth ratioRawWork := by unfold ratioRawWork; infer_instance

noncomputable def ratioRawFillRegion :
    VerifiedRegion (fun r : ReqIn => (r, (List.range (3 * r.2.1.2.1)).map (ratioFlatWord r))) :=
  verified_bounded(Algorithm.fillRows (fun r : ReqIn => 3 * r.2.1.2.1) ratioFlatWord,
    ratioRawWork, fill_cost (fun r : ReqIn => 3 * r.2.1.2.1) ratioFlatWord)

noncomputable def loadRatioListRegion :
    VerifiedRegion (fun r : ReqIn =>
      (r, loadRatioList r.2.1.1 r.2.1.2.1 r.2.1.2.2 r.2.2.1 r.2.2.2)) :=
  liftRowsRegion (fun r : ReqIn => loadRatioList r.2.1.1 r.2.1.2.1 r.2.1.2.2 r.2.2.1 r.2.2.2)
    ((ratioRawFillRegion.thenDo (verified_action(fun y : ReqIn × List ℕ =>
      (y.1, (y.1.2.1.2.1, y.2))))).congr (fun r => by
        dsimp only
        rw [ratioFlatWord_eq_rows]))

theorem loadRatioListRegion_cost (r : ReqIn) :
    loadRatioListRegion.plan.cost r = 9 * r.2.1.2.1 + 6 := by
  change (3 * (3 * r.2.1.2.1) + 4) + 1 + 1 = _
  omega

/-- Pure step 3a: from `(B, rest)` produce `(req, rest)`. -/
def blockStart (blockEnds : List ℕ) (B : ℕ) : ℕ :=
  if B = 0 then 0 else Coordinates.read blockEnds (B - 1)

def reqOfBlock (B : ℕ) (stat : StaticC2) : Eval.Request :=
  let sc := stat.1
  let ar := stat.2
  let start := blockStart ar.2.1.2.1 B
  let sz := Coordinates.read ar.2.1.1 B
  (B, sc.2.2.2.1.1, sc.2.2.2.1.2.1, sc.2.2.2.1.2.2,
    loadRatioList start sz sc.1.2.1 ar.1.1 ar.2.1.2.2)

private abbrev ReqRest :=
  List ℕ × List ℕ × ScalarsC2 × (List ℕ × List ℕ) × (List ℕ × List ℕ) ×
  (List Parts × List (ℕ × ℕ))

noncomputable def buildReqFromRestRegion :
    VerifiedRegion (fun y : ℕ × LoopRest => (reqOfBlock y.1 y.2.2.2, y.2)) :=
  let s1 := verified_action(fun y : ℕ × LoopRest =>
    let B := y.1
    let primal := y.2.1
    let bsum := y.2.2.1
    let sc := y.2.2.2.1
    let ar := y.2.2.2.2
    let start := blockStart ar.2.1.2.1 B
    let sz := Coordinates.read ar.2.1.1 B
    ((((B, sc.2.2.2.1.1, sc.2.2.2.1.2.1, sc.2.2.2.1.2.2), (start, sz, sc.1.2.1),
       (ar.1.1, ar.2.1.2.2)) : ReqIn),
     ((primal, bsum, sc, (ar.1.2.1, ar.1.2.2), (ar.2.1.1, ar.2.1.2.1), ar.2.2) : ReqRest)))
  let s2 := s1.thenDo (loadRatioListRegion.first ReqRest)
  (s2.thenDo (verified_action(fun z : (ReqIn × List Ratio) × ReqRest =>
    let r := z.1.1
    let u := z.2
    let ar : ArraysC2 := ((r.2.2.1, u.2.2.2.1.1, u.2.2.2.1.2),
      (u.2.2.2.2.1.1, u.2.2.2.2.1.2, r.2.2.2), u.2.2.2.2.2)
    ((r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2, z.1.2), (u.1, u.2.1, (u.2.2.1, ar)))))).congr
      (fun _ => rfl)

theorem buildReqFromRestRegion_cost (B : ℕ) (rest : LoopRest) :
    buildReqFromRestRegion.plan.cost (B, rest) =
      9 * Coordinates.read rest.2.2.2.2.1.1 B + 8 := by
  change 1 + loadRatioListRegion.plan.cost _ + 1 = _
  rw [loadRatioListRegion_cost]
  dsimp only
  omega

/-- Pure step 3c: fold over `r = 0 .. sz - 1`, writing `primal[2m + j]` and summing into
`costBlockSum[B]`. -/
abbrev UpdCtx := (ℕ × ℕ) × List SignedWords × StaticC2
-- ((start, sz), grads, stat)

def updateBlockStep (ctx : UpdCtx) (st : List ℕ × ℕ) (r : ℕ) : List ℕ × ℕ :=
  let start := ctx.1.1
  let grads := ctx.2.1
  let stat := ctx.2.2
  let m := stat.1.1.1
  let j := Coordinates.read stat.2.2.1.2.2 (start + r)
  let fw := Coordinates.read grads r
  let pval := decodeAndFloor stat j fw
  (st.1.set (m + m + j) pval, st.2 + pval)

def updateBlock (B : ℕ) (ans : Eval.Answer) (rest : LoopRest) : LoopRest :=
  let primal := rest.1
  let bsum := rest.2.1
  let stat := rest.2.2
  let start := blockStart stat.2.2.1.2.1 B
  let sz := Coordinates.read stat.2.2.1.1 B
  let out := (List.range sz).foldl (updateBlockStep ((start, sz), ans.2, stat)) (primal, 0)
  (out.1, bsum.set B out.2, stat)

def updateBlockWork (x : UpdCtx × (List ℕ × ℕ)) : ℕ := 4 * x.1.1.2 + 3
instance : Growth updateBlockWork := by unfold updateBlockWork; infer_instance

set_option maxHeartbeats 1200000 in
noncomputable def updateBlockFoldRegion :
    VerifiedRegion (fun x : UpdCtx × (List ℕ × ℕ) =>
      (x.1, (List.range x.1.1.2).foldl (updateBlockStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun ctx : UpdCtx => ctx.1.2) updateBlockStep,
    updateBlockWork, foldPlan_cost (fun ctx : UpdCtx => ctx.1.2) updateBlockStep)

noncomputable def updateBlockRegion :
    VerifiedRegion (fun z : Eval.Answer × (ℕ × ℕ) × LoopRest =>
      ((z.2.1.1 + 1, z.2.1.2), updateBlock z.2.1.1 z.1 z.2.2)) :=
  let s1 := verified_action(fun z : Eval.Answer × (ℕ × ℕ) × LoopRest =>
    let B := z.2.1.1
    let K := z.2.1.2
    let primal := z.2.2.1
    let bsum := z.2.2.2.1
    let stat := z.2.2.2.2
    let start := blockStart stat.2.2.1.2.1 B
    let sz := Coordinates.read stat.2.2.1.1 B
    ((((start, sz), z.1.2, stat), (primal, (0 : ℕ))), ((B, K), bsum)))
  let s2 := s1.thenDo (updateBlockFoldRegion.first ((ℕ × ℕ) × List ℕ))
  (s2.thenDo (verified_action(fun y : (UpdCtx × (List ℕ × ℕ)) × ((ℕ × ℕ) × List ℕ) =>
    let B := y.2.1.1
    let K := y.2.1.2
    ((B + 1, K), (y.1.2.1, y.2.2.set B y.1.2.2, y.1.1.2.2))))).congr (fun _ => rfl)

theorem updateBlockRegion_cost (ans : Eval.Answer) (B K : ℕ) (rest : LoopRest) :
    updateBlockRegion.plan.cost (ans, (B, K), rest) =
      4 * Coordinates.read rest.2.2.2.2.1.1 B + 5 := by
  change 1 + (4 * Coordinates.read rest.2.2.2.2.1.1 B + 3) + 1 = _
  omega

/-- Pure flag computation: `(B, rest) → (flag, (B, rest))` where `flag = if 0 < blockSize[B] then 1 else 0`. -/
def blockNonemptyFlag (y : ℕ × LoopRest) : ℕ :=
  if 0 < Coordinates.read y.2.2.2.2.2.1.1 y.1 then 1 else 0

noncomputable def blockFlagRegion :
    VerifiedRegion (fun y : ℕ × LoopRest => (blockNonemptyFlag y, y)) :=
  verified_action(fun y : ℕ × LoopRest => (blockNonemptyFlag y, y))

noncomputable def incBRegion : VerifiedRegion (fun p : ℕ × ℕ => (p.1 + 1, p.2)) :=
  verified_action(fun p : ℕ × ℕ => (p.1 + 1, p.2))

/-! ## Polymorphic loop over `B = 0 .. K-1` (no `[Loader S]` / `[MetricBound S]`) -/

section EvalLoop

variable {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S)

def stepBlock (x : LoopState S) : LoopState S :=
  let B := x.1.1
  let K := x.1.2
  let s := x.2.1
  let rest := x.2.2
  if 0 < Coordinates.read rest.2.2.2.2.1.1 B then
    let res := E.run (s, reqOfBlock B rest.2.2)
    ((B + 1, K), res.1, updateBlock B res.2 rest)
  else
    ((B + 1, K), s, rest)

def loopMore (x : LoopState S) : Prop := x.1.1 < x.1.2
instance (x : LoopState S) : Decidable (loopMore x) := by unfold loopMore; infer_instance

set_option maxHeartbeats 800000 in
/-- Nonempty branch of the loop body: build request, call `E.region`, update block. -/
noncomputable def nonemptyBranchRegion :
    VerifiedRegion (fun x : LoopState S =>
      let res := E.run (x.2.1, reqOfBlock x.1.1 x.2.2.2.2)
      ((x.1.1 + 1, x.1.2), res.1, updateBlock x.1.1 res.2 x.2.2)) :=
  let w0 : Wire (fun x : LoopState S => ((x.1.1, x.2.2), (x.1, x.2.1))) :=
    let w := Wire.id (LoopState S)
    (w.fst.fst.pair w.snd.snd).pair (w.fst.pair w.snd.fst)
  let w1 : Wire (fun y : (Eval.Request × LoopRest) × ((ℕ × ℕ) × S) =>
      ((y.2.2, y.1.1), (y.2.1, y.1.2))) :=
    let w := Wire.id ((Eval.Request × LoopRest) × ((ℕ × ℕ) × S))
    (w.snd.snd.pair w.fst.fst).pair (w.snd.fst.pair w.fst.snd)
  let w2 : Wire (fun y : (S × Eval.Answer) × ((ℕ × ℕ) × LoopRest) =>
      ((y.1.2, y.2), y.1.1)) :=
    let w := Wire.id ((S × Eval.Answer) × ((ℕ × ℕ) × LoopRest))
    (w.fst.snd.pair w.snd).pair w.fst.fst
  let w3 : Wire (fun y : ((ℕ × ℕ) × LoopRest) × S =>
      ((y.1.1, y.2, y.1.2) : LoopState S)) :=
    let w := Wire.id (((ℕ × ℕ) × LoopRest) × S)
    w.fst.fst.pair (w.snd.pair w.fst.snd)
  -- Growth bounds for `seq` without `[Loader S]`
  letI : Growth (fun x : LoopState S => Coordinates.read x.2.2.2.2.2.2.1.1 x.1.1) := by
    refine ⟨1, 1, fun x => ?_⟩
    have hread : Coordinates.read x.2.2.2.2.2.2.1.1 x.1.1 ≤ inputMetric x.2.2.2.2.2.2.1.1 := by
      unfold Coordinates.read
      cases h : x.2.2.2.2.2.2.1.1[x.1.1]? with
      | none => exact Nat.zero_le _
      | some v =>
        refine le_inputMetric x.2.2.2.2.2.2.1.1 ?_
        change v ∈ x.2.2.2.2.2.2.1.1.length :: x.2.2.2.2.2.2.1.1.flatMap (fun n => [n])
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v, List.mem_of_getElem? h, by simp⟩)
    have hsub : inputMetric x.2.2.2.2.2.2.1.1 ≤ inputMetric x := by
      have hm : Growth.MetricPath (fun x : LoopState S => x.2.2.2.2.2.2.1.1) := inferInstance
      exact hm.le x
    simp only [one_mul, pow_one]
    omega
  letI : Growth (fun x : LoopState S => E.region.plan.cost (x.2.1, reqOfBlock x.1.1 x.2.2.2.2)) := by
    obtain ⟨C, d, hE⟩ := E.region.growth.bound
    refine ⟨C * 6 ^ d, d, fun x => ?_⟩
    have hmet : inputMetric (x.2.1, reqOfBlock x.1.1 x.2.2.2.2) + 2 ≤ 6 * (inputMetric x + 2) := by
      set req := reqOfBlock x.1.1 x.2.2.2.2
      set sc := x.2.2.2.2.1
      set ar := x.2.2.2.2.2
      set sz := Coordinates.read ar.2.1.1 x.1.1
      have hmS : inputMetric x.2.1 ≤ inputMetric x :=
        (inferInstance : Growth.MetricPath (fun x : LoopState S => x.2.1)).le x
      have hmB : x.1.1 ≤ inputMetric x := by
        have h1 : x.1.1 ≤ inputMetric x.1.1 := le_inputMetric x.1.1 (by change x.1.1 ∈ [x.1.1]; simp)
        exact h1.trans ((inferInstance : Growth.MetricPath (fun x : LoopState S => x.1.1)).le x)
      have hmSc : inputMetric sc ≤ inputMetric x :=
        (inferInstance : Growth.MetricPath (fun x : LoopState S => x.2.2.2.2.1)).le x
      have hmAr : inputMetric ar ≤ inputMetric x :=
        (inferInstance : Growth.MetricPath (fun x : LoopState S => x.2.2.2.2.2)).le x
      have hsz : sz ≤ inputMetric x := by
        have h1 : sz ≤ inputMetric ar.2.1.1 := by
          unfold sz Coordinates.read
          cases h : ar.2.1.1[x.1.1]? with
          | none => exact Nat.zero_le _
          | some v =>
            refine le_inputMetric ar.2.1.1 ?_
            change v ∈ ar.2.1.1.length :: ar.2.1.1.flatMap (fun n => [n])
            exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v, List.mem_of_getElem? h, by simp⟩)
        exact h1.trans ((inferInstance : Growth.MetricPath (fun x : LoopState S => x.2.2.2.2.2.2.1.1)).le x)
      have hlen_s : (Code.encode (Value := ℕ) x.2.1).length ≤ inputMetric x :=
        (length_le_inputMetric x.2.1).trans hmS
      have hlen_req : (Code.encode (Value := ℕ) req).length = 5 + 3 * sz := by
        change ([x.1.1, sc.2.2.2.1.1, sc.2.2.2.1.2.1, sc.2.2.2.1.2.2] ++
          (loadRatioList (blockStart ar.2.1.2.1 x.1.1) sz sc.1.2.1 ar.1.1 ar.2.1.2.2).length ::
          (loadRatioList (blockStart ar.2.1.2.1 x.1.1) sz sc.1.2.1 ar.1.1 ar.2.1.2.2).flatMap
            (Code.encode (Value := ℕ))).length = 5 + 3 * sz
        rw [List.length_append, List.length_cons]
        have hl : (loadRatioList (blockStart ar.2.1.2.1 x.1.1) sz sc.1.2.1 ar.1.1 ar.2.1.2.2).length = sz := by
          simp [loadRatioList]
        have hf : ((loadRatioList (blockStart ar.2.1.2.1 x.1.1) sz sc.1.2.1 ar.1.1 ar.2.1.2.2).flatMap
            (Code.encode (Value := ℕ))).length = 3 * sz := by
          unfold loadRatioList
          rw [List.length_flatMap]
          have h3 : ∀ r : Ratio, (Code.encode (Value := ℕ) r).length = 3 := fun _ => rfl
          simp [List.map_map, Function.comp_def, h3, Nat.mul_comm]
        simp [hf]
        omega
      have hmem_req : ∀ n ∈ Code.encode (Value := ℕ) req, n ≤ inputMetric x := by
        intro n hn
        change n ∈ [x.1.1, sc.2.2.2.1.1, sc.2.2.2.1.2.1, sc.2.2.2.1.2.2] ++
          (loadRatioList (blockStart ar.2.1.2.1 x.1.1) sz sc.1.2.1 ar.1.1 ar.2.1.2.2).length ::
          (loadRatioList (blockStart ar.2.1.2.1 x.1.1) sz sc.1.2.1 ar.1.1 ar.2.1.2.2).flatMap
            (Code.encode (Value := ℕ)) at hn
        rcases List.mem_append.mp hn with h1 | h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl | rfl | rfl
          · exact hmB
          · exact (le_inputMetric sc (by
              change sc.2.2.2.1.1 ∈ Code.encode (Value := ℕ) sc
              simp [Code.encode])).trans hmSc
          · exact (le_inputMetric sc (by
              change sc.2.2.2.1.2.1 ∈ Code.encode (Value := ℕ) sc
              simp [Code.encode])).trans hmSc
          · exact (le_inputMetric sc (by
              change sc.2.2.2.1.2.2 ∈ Code.encode (Value := ℕ) sc
              simp [Code.encode])).trans hmSc
        · rcases List.mem_cons.mp h2 with rfl | h3
          · simpa [loadRatioList] using hsz
          · obtain ⟨rat, hrat, hnin⟩ := List.mem_flatMap.mp h3
            obtain ⟨idx, -, rfl⟩ := List.mem_map.mp hrat
            change n ∈ [Coordinates.read ar.1.1 (Coordinates.read ar.2.1.2.2 (blockStart ar.2.1.2.1 x.1.1 + idx)),
              0, sc.1.2.1] at hnin
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hnin
            rcases hnin with rfl | rfl | rfl
            · have hld : Coordinates.read ar.1.1
                  (Coordinates.read ar.2.1.2.2 (blockStart ar.2.1.2.1 x.1.1 + idx)) ≤
                  inputMetric ar.1.1 := by
                set idx0 := Coordinates.read ar.2.1.2.2 (blockStart ar.2.1.2.1 x.1.1 + idx)
                unfold Coordinates.read
                cases hg : ar.1.1[idx0]? with
                | none => exact Nat.zero_le _
                | some v =>
                  refine le_inputMetric ar.1.1 ?_
                  change v ∈ ar.1.1.length :: ar.1.1.flatMap (fun n => [n])
                  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v, List.mem_of_getElem? hg, by simp⟩)
              exact hld.trans ((inferInstance : Growth.MetricPath (fun x : LoopState S => x.2.2.2.2.2.1.1)).le x)
            · exact Nat.zero_le _
            · exact (le_inputMetric sc (by
                change sc.1.2.1 ∈ Code.encode (Value := ℕ) sc
                simp [Code.encode])).trans hmSc
      have hfold : ∀ (l : List ℕ) (init b : ℕ), init ≤ b → (∀ n ∈ l, n ≤ b) → l.foldr max init ≤ b := by
        intro l
        induction l with
        | nil => intro init b hi _; exact hi
        | cons a l ih =>
          intro init b hi hm
          exact max_le (hm a (by simp)) (ih init b hi (fun n hn => hm n (by simp [hn])))
      have hmet_le : inputMetric (x.2.1, req) ≤ 4 * inputMetric x + 5 := by
        change (Code.encode (Value := ℕ) (x.2.1, req)).foldr max
          (Code.encode (Value := ℕ) (x.2.1, req)).length ≤ 4 * inputMetric x + 5
        apply hfold
        · change (Code.encode (Value := ℕ) x.2.1 ++ Code.encode (Value := ℕ) req).length ≤ _
          rw [List.length_append, hlen_req]
          omega
        · intro n hn
          change n ∈ Code.encode (Value := ℕ) x.2.1 ++ Code.encode (Value := ℕ) req at hn
          rcases List.mem_append.mp hn with h1 | h2
          · exact ((le_inputMetric x.2.1 h1).trans hmS).trans (by omega)
          · exact (hmem_req n h2).trans (by omega)
      omega
    calc E.region.plan.cost (x.2.1, reqOfBlock x.1.1 x.2.2.2.2)
      _ ≤ C * (inputMetric (x.2.1, reqOfBlock x.1.1 x.2.2.2.2) + 2) ^ d := hE _
      _ ≤ C * (6 * (inputMetric x + 2)) ^ d :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left hmet d)
      _ = C * 6 ^ d * (inputMetric x + 2) ^ d := by rw [Nat.mul_pow]; ring
  let r0 := wired w0 (by unfold w0; wire_nodup)
  let c1 (x : LoopState S) := 1 + (9 * Coordinates.read x.2.2.2.2.2.2.1.1 x.1.1 + 8)
  letI : Growth c1 := by unfold c1; infer_instance
  let r1 := seq r0 (buildReqFromRestRegion.first ((ℕ × ℕ) × S)) c1
    (fun x => by
      change 1 + buildReqFromRestRegion.plan.cost (x.1.1, x.2.2) ≤ c1 x
      rw [buildReqFromRestRegion_cost])
  let c2 (x : LoopState S) := c1 x + 1
  letI : Growth c2 := by unfold c2; infer_instance
  let r2 := seq r1 (wired w1 (by unfold w1; wire_nodup)) c2
    (fun x => by
      change 1 + buildReqFromRestRegion.plan.cost (x.1.1, x.2.2) + 1 ≤ c2 x
      rw [buildReqFromRestRegion_cost])
  let c3 (x : LoopState S) := c2 x + E.region.plan.cost (x.2.1, reqOfBlock x.1.1 x.2.2.2.2)
  letI : Growth c3 := by unfold c3; infer_instance
  let r3 := seq r2 (E.region.first ((ℕ × ℕ) × LoopRest)) c3
    (fun x => by
      change 1 + buildReqFromRestRegion.plan.cost (x.1.1, x.2.2) + 1 +
        E.region.plan.cost (x.2.1, reqOfBlock x.1.1 x.2.2.2.2) ≤ c3 x
      rw [buildReqFromRestRegion_cost])
  let c4 (x : LoopState S) := c3 x + 1
  letI : Growth c4 := by unfold c4; infer_instance
  let r4 := seq r3 (wired w2 (by unfold w2; wire_nodup)) c4
    (fun x => by
      change 1 + buildReqFromRestRegion.plan.cost (x.1.1, x.2.2) + 1 +
        E.region.plan.cost (x.2.1, reqOfBlock x.1.1 x.2.2.2.2) + 1 ≤ c4 x
      rw [buildReqFromRestRegion_cost])
  let c5 (x : LoopState S) := c4 x + (4 * Coordinates.read x.2.2.2.2.2.2.1.1 x.1.1 + 5)
  letI : Growth c5 := by unfold c5; infer_instance
  let r5 := seq r4 (updateBlockRegion.first S) c5
    (fun x => by
      change 1 + buildReqFromRestRegion.plan.cost (x.1.1, x.2.2) + 1 +
        E.region.plan.cost (x.2.1, reqOfBlock x.1.1 x.2.2.2.2) + 1 +
        updateBlockRegion.plan.cost _ ≤ c5 x
      rw [buildReqFromRestRegion_cost, updateBlockRegion_cost])
  let c6 (x : LoopState S) := c5 x + 1
  letI : Growth c6 := by unfold c6; infer_instance
  (seq r5 (wired w3 (by unfold w3; wire_nodup)) c6
    (fun x => by
      change 1 + buildReqFromRestRegion.plan.cost (x.1.1, x.2.2) + 1 +
        E.region.plan.cost (x.2.1, reqOfBlock x.1.1 x.2.2.2.2) + 1 +
        updateBlockRegion.plan.cost _ + 1 ≤ c6 x
      rw [buildReqFromRestRegion_cost, updateBlockRegion_cost])).congr (fun _ => rfl)

theorem nonemptyBranchRegion_cost (x : LoopState S) :
    (nonemptyBranchRegion E).plan.cost x =
      13 * Coordinates.read x.2.2.2.2.2.2.1.1 x.1.1 +
        E.region.plan.cost (x.2.1, reqOfBlock x.1.1 x.2.2.2.2) + 17 := by
  change 1 + buildReqFromRestRegion.plan.cost (x.1.1, x.2.2) + 1 +
    E.region.plan.cost (x.2.1, reqOfBlock x.1.1 x.2.2.2.2) + 1 +
    updateBlockRegion.plan.cost _ + 1 = _
  rw [buildReqFromRestRegion_cost, updateBlockRegion_cost]
  change 1 + (9 * Coordinates.read x.2.2.2.2.2.2.1.1 x.1.1 + 8) + 1 +
    E.region.plan.cost (x.2.1, reqOfBlock x.1.1 x.2.2.2.2) + 1 +
    (4 * Coordinates.read x.2.2.2.2.2.2.1.1 x.1.1 + 5) + 1 = _
  omega

/-- Empty branch of the loop body: just increment `B`. -/
noncomputable def emptyBranchRegion :
    VerifiedRegion (fun x : LoopState S => (((x.1.1 + 1, x.1.2), x.2.1, x.2.2) : LoopState S)) :=
  (incBRegion.first (S × LoopRest)).congr (fun _ => rfl)

/-- Full single-iteration body `stepBlock E`. -/
noncomputable def stepBlockRegion : VerifiedRegion (stepBlock E) :=
  let w0 : Wire (fun x : LoopState S => ((x.1.1, x.2.2), (x.1, x.2.1))) :=
    let w := Wire.id (LoopState S)
    (w.fst.fst.pair w.snd.snd).pair (w.fst.pair w.snd.fst)
  let w1 : Wire (fun y : (ℕ × (ℕ × LoopRest)) × ((ℕ × ℕ) × S) =>
      (y.1.1, ((y.2.1, y.2.2, y.1.2.2) : LoopState S))) :=
    let w := Wire.id ((ℕ × (ℕ × LoopRest)) × ((ℕ × ℕ) × S))
    w.fst.fst.pair (w.snd.fst.pair (w.snd.snd.pair w.fst.snd.snd))
  let wDrop : Wire (fun y : ℕ × LoopState S => y.2) := (Wire.id (ℕ × LoopState S)).snd
  let dropR : VerifiedRegion (fun y : ℕ × LoopState S => y.2) :=
    wired wDrop (by unfold wDrop; wire_nodup)
  let brPos : VerifiedRegion (fun y : ℕ × LoopState S =>
      let res := E.run (y.2.2.1, reqOfBlock y.2.1.1 y.2.2.2.2.2)
      ((y.2.1.1 + 1, y.2.1.2), res.1, updateBlock y.2.1.1 res.2 y.2.2.2)) :=
    letI := (nonemptyBranchRegion E).growth
    letI : Growth (fun y : ℕ × LoopState S => (nonemptyBranchRegion E).plan.cost y.2) :=
      Growth.snd (A := ℕ) (nonemptyBranchRegion E).plan.cost
    letI : Growth (fun y : ℕ × LoopState S => 1 + (nonemptyBranchRegion E).plan.cost y.2) :=
      Growth.add
    seq dropR (nonemptyBranchRegion E)
      (fun y => 1 + (nonemptyBranchRegion E).plan.cost y.2) (fun _ => le_rfl)
  let brZero : VerifiedRegion (fun y : ℕ × LoopState S =>
      (((y.2.1.1 + 1, y.2.1.2), y.2.2.1, y.2.2.2) : LoopState S)) :=
    seq dropR emptyBranchRegion (fun _ => 2) (fun _ => le_rfl)
  let kr := KernelRegion.branch (headPosProbe (LoopState S))
    (KernelRegion.ofMobile brPos.code) (KernelRegion.ofMobile brZero.code)
  let branchFee (y : ℕ × LoopState S) : ℕ :=
    if y.1 ≠ 0 then 1 + (nonemptyBranchRegion E).plan.cost y.2 + 1 else 3
  letI := (nonemptyBranchRegion E).growth
  letI : Growth (fun y : ℕ × LoopState S => (nonemptyBranchRegion E).plan.cost y.2) :=
    Growth.snd (A := ℕ) (nonemptyBranchRegion E).plan.cost
  letI : Growth (fun y : ℕ × LoopState S => 1 + (nonemptyBranchRegion E).plan.cost y.2 + 1 + 3) :=
    Growth.add
  letI : Growth branchFee :=
    Growth.of_le (g := fun y => 1 + (nonemptyBranchRegion E).plan.cost y.2 + 1 + 3) (fun y => by
      unfold branchFee; split_ifs <;> omega)
  let brR : VerifiedRegion (fun y : ℕ × LoopState S =>
      if y.1 ≠ 0 then
        let res := E.run (y.2.2.1, reqOfBlock y.2.1.1 y.2.2.2.2.2)
        ((y.2.1.1 + 1, y.2.1.2), res.1, updateBlock y.2.1.1 res.2 y.2.2.2)
      else ((y.2.1.1 + 1, y.2.1.2), y.2.2.1, y.2.2.2)) :=
    kr.verified branchFee inferInstance (by
      intro y
      by_cases h : y.1 ≠ 0
      · obtain ⟨out, j, hr, ho, hj⟩ := brPos.plan.correct y
        refine ⟨out, 1 + j, Or.inl ⟨h, j, hr, rfl⟩, by simp [h, ho], ?_⟩
        simp only [branchFee, if_pos h]
        have : j ≤ 1 + (nonemptyBranchRegion E).plan.cost y.2 := hj
        omega
      · obtain ⟨out, j, hr, ho, hj⟩ := brZero.plan.correct y
        refine ⟨out, 1 + j, Or.inr ⟨h, j, hr, rfl⟩, by simp [h, ho], ?_⟩
        simp only [branchFee, if_neg h]
        have : j ≤ 2 := hj
        omega)
  let r0 := wired w0 (by unfold w0; wire_nodup)
  let r1 := seq r0 (blockFlagRegion.first ((ℕ × ℕ) × S)) (fun _ => 2) (fun _ => le_rfl)
  let r2 := seq r1 (wired w1 (by unfold w1; wire_nodup)) (fun _ => 3) (fun _ => le_rfl)
  let totalFee (x : LoopState S) : ℕ :=
    3 + if 0 < Coordinates.read x.2.2.2.2.2.2.1.1 x.1.1 then
      1 + (nonemptyBranchRegion E).plan.cost x + 1
    else 3
  letI : Growth (fun x : LoopState S => 3 + (1 + (nonemptyBranchRegion E).plan.cost x + 1 + 3)) :=
    Growth.add
  letI : Growth totalFee :=
    Growth.of_le (g := fun x => 3 + (1 + (nonemptyBranchRegion E).plan.cost x + 1 + 3)) (fun x => by
      unfold totalFee; split_ifs <;> omega)
  (seq r2 brR totalFee (fun x => by
    change 3 + branchFee (blockNonemptyFlag (x.1.1, x.2.2), x) ≤ totalFee x
    unfold branchFee totalFee blockNonemptyFlag
    by_cases h : 0 < Coordinates.read x.2.2.2.2.2.2.1.1 x.1.1 <;> simp [h])).congr (fun x => by
      unfold stepBlock blockNonemptyFlag
      by_cases h : 0 < Coordinates.read x.2.2.2.2.2.2.1.1 x.1.1 <;> simp [h])

theorem stepBlockRegion_cost (x : LoopState S) :
    (stepBlockRegion E).plan.cost x =
      if 0 < Coordinates.read x.2.2.2.2.2.2.1.1 x.1.1 then
        13 * Coordinates.read x.2.2.2.2.2.2.1.1 x.1.1 +
          E.region.plan.cost (x.2.1, reqOfBlock x.1.1 x.2.2.2.2) + 22
      else 6 := by
  change (1 + 1 + 1 + if blockNonemptyFlag (x.1.1, x.2.2) ≠ 0 then
    1 + (nonemptyBranchRegion E).plan.cost x + 1 else 3) = _
  rw [nonemptyBranchRegion_cost]
  unfold blockNonemptyFlag
  by_cases h : 0 < Coordinates.read x.2.2.2.2.2.2.1.1 x.1.1 <;> simp [h] <;> omega

/-- Loop body kernel `during loopMore (call (stepBlock E) fee)`. -/
def loopBody (fee : LoopState S → ℕ) : Kernel (LoopState S) (LoopState S) :=
  Kernel.during loopMore (Kernel.call (stepBlock E) fee)

private theorem mem_set_or {A : Type} (l : List A) (i : ℕ) (v a : A) (h : a ∈ l.set i v) :
    a ∈ l ∨ a = v := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h
  have hkl : k < l.length := by simpa using hk
  by_cases hik : i = k
  · right; subst hik; simp [List.getElem_set_self hk]
  · left; rw [List.getElem_set_ne hik]; exact List.getElem_mem hkl

/-- Exact `SizeOK` invariant for the block loop, using `decodeAndFloor_le` and `E.keeps`! -/
noncomputable def loopBound (fee : LoopState S → ℕ) : IterationBound (loopBody E fee) where
  cap := polyEnvelope 8 14
  inv M i x :=
    SizeOK (M + i) x.1.1 ∧ SizeOK M x.1.2 ∧
    SizeOK M x.2.1 ∧ SizeOK M x.2.2.2.2 ∧
    x.2.2.1.length < M ∧
    (∀ a ∈ x.2.2.1, a < M + 8 * (M + 2) ^ 14) ∧
    x.2.2.2.1.length < M ∧
    (∀ a ∈ x.2.2.2.1, a < M + 8 * (M + 2) ^ 14)
  start := by
    intro M x hx
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hx
    obtain ⟨hB, hK⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨hs, hrest⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨hp, h22⟩ := SizeOK.pair_iff.mp hrest
    obtain ⟨hb, hst⟩ := SizeOK.pair_iff.mp h22
    have hpl := SizeOK.list_iff.mp hp
    have hbl := SizeOK.list_iff.mp hb
    refine ⟨by simpa using hB, hK, hs, hst,
      hpl.1, fun a ha => by have := hpl.2 a ha; omega,
      hbl.1, fun a ha => by have := hbl.2 a ha; omega⟩
  step := by
    intro M i x y j hx hr
    obtain ⟨hmore, rfl, -⟩ := hr
    obtain ⟨hB, hK, hs, hst, hpl, hpm, hbl, hbm⟩ := hx
    have hBn := SizeOK.nat_iff.mp hB
    have hKn := SizeOK.nat_iff.mp hK
    have hM1 : 1 ≤ M := by omega
    have hB' : SizeOK (M + (i + 1)) (x.1.1 + 1) := SizeOK.nat_iff.mpr (by omega)
    unfold stepBlock
    dsimp only
    split_ifs with hpos
    · have hkeeps : (E.run (x.2.1, reqOfBlock x.1.1 x.2.2.2.2)).1 = x.2.1 := E.keeps _
      rw [hkeeps]
      set ans := (E.run (x.2.1, reqOfBlock x.1.1 x.2.2.2.2)).2
      set stat := x.2.2.2.2
      set start := blockStart stat.2.2.1.2.1 x.1.1
      set sz := Coordinates.read stat.2.2.1.1 x.1.1
      have hsz_lt : sz < M := by
        have har := (SizeOK.pair_iff.mp hst).2
        have hbs := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp har).2).1).1
        unfold sz Coordinates.read
        cases h : stat.2.2.1.1[x.1.1]? with
        | none => simp; omega
        | some v =>
          have hv : v < M := (SizeOK.list_iff.mp hbs).2 v (List.mem_of_getElem? h)
          simpa using hv
      have hfold : ∀ k ≤ sz,
          let out := (List.range k).foldl (updateBlockStep ((start, sz), ans.2, stat)) (x.2.2.1, 0)
          out.1.length = x.2.2.1.length ∧
          (∀ a ∈ out.1, a < M + 8 * (M + 2) ^ 14) ∧
          out.2 ≤ k * (8 * (M + 2) ^ 13) := by
        intro k hk
        induction k with
        | zero => exact ⟨rfl, hpm, Nat.zero_le _⟩
        | succ k ih =>
          obtain ⟨hl', hm', hs'⟩ := ih (Nat.le_of_succ_le hk)
          dsimp only
          rw [List.range_succ (n := k), List.foldl_append, List.foldl_cons, List.foldl_nil]
          set st := (List.range k).foldl (updateBlockStep ((start, sz), ans.2, stat)) (x.2.2.1, 0)
          unfold updateBlockStep
          dsimp only
          have hpv : decodeAndFloor stat (Coordinates.read stat.2.2.1.2.2 (start + k))
              (Coordinates.read ans.2 k) ≤ 8 * (M + 2) ^ 13 :=
            decodeAndFloor_le M hM1 stat hst _ _
          have h13 : 8 * (M + 2) ^ 13 ≤ 8 * (M + 2) ^ 14 :=
            Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by omega) (by decide))
          refine ⟨by simp [hl'], ?_, ?_⟩
          · intro a ha
            rcases mem_set_or _ _ _ _ ha with hmem | rfl
            · exact hm' a hmem
            · omega
          · rw [Nat.succ_mul]
            omega
      obtain ⟨hl', hm', hsum'⟩ := hfold sz le_rfl
      have hsum_lt : ((List.range sz).foldl (updateBlockStep ((start, sz), ans.2, stat))
          (x.2.2.1, 0)).2 < M + 8 * (M + 2) ^ 14 := by
        have h1 : sz * (8 * (M + 2) ^ 13) ≤ (M + 2) * (8 * (M + 2) ^ 13) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (M + 2) * (8 * (M + 2) ^ 13) = 8 * (M + 2) ^ 14 := by ring
        omega
      refine ⟨hB', hK, hs, hst, hl'.symm ▸ hpl, hm', by simp [updateBlock, hbl], ?_⟩
      intro a ha
      unfold updateBlock at ha
      dsimp only at ha
      rcases mem_set_or _ _ _ _ ha with hmem | rfl
      · exact hbm a hmem
      · exact hsum_lt
    · exact ⟨hB', hK, hs, hst, hpl, hpm, hbl, hbm⟩
  fits := by
    intro M i x _ hx
    obtain ⟨hB, hK, hs, hst, hpl, hpm, hbl, hbm⟩ := hx
    set C := (polyEnvelope 8 14).eval M i
    have hMC : M ≤ C := (polyEnvelope 8 14).covers M i
    have hMiC : M + i ≤ C := by change M + i ≤ M + i + 8 * (M + 2) ^ 14; omega
    have h8C : M + 8 * (M + 2) ^ 14 ≤ C := by
      change M + 8 * (M + 2) ^ 14 ≤ M + i + 8 * (M + 2) ^ 14; omega
    refine SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hB.widen hMiC, hK.widen hMC⟩,
      SizeOK.pair_iff.mpr ⟨hs.widen hMC,
        SizeOK.pair_iff.mpr ⟨SizeOK.list_iff.mpr ⟨lt_of_lt_of_le hpl hMC,
            fun a ha => lt_of_lt_of_le (hpm a ha) h8C⟩,
          SizeOK.pair_iff.mpr ⟨SizeOK.list_iff.mpr ⟨lt_of_lt_of_le hbl hMC,
            fun a ha => lt_of_lt_of_le (hbm a ha) h8C⟩, hst.widen hMC⟩⟩⟩⟩

/-- Pure loop semantics: iterate `stepBlock E` for `k` steps. -/
def loopRun (k : ℕ) (x : LoopState S) : LoopState S :=
  match k with
  | 0 => x
  | k + 1 => if x.1.1 < x.1.2 then loopRun k (stepBlock E x) else x

def loopOut (x : LoopState S) : LoopState S := loopRun E (x.1.2 - x.1.1) x

/-- Metered cost of the loop from state `x`. -/
def loopMeter (fee : LoopState S → ℕ) (k : ℕ) (x : LoopState S) : ℕ :=
  match k with
  | 0 => 1
  | k + 1 => if x.1.1 < x.1.2 then fee x + 2 + loopMeter fee k (stepBlock E x) else 1

def loopCost (fee : LoopState S → ℕ) (x : LoopState S) : ℕ :=
  loopMeter E fee (x.1.2 - x.1.1) x

private theorem loop_solves (fee : LoopState S → ℕ) :
    (Kernel.loop loopMore (loopBody E fee)).Solves (fun x y => y = loopOut E x)
      (loopCost E fee) := by
  have aux : ∀ k (x : LoopState S), x.1.2 - x.1.1 = k →
      ∃ y j, (Kernel.loop loopMore (loopBody E fee)).run x y j ∧
        y = loopRun E k x ∧ j ≤ loopMeter E fee k x := by
    intro k
    induction k with
    | zero =>
      intro x hk
      have hnot : ¬loopMore x := by unfold loopMore; omega
      exact ⟨x, 1, Kernel.Repeat.stop hnot, rfl, le_rfl⟩
    | succ k ih =>
      intro x hk
      have hmore : loopMore x := by unfold loopMore; omega
      have hnext_B : (stepBlock E x).1.1 = x.1.1 + 1 := by
        unfold stepBlock; dsimp only; split_ifs <;> rfl
      have hnext_K : (stepBlock E x).1.2 = x.1.2 := by
        unfold stepBlock; dsimp only; split_ifs <;> rfl
      have hk' : (stepBlock E x).1.2 - (stepBlock E x).1.1 = k := by omega
      obtain ⟨y, j, hr, hy, hj⟩ := ih (stepBlock E x) hk'
      have hlt : x.1.1 < x.1.2 := hmore
      have hstep_run : (loopBody E fee).run x (stepBlock E x) (fee x + 1) :=
        ⟨hmore, Kernel.call_run (stepBlock E) fee x⟩
      refine ⟨y, 1 + (fee x + 1) + j, Kernel.Repeat.step hmore hstep_run hr, ?_, ?_⟩
      · rw [hy]; simp only [loopRun, if_pos hlt]
      · simp only [loopMeter, if_pos hlt]; omega
  intro x
  exact aux (x.1.2 - x.1.1) x rfl

private theorem loopCost_growth :
    Growth (loopCost E (stepBlockRegion E).plan.cost) := by
  obtain ⟨C, d, hE⟩ := E.region.growth.bound
  have hstep_bound : ∀ (x₀ x' : LoopState S),
      x'.1.2 = x₀.1.2 → x'.2.1 = x₀.2.1 → x'.2.2.2.2 = x₀.2.2.2.2 → x'.1.1 < x₀.1.2 →
      (stepBlockRegion E).plan.cost x' ≤
        13 * inputMetric x₀ + C * 6 ^ d * (inputMetric x₀ + 2) ^ d + 22 := by
    intro x₀ x' hK hs hst hlt
    rw [stepBlockRegion_cost]
    split_ifs with hpos
    · set sc := x₀.2.2.2.2.1
      set ar := x₀.2.2.2.2.2
      rw [hs, hst]
      set sz := Coordinates.read ar.2.1.1 x'.1.1
      have hmS : inputMetric x₀.2.1 ≤ inputMetric x₀ :=
        (inferInstance : Growth.MetricPath (fun x : LoopState S => x.2.1)).le x₀
      have hmK : x₀.1.2 ≤ inputMetric x₀ := by
        have h1 : x₀.1.2 ≤ inputMetric x₀.1.2 :=
          le_inputMetric x₀.1.2 (by change x₀.1.2 ∈ [x₀.1.2]; simp)
        exact h1.trans ((inferInstance : Growth.MetricPath (fun x : LoopState S => x.1.2)).le x₀)
      have hmB : x'.1.1 ≤ inputMetric x₀ := le_trans hlt.le hmK
      have hmSc : inputMetric sc ≤ inputMetric x₀ :=
        (inferInstance : Growth.MetricPath (fun x : LoopState S => x.2.2.2.2.1)).le x₀
      have hsz : sz ≤ inputMetric x₀ := by
        have h1 : sz ≤ inputMetric ar.2.1.1 := by
          unfold sz Coordinates.read
          cases h : ar.2.1.1[x'.1.1]? with
          | none => exact Nat.zero_le _
          | some v =>
            refine le_inputMetric ar.2.1.1 ?_
            change v ∈ ar.2.1.1.length :: ar.2.1.1.flatMap (fun n => [n])
            exact List.mem_cons_of_mem _
              (List.mem_flatMap.mpr ⟨v, List.mem_of_getElem? h, by simp⟩)
        exact h1.trans
          ((inferInstance : Growth.MetricPath (fun x : LoopState S => x.2.2.2.2.2.2.1.1)).le x₀)
      have hlen_s : (Code.encode (Value := ℕ) x₀.2.1).length ≤ inputMetric x₀ :=
        (length_le_inputMetric x₀.2.1).trans hmS
      set req := reqOfBlock x'.1.1 x₀.2.2.2.2
      have hlen_req : (Code.encode (Value := ℕ) req).length = 5 + 3 * sz := by
        change ([x'.1.1, sc.2.2.2.1.1, sc.2.2.2.1.2.1, sc.2.2.2.1.2.2] ++
          (loadRatioList (blockStart ar.2.1.2.1 x'.1.1) sz sc.1.2.1 ar.1.1 ar.2.1.2.2).length ::
          (loadRatioList (blockStart ar.2.1.2.1 x'.1.1) sz sc.1.2.1 ar.1.1 ar.2.1.2.2).flatMap
            (Code.encode (Value := ℕ))).length = 5 + 3 * sz
        rw [List.length_append, List.length_cons]
        have hf : ((loadRatioList (blockStart ar.2.1.2.1 x'.1.1) sz sc.1.2.1 ar.1.1 ar.2.1.2.2).flatMap
            (Code.encode (Value := ℕ))).length = 3 * sz := by
          unfold loadRatioList
          rw [List.length_flatMap]
          have h3 : ∀ r : Ratio, (Code.encode (Value := ℕ) r).length = 3 := fun _ => rfl
          simp [List.map_map, Function.comp_def, h3, Nat.mul_comm]
        simp [hf]; omega
      have hmem_req : ∀ n ∈ Code.encode (Value := ℕ) req, n ≤ inputMetric x₀ := by
        intro n hn
        change n ∈ [x'.1.1, sc.2.2.2.1.1, sc.2.2.2.1.2.1, sc.2.2.2.1.2.2] ++
          (loadRatioList (blockStart ar.2.1.2.1 x'.1.1) sz sc.1.2.1 ar.1.1 ar.2.1.2.2).length ::
          (loadRatioList (blockStart ar.2.1.2.1 x'.1.1) sz sc.1.2.1 ar.1.1 ar.2.1.2.2).flatMap
            (Code.encode (Value := ℕ)) at hn
        rcases List.mem_append.mp hn with h1 | h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl | rfl | rfl
          · exact hmB
          · exact (le_inputMetric sc (by
              change sc.2.2.2.1.1 ∈ Code.encode (Value := ℕ) sc; simp [Code.encode])).trans hmSc
          · exact (le_inputMetric sc (by
              change sc.2.2.2.1.2.1 ∈ Code.encode (Value := ℕ) sc; simp [Code.encode])).trans hmSc
          · exact (le_inputMetric sc (by
              change sc.2.2.2.1.2.2 ∈ Code.encode (Value := ℕ) sc; simp [Code.encode])).trans hmSc
        · rcases List.mem_cons.mp h2 with rfl | h3
          · simpa [loadRatioList] using hsz
          · obtain ⟨rat, hrat, hnin⟩ := List.mem_flatMap.mp h3
            obtain ⟨idx, -, rfl⟩ := List.mem_map.mp hrat
            change n ∈ [Coordinates.read ar.1.1
              (Coordinates.read ar.2.1.2.2 (blockStart ar.2.1.2.1 x'.1.1 + idx)),
              0, sc.1.2.1] at hnin
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hnin
            rcases hnin with rfl | rfl | rfl
            · have hld : Coordinates.read ar.1.1
                  (Coordinates.read ar.2.1.2.2 (blockStart ar.2.1.2.1 x'.1.1 + idx)) ≤
                  inputMetric ar.1.1 := by
                set idx0 := Coordinates.read ar.2.1.2.2 (blockStart ar.2.1.2.1 x'.1.1 + idx)
                unfold Coordinates.read
                cases hg : ar.1.1[idx0]? with
                | none => exact Nat.zero_le _
                | some v =>
                  refine le_inputMetric ar.1.1 ?_
                  change v ∈ ar.1.1.length :: ar.1.1.flatMap (fun n => [n])
                  exact List.mem_cons_of_mem _
                    (List.mem_flatMap.mpr ⟨v, List.mem_of_getElem? hg, by simp⟩)
              exact hld.trans
                ((inferInstance : Growth.MetricPath (fun x : LoopState S => x.2.2.2.2.2.1.1)).le x₀)
            · exact Nat.zero_le _
            · exact (le_inputMetric sc (by
                change sc.1.2.1 ∈ Code.encode (Value := ℕ) sc; simp [Code.encode])).trans hmSc
      have hfold : ∀ (l : List ℕ) (init b : ℕ), init ≤ b → (∀ n ∈ l, n ≤ b) →
          l.foldr max init ≤ b := by
        intro l
        induction l with
        | nil => intro init b hi _; exact hi
        | cons a l ih =>
          intro init b hi hm
          exact max_le (hm a (by simp)) (ih init b hi (fun n hn => hm n (by simp [hn])))
      have hmet_le : inputMetric (x₀.2.1, req) ≤ 4 * inputMetric x₀ + 5 := by
        change (Code.encode (Value := ℕ) (x₀.2.1, req)).foldr max
          (Code.encode (Value := ℕ) (x₀.2.1, req)).length ≤ 4 * inputMetric x₀ + 5
        apply hfold
        · change (Code.encode (Value := ℕ) x₀.2.1 ++ Code.encode (Value := ℕ) req).length ≤ _
          rw [List.length_append, hlen_req]
          omega
        · intro n hn
          change n ∈ Code.encode (Value := ℕ) x₀.2.1 ++ Code.encode (Value := ℕ) req at hn
          rcases List.mem_append.mp hn with h1 | h2
          · exact ((le_inputMetric x₀.2.1 h1).trans hmS).trans (by omega)
          · exact (hmem_req n h2).trans (by omega)
      have hE' : E.region.plan.cost (x₀.2.1, req) ≤ C * 6 ^ d * (inputMetric x₀ + 2) ^ d := by
        calc E.region.plan.cost (x₀.2.1, req)
          _ ≤ C * (inputMetric (x₀.2.1, req) + 2) ^ d := hE _
          _ ≤ C * (6 * (inputMetric x₀ + 2)) ^ d :=
              Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d)
          _ = C * 6 ^ d * (inputMetric x₀ + 2) ^ d := by rw [Nat.mul_pow]; ring
      omega
    · omega
  have hmeter_le : ∀ (x₀ : LoopState S) (k : ℕ) (x' : LoopState S),
      x'.1.2 = x₀.1.2 → x'.2.1 = x₀.2.1 → x'.2.2.2.2 = x₀.2.2.2.2 →
      loopMeter E (stepBlockRegion E).plan.cost k x' ≤
        k * (13 * inputMetric x₀ + C * 6 ^ d * (inputMetric x₀ + 2) ^ d + 24) + 1 := by
    intro x₀ k
    induction k with
    | zero => intro x' _ _ _; simp [loopMeter]
    | succ k ih =>
      intro x' hK hs hst
      unfold loopMeter
      split_ifs with hlt
      · have h1 := hstep_bound x₀ x' hK hs hst (hK ▸ hlt)
        have hinv : (stepBlock E x').1.2 = x₀.1.2 ∧ (stepBlock E x').2.1 = x₀.2.1 ∧
            (stepBlock E x').2.2.2.2 = x₀.2.2.2.2 := by
          unfold stepBlock; dsimp only
          split_ifs
          · exact ⟨hK, (E.keeps _).trans hs, hst⟩
          · exact ⟨hK, hs, hst⟩
        have h2 := ih (stepBlock E x') hinv.1 hinv.2.1 hinv.2.2
        rw [Nat.succ_mul]
        omega
      · omega
  have hbound : ∀ x : LoopState S,
      loopCost E (stepBlockRegion E).plan.cost x ≤
        inputMetric x * (13 * inputMetric x + C * 6 ^ d * (inputMetric x + 2) ^ d + 24) + 1 := by
    intro x
    have hk : x.1.2 - x.1.1 ≤ inputMetric x := by
      have h1 : x.1.2 ≤ inputMetric x.1.2 := le_inputMetric x.1.2 (by change x.1.2 ∈ [x.1.2]; simp)
      have h2 := h1.trans ((inferInstance : Growth.MetricPath (fun x : LoopState S => x.1.2)).le x)
      omega
    exact (hmeter_le x (x.1.2 - x.1.1) x rfl rfl rfl).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) 1)
  let g (x : LoopState S) :=
    inputMetric x * (13 * inputMetric x + C * 6 ^ d * (inputMetric x + 2) ^ d + 24) + 1
  have hg : Growth g := by unfold g; infer_instance
  exact Growth.of_le (g := g) hbound

/-- Compiled block-evaluation loop over `B = 0 .. K-1`! -/
noncomputable def evalLoopRegion : VerifiedRegion (loopOut E) :=
  let t := stepBlockRegion E
  let body : KernelRegion (loopBody E t.plan.cost) :=
    let b := (KernelRegion.ofMobile t.code).expand (Countdown.expand t.plan (fun _ => le_rfl))
    KernelRegion.ofMobile (b.code.during loopMore)
  (KernelRegion.loop (headLtProbe (S × LoopRest)) body (loopBound E t.plan.cost)).verified
    (loopCost E t.plan.cost) (loopCost_growth E) (loop_solves E t.plan.cost)

theorem evalLoopRegion_cost (x : LoopState S) :
    (evalLoopRegion E).plan.cost x = loopCost E (stepBlockRegion E).plan.cost x := rfl

end EvalLoop

/-! ## Stage C3: building `List BlockHead` via `Lift.liftRowsRegion` -/

abbrev HeadIn := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)
-- ((m, K, gridBase), (primal, costBlockSum, blockSize, ceilTab))

def blockHeadEntry (h : HeadIn) (i : ℕ) : BlockHead :=
  let m := h.1.1
  let gridBase := h.1.2.2
  if i < m + m then
    (0, 0, 64 * gridBase, Coordinates.read h.2.1 i)
  else
    let B := i - (m + m)
    let sz := Coordinates.read h.2.2.2.1 B
    let p := Coordinates.read h.2.2.2.2 (sz + 3)
    (B, 1, gridBase * p * p * p, Coordinates.read h.2.2.1 B)

def blockHeadCount (h : HeadIn) : ℕ := h.1.1 + h.1.1 + h.1.2.1

def blockHeads (h : HeadIn) : List BlockHead :=
  (List.range (blockHeadCount h)).map (blockHeadEntry h)

def blockHeadFlatWord (h : HeadIn) (k : ℕ) : ℕ :=
  let row := blockHeadEntry h (k / 4)
  let s := k % 4
  if s = 0 then row.1
  else if s = 1 then row.2.1
  else if s = 2 then row.2.2.1
  else row.2.2.2

private theorem blockHeadFlatWord_eq_rows (h : HeadIn) :
    (blockHeadCount h, (List.range (4 * blockHeadCount h)).map (blockHeadFlatWord h)) =
      MachineKit.Control.rows (blockHeads h) := by
  unfold MachineKit.Control.rows blockHeads
  simp only [List.length_map, List.length_range]
  congr 1
  refine flatMap_words_eq_range 4 (blockHeadCount h) (by decide)
    (blockHeadEntry h) (blockHeadFlatWord h) (fun _ _ => rfl) (fun i _ s hs => ?_)
  unfold blockHeadFlatWord
  have hdiv : (4 * i + s) / 4 = i := by omega
  have hmod : (4 * i + s) % 4 = s := by omega
  rw [hdiv, hmod]
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> rfl

def blockHeadRawWork (h : HeadIn) : ℕ := 3 * (4 * blockHeadCount h) + 4
instance : Growth blockHeadRawWork := by unfold blockHeadRawWork blockHeadCount; infer_instance

noncomputable def blockHeadRawFillRegion :
    VerifiedRegion (fun h : HeadIn =>
      (h, (List.range (4 * blockHeadCount h)).map (blockHeadFlatWord h))) :=
  verified_bounded(Algorithm.fillRows (fun h : HeadIn => 4 * blockHeadCount h) blockHeadFlatWord,
    blockHeadRawWork, fill_cost (fun h : HeadIn => 4 * blockHeadCount h) blockHeadFlatWord)

noncomputable def blockHeadsRegion :
    VerifiedRegion (fun h : HeadIn => (h, blockHeads h)) :=
  liftRowsRegion blockHeads
    ((blockHeadRawFillRegion.thenDo (verified_action(fun y : HeadIn × List ℕ =>
      (y.1, (blockHeadCount y.1, y.2))))).congr (fun h => by
        dsimp only
        rw [blockHeadFlatWord_eq_rows]))

theorem blockHeadsRegion_cost (h : HeadIn) :
    blockHeadsRegion.plan.cost h = 12 * blockHeadCount h + 6 := by
  change (3 * (4 * blockHeadCount h) + 4) + 1 + 1 = _
  omega

/-! ## Combining C1, C2, C3 into `evalF0` and `evalF0Region` -/

def makeStaticC2 (inp : Input) (ptab : List ℕ) (Z : ℕ) : StaticC2 :=
  let st := inp.1
  let pt := inp.2.1
  let sg := inp.2.2.1
  let sc4 := inp.2.2.2.1
  let ar4 := inp.2.2.2.2
  let m := st.1.2.1
  let S_pt := pt.1
  let nG := sc4.1
  let stepW := sc4.2.2.1
  let fine := sc4.2.2.2
  let δ := fine.2.1
  let δ_mag := δ.1.1 - δ.1.2
  let δ_den := δ.2
  (((m, S_pt, nG), sg.1, stepW, (fine.1, (δ_mag, δ_den), Z)),
   ((pt.2.1.2.2, ar4.1, ptab), (ar4.2.1, ar4.2.2.1, ar4.2.2.2), (pt.2.2.2.2, sg.2)))

def computeZ (inp : Input) : ℕ :=
  let pt := inp.2.1
  let sg := inp.2.2.1
  let sc4 := inp.2.2.2.1
  let nG := sc4.1
  let stepW := sc4.2.2.1
  let fine := sc4.2.2.2
  let ml := maxLoadOf pt.2.1.2.2
  max fine.2.2 (32 * nG * ml * sg.1.1 * stepW.2.2 * stepW.1.2 + 1)

def prepC1 (inp : Input) :
    ((ℕ × ℕ) × LoopRest) × ((ℕ × ℕ × ℕ) × List ℕ) :=
  let st := inp.1
  let sc4 := inp.2.2.2.1
  let m := st.1.2.1
  let J := st.1.2.2.1
  let K := st.1.2.2.2
  let p0 := primalInit (toPrimalInitIn inp)
  let Z := computeZ inp
  let ptab := powTable Z
  let zerosK := (List.range K).map fun _ => (0 : ℕ)
  let stat := makeStaticC2 inp ptab Z
  let ceilTab := ceilPowTable (J + 3)
  (((0, K), (p0, zerosK, stat)), ((m, K, sc4.2.1), ceilTab))

private abbrev PrepKeep1 :=
  (ℕ × (ℕ × ℕ) × ℕ × FineWords) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)
-- ((K, tau, gridBase, fine), (loads, groupSize, blockSize, blockEnds, blockLoads))

private abbrev PrepKeep2 :=
  ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × FineWords)) ×
  (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List Parts × List (ℕ × ℕ))
-- (((m, J, K, S, nG), tau, stepW, (gridBase, fine)),
--  (p0, groupSize, blockSize, blockEnds, blockLoads, yLoad, lin))

private abbrev PrepKeep3 :=
  ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × FineWords)) ×
  (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List Parts × List (ℕ × ℕ))
-- adds `loads` back into PrepKeep2

set_option maxHeartbeats 800000 in
noncomputable def prepC1Region :
    VerifiedRegion (fun inp : Input => prepC1 inp) :=
  let s1 := verified_action(fun inp : Input =>
    (toPrimalInitIn inp,
     (((inp.1.1.2.2.2, inp.2.2.1.1, inp.2.2.2.1.2.1, inp.2.2.2.1.2.2.2),
       (inp.2.1.2.1.2.2, inp.2.2.2.2.1, inp.2.2.2.2.2.1, inp.2.2.2.2.2.2.1,
        inp.2.2.2.2.2.2.2)) : PrepKeep1)))
  let s2 := s1.thenDo (primalInitRegion.first PrepKeep1)
  let s3 := s2.thenDo (verified_action(fun y : (PrimalInitIn × List ℕ) × PrepKeep1 =>
    let pi := y.1.1
    let p0 := y.1.2
    let k1 := y.2
    (k1.2.1,
     ((((pi.1.1, pi.1.2.1, k1.1.1, pi.1.2.2.2.1, pi.1.2.2.2.2),
        k1.1.2.1, pi.2.1, (k1.1.2.2.1, k1.1.2.2.2)),
       (p0, k1.2.2.1, k1.2.2.2.1, k1.2.2.2.2.1, k1.2.2.2.2.2,
        pi.2.2.2.2.2.1.2.2, pi.2.2.2.2.2.2)) : PrepKeep2))))
  let s4 := s3.thenDo (maxLoadRegion.first PrepKeep2)
  let s5 := s4.thenDo (verified_action(fun y : (List ℕ × ℕ) × PrepKeep2 =>
    let sc := y.2.1
    let ar := y.2.2
    let nG := sc.1.2.2.2.2
    let tauN := sc.2.1.1
    let hD := sc.2.2.1.1.2
    let αD := sc.2.2.1.2.2
    let fine := sc.2.2.2.2
    let Z := max fine.2.2 (32 * nG * y.1.2 * tauN * αD * hD + 1)
    (Z, (Z, ((sc, (y.1.1, ar.1, ar.2.1, ar.2.2.1, ar.2.2.2.1, ar.2.2.2.2.1,
               ar.2.2.2.2.2.1, ar.2.2.2.2.2.2)) : PrepKeep3)))))
  let s6 := s5.thenDo (powTableRegion.first (ℕ × PrepKeep3))
  let s7 := s6.thenDo (verified_action(fun y : List ℕ × (ℕ × PrepKeep3) =>
    let K := y.2.2.1.1.2.2.1
    (K, ((y.2.1, y.1), y.2.2))))
  let s8 := s7.thenDo (Bucket.zeroNatRegion.first ((ℕ × List ℕ) × PrepKeep3))
  let s9 := s8.thenDo (verified_action(fun y : (ℕ × List ℕ) × (ℕ × List ℕ) × PrepKeep3 =>
    let J := y.2.2.1.1.2.1
    (J + 3, (y.1.2, y.2.1, y.2.2))))
  let s10 := s9.thenDo (ceilPowTableRegion.first (List ℕ × (ℕ × List ℕ) × PrepKeep3))
  (s10.thenDo (verified_action(fun y : (ℕ × List ℕ) × List ℕ × (ℕ × List ℕ) × PrepKeep3 =>
    let ceilTab := y.1.2
    let zerosK := y.2.1
    let Z := y.2.2.1.1
    let ptab := y.2.2.1.2
    let sc := y.2.2.2.1
    let ar := y.2.2.2.2
    let m := sc.1.1
    let K := sc.1.2.2.1
    let S_pt := sc.1.2.2.2.1
    let nG := sc.1.2.2.2.2
    let tau := sc.2.1
    let stepW := sc.2.2.1
    let gridBase := sc.2.2.2.1
    let fine := sc.2.2.2.2
    let loads := ar.1
    let p0 := ar.2.1
    let groupSize := ar.2.2.1
    let blockSize := ar.2.2.2.1
    let blockEnds := ar.2.2.2.2.1
    let blockLoads := ar.2.2.2.2.2.1
    let yLoad := ar.2.2.2.2.2.2.1
    let lin := ar.2.2.2.2.2.2.2
    let stat : StaticC2 :=
      (((m, S_pt, nG), tau, stepW,
        (fine.1, (fine.2.1.1.1 - fine.2.1.1.2, fine.2.1.2), Z)),
       ((loads, groupSize, ptab), (blockSize, blockEnds, blockLoads), (yLoad, lin)))
    (((0, K), (p0, zerosK, stat)), ((m, K, gridBase), ceilTab))))).congr (fun _ => rfl)

theorem prepC1Region_cost (inp : Input)
    (hJ : inp.2.1.2.1.2.2.length = inp.1.1.2.2.1) :
    let m := inp.1.1.2.1
    let J := inp.1.1.2.2.1
    let K := inp.1.1.2.2.2
    prepC1Region.plan.cost inp ≤ 6 * m + 14 * J + 3 * K + 9 * Nat.log2 (computeZ inp) + 80 := by
  intro m J K
  have hp := powTableRegion_cost (computeZ inp)
  have hc := ceilPowTableRegion_cost (J + 3)
  change 1 + (3 * (m + m + J) + 4) + 1 +
    (1 + (4 * inp.2.1.2.1.2.2.length + 3)) + 1 +
    powTableRegion.plan.cost (computeZ inp) + 1 +
    (3 * K + 4) + 1 +
    ceilPowTableRegion.plan.cost (J + 3) + 1 ≤ _
  rw [hJ]
  omega

/-- Pure `Growth` for `inputMetric (prepC1 inp)` (uses `[Loader Input]` and `[MetricBound]`). -/
private theorem prepC1_metric_growth :
    Growth (fun inp : Input => inputMetric (prepC1 inp)) := by
  let ob := Classical.choice (prepC1Region.code.outputBound
    (ht := prepC1Region.growth) prepC1Region.plan.correct)
  let cap := capacity (A := Input) (Loader.reserve (A := Input))
  letI : Growth cap := by unfold cap capacity; infer_instance
  letI := prepC1Region.growth
  let live (inp : Input) := ob.cap.eval (cap inp) (prepC1Region.plan.cost inp)
  letI : Growth live := ob.cap.small inferInstance inferInstance
  let b (inp : Input) :=
    Layout.width (A := ((ℕ × ℕ) × LoopRest) × ((ℕ × ℕ × ℕ) × List ℕ)) * live inp
  letI : Growth b := by unfold b; infer_instance
  refine Growth.of_le (g := b) (fun inp => ?_)
  have hs := ob.size (Loader.sizeOK inp)
  have hm := ob.cap.mono (m := cap inp) (n := cap inp) (i := 0) (j := prepC1Region.plan.cost inp)
    le_rfl (Nat.zero_le _)
  exact Layout.MetricBound.bound (hs.widen hm)

/-- Pure C3 finish: from `(LoopRest, ((m, K, gridBase), ceilTab))`, build `(primal, blockHeads)`. -/
def finishC3 (z : LoopRest × ((ℕ × ℕ × ℕ) × List ℕ)) : List ℕ × List BlockHead :=
  let primal := z.1.1
  let bsum := z.1.2.1
  let blockSize := z.1.2.2.2.2.1.1
  let hd : HeadIn := (z.2.1, (primal, bsum, blockSize, z.2.2))
  (primal, blockHeads hd)

noncomputable def finishC3Region :
    VerifiedRegion finishC3 :=
  let s1 := verified_action(fun z : LoopRest × ((ℕ × ℕ × ℕ) × List ℕ) =>
    ((z.2.1, (z.1.1, z.1.2.1, z.1.2.2.2.2.1.1, z.2.2)) : HeadIn))
  let s2 := s1.thenDo blockHeadsRegion
  (s2.thenDo (verified_action(fun y : HeadIn × List BlockHead => (y.1.2.1, y.2)))).congr
    (fun _ => rfl)

theorem finishC3Region_cost (z : LoopRest × ((ℕ × ℕ × ℕ) × List ℕ)) :
    finishC3Region.plan.cost z = 12 * (z.2.1.1 + z.2.1.1 + z.2.1.2.1) + 8 := by
  change 1 + blockHeadsRegion.plan.cost _ + 1 = _
  rw [blockHeadsRegion_cost]
  unfold blockHeadCount
  dsimp only
  omega

/-- Complete Stage C function `evalF0 E : S × Input → S × (List ℕ × List BlockHead)`. -/
def evalF0 {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S)
    (x : S × Input) : Output S :=
  let p := prepC1 x.2
  let out := loopOut E (p.1.1, x.1, p.1.2)
  (out.2.1, finishC3 (out.2.2, p.2))

private theorem inputMetric_pair_le {A B : Type} [Code A ℕ] [Code B ℕ] (a : A) (b : B) :
    inputMetric (a, b) ≤ inputMetric a + inputMetric b := by
  have hfold : ∀ (l : List ℕ) (init k : ℕ), init ≤ k → (∀ n ∈ l, n ≤ k) →
      l.foldr max init ≤ k := by
    intro l
    induction l with
    | nil => intro init k hi _; exact hi
    | cons x l ih =>
      intro init k hi hm
      exact max_le (hm x (by simp)) (ih init k hi (fun n hn => hm n (by simp [hn])))
  unfold inputMetric
  apply hfold
  · change (Code.encode (Value := ℕ) a ++ Code.encode (Value := ℕ) b).length ≤ _
    rw [List.length_append]
    exact Nat.add_le_add (length_le_inputMetric a) (length_le_inputMetric b)
  · intro n hn
    change n ∈ Code.encode (Value := ℕ) a ++ Code.encode (Value := ℕ) b at hn
    rcases List.mem_append.mp hn with h1 | h2
    · exact (le_inputMetric a h1).trans (Nat.le_add_right _ _)
    · exact (le_inputMetric b h2).trans (Nat.le_add_left _ _)

set_option maxHeartbeats 1200000 in
/-- Complete Stage C compiled region (no `[Loader S]` / `[MetricBound S]`). -/
noncomputable def evalF0Region {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) :
    VerifiedRegion (evalF0 E) :=
  let w0 : Wire (fun x : S × Input => (x.2, x.1)) :=
    let w := Wire.id (S × Input); w.snd.pair w.fst
  let w1 : Wire (fun y : (((ℕ × ℕ) × LoopRest) × ((ℕ × ℕ × ℕ) × List ℕ)) × S =>
      (((y.1.1.1, y.2, y.1.1.2) : LoopState S), y.1.2)) :=
    let w := Wire.id ((((ℕ × ℕ) × LoopRest) × ((ℕ × ℕ × ℕ) × List ℕ)) × S)
    (w.fst.fst.fst.pair (w.snd.pair w.fst.fst.snd)).pair w.fst.snd
  let w2 : Wire (fun y : LoopState S × ((ℕ × ℕ × ℕ) × List ℕ) =>
      ((y.1.2.2, y.2), y.1.2.1)) :=
    let w := Wire.id (LoopState S × ((ℕ × ℕ × ℕ) × List ℕ))
    (w.fst.snd.snd.pair w.snd).pair w.fst.snd.fst
  let w3 : Wire (fun y : (List ℕ × List BlockHead) × S => (y.2, y.1)) :=
    let w := Wire.id ((List ℕ × List BlockHead) × S)
    w.snd.pair w.fst
  let r0 := wired w0 (by unfold w0; wire_nodup)
  letI := prepC1Region.growth
  letI : Growth (fun x : S × Input => prepC1Region.plan.cost x.2) :=
    Growth.snd (A := S) prepC1Region.plan.cost
  let c1 (x : S × Input) := 1 + prepC1Region.plan.cost x.2
  letI : Growth c1 := by unfold c1; infer_instance
  let r1 := seq r0 (prepC1Region.first S) c1 (fun _ => le_rfl)
  let c2 (x : S × Input) := c1 x + 1
  letI : Growth c2 := by unfold c2; infer_instance
  let r2 := seq r1 (wired w1 (by unfold w1; wire_nodup)) c2 (fun _ => le_rfl)
  letI : Growth (fun x : S × Input =>
      (evalLoopRegion E).plan.cost ((prepC1 x.2).1.1, x.1, (prepC1 x.2).1.2)) := by
    obtain ⟨C, d, hL⟩ := (evalLoopRegion E).growth.bound
    letI := prepC1_metric_growth
    letI : Growth (fun x : S × Input => inputMetric (prepC1 x.2)) :=
      Growth.snd (A := S) (fun inp => inputMetric (prepC1 inp))
    let g (x : S × Input) := C * (inputMetric x + 2 * inputMetric (prepC1 x.2) + 2) ^ d
    have hg : Growth g := by unfold g; infer_instance
    refine Growth.of_le (g := g) (fun x => ?_)
    have hmS : inputMetric x.1 ≤ inputMetric x :=
      (inferInstance : Growth.MetricPath (fun x : S × Input => x.1)).le x
    have hmP1 : inputMetric (prepC1 x.2).1.1 ≤ inputMetric (prepC1 x.2) :=
      (inferInstance : Growth.MetricPath
        (fun y : ((ℕ × ℕ) × LoopRest) × ((ℕ × ℕ × ℕ) × List ℕ) => y.1.1)).le _
    have hmP2 : inputMetric (prepC1 x.2).1.2 ≤ inputMetric (prepC1 x.2) :=
      (inferInstance : Growth.MetricPath
        (fun y : ((ℕ × ℕ) × LoopRest) × ((ℕ × ℕ × ℕ) × List ℕ) => y.1.2)).le _
    have hmet : inputMetric ((prepC1 x.2).1.1, x.1, (prepC1 x.2).1.2) ≤
        inputMetric x + 2 * inputMetric (prepC1 x.2) := by
      have h1 := inputMetric_pair_le (prepC1 x.2).1.1 (x.1, (prepC1 x.2).1.2)
      have h2 := inputMetric_pair_le x.1 (prepC1 x.2).1.2
      omega
    exact (hL _).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d))
  let c3 (x : S × Input) := c2 x +
    (evalLoopRegion E).plan.cost ((prepC1 x.2).1.1, x.1, (prepC1 x.2).1.2)
  letI : Growth c3 := by unfold c3; infer_instance
  let r3 := seq r2 ((evalLoopRegion E).first ((ℕ × ℕ × ℕ) × List ℕ)) c3 (fun _ => le_rfl)
  let c4 (x : S × Input) := c3 x + 1
  letI : Growth c4 := by unfold c4; infer_instance
  let r4 := seq r3 (wired w2 (by unfold w2; wire_nodup)) c4 (fun _ => le_rfl)
  letI : Growth (fun x : S × Input => 12 * (x.2.1.1.2.1 + x.2.1.1.2.1 + x.2.1.1.2.2.2) + 8) := by
    have h1 : Growth (fun x : S × Input => x.2.1.1.2.1) :=
      Growth.comp (fun n : ℕ => n) (fun x : S × Input => x.2.1.1.2.1)
        ((inferInstance : Growth.MetricPath (fun x : S × Input => x.2.1.1.2.1)).le)
    have h2 : Growth (fun x : S × Input => x.2.1.1.2.2.2) :=
      Growth.comp (fun n : ℕ => n) (fun x : S × Input => x.2.1.1.2.2.2)
        ((inferInstance : Growth.MetricPath (fun x : S × Input => x.2.1.1.2.2.2)).le)
    infer_instance
  let c5 (x : S × Input) := c4 x + (12 * (x.2.1.1.2.1 + x.2.1.1.2.1 + x.2.1.1.2.2.2) + 8)
  letI : Growth c5 := by unfold c5; infer_instance
  let r5 := seq r4 (finishC3Region.first S) c5
    (fun x => by
      change 1 + prepC1Region.plan.cost x.2 + 1 +
        (evalLoopRegion E).plan.cost ((prepC1 x.2).1.1, x.1, (prepC1 x.2).1.2) + 1 +
        finishC3Region.plan.cost _ ≤ c5 x
      rw [finishC3Region_cost]
      dsimp only [c5, c4, c3, c2, c1, prepC1]; omega)
  let c6 (x : S × Input) := c5 x + 1
  letI : Growth c6 := by unfold c6; infer_instance
  (seq r5 (wired w3 (by unfold w3; wire_nodup)) c6
    (fun x => by
      change 1 + prepC1Region.plan.cost x.2 + 1 +
        (evalLoopRegion E).plan.cost ((prepC1 x.2).1.1, x.1, (prepC1 x.2).1.2) + 1 +
        finishC3Region.plan.cost _ + 1 ≤ c6 x
      rw [finishC3Region_cost]
      dsimp only [c6, c5, c4, c3, c2, c1, prepC1]; omega)).congr (fun _ => rfl)

/-! ## Cost bound and structural specification of `evalF0` -/

theorem loopCost_le {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S)
    (T : ℕ) (x : LoopState S)
    (hT : ∀ B, x.1.1 ≤ B → B < x.1.2 → 0 < Coordinates.read x.2.2.2.2.2.2.1.1 B →
      E.region.plan.cost (x.2.1, reqOfBlock B x.2.2.2.2) ≤ T) :
    loopCost E (stepBlockRegion E).plan.cost x ≤
      13 * ((List.range (x.1.2 - x.1.1)).map fun d =>
          Coordinates.read x.2.2.2.2.2.2.1.1 (x.1.1 + d)).sum +
        (x.1.2 - x.1.1) * (T + 24) + 1 := by
  have aux : ∀ k (y : LoopState S),
      y.1.2 - y.1.1 = k →
      (∀ B, y.1.1 ≤ B → B < y.1.2 → 0 < Coordinates.read y.2.2.2.2.2.2.1.1 B →
        E.region.plan.cost (y.2.1, reqOfBlock B y.2.2.2.2) ≤ T) →
      loopMeter E (stepBlockRegion E).plan.cost k y ≤
        13 * ((List.range k).map fun d =>
            Coordinates.read y.2.2.2.2.2.2.1.1 (y.1.1 + d)).sum +
          k * (T + 24) + 1 := by
    intro k
    induction k with
    | zero => intro y _ _; simp [loopMeter]
    | succ k ih =>
      intro y hk hy
      have hlt : y.1.1 < y.1.2 := by omega
      unfold loopMeter
      rw [if_pos hlt]
      have hstep_B : (stepBlock E y).1.1 = y.1.1 + 1 := by
        unfold stepBlock; dsimp only; split_ifs <;> rfl
      have hstep_K : (stepBlock E y).1.2 = y.1.2 := by
        unfold stepBlock; dsimp only; split_ifs <;> rfl
      have hstep_s : (stepBlock E y).2.1 = y.2.1 := by
        unfold stepBlock; dsimp only; split_ifs; exact E.keeps _; rfl
      have hstep_st : (stepBlock E y).2.2.2.2 = y.2.2.2.2 := by
        unfold stepBlock; dsimp only; split_ifs <;> rfl
      have hrec := ih (stepBlock E y) (by omega) (fun B h1 h2 h3 => by
        rw [hstep_s, hstep_st]
        rw [hstep_st] at h3
        exact hy B (by omega) (hstep_K ▸ h2) h3)
      rw [hstep_B, hstep_st] at hrec
      have hsum : ((List.range (k + 1)).map fun d =>
          Coordinates.read y.2.2.2.2.2.2.1.1 (y.1.1 + d)).sum =
          Coordinates.read y.2.2.2.2.2.2.1.1 y.1.1 +
          ((List.range k).map fun d =>
            Coordinates.read y.2.2.2.2.2.2.1.1 (y.1.1 + 1 + d)).sum := by
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        simp only [Nat.add_zero]
        congr 1
        refine congrArg List.sum (List.map_congr_left fun d _ => ?_)
        dsimp only [Function.comp]
        have : y.1.1 + (d + 1) = y.1.1 + 1 + d := by omega
        rw [this]
      have hmul : (k + 1) * (T + 24) = k * (T + 24) + (T + 24) := by ring
      rw [hsum, Nat.mul_add, hmul, stepBlockRegion_cost]
      split_ifs with hpos
      · have hE := hy y.1.1 le_rfl hlt hpos
        omega
      · omega
  exact aux (x.1.2 - x.1.1) x rfl hT

theorem evalF0Region_cost {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S)
    (T : ℕ) (s : S) (inp : Input)
    (hJ : inp.2.1.2.1.2.2.length = inp.1.1.2.2.1)
    (hsum : ((List.range inp.1.1.2.2.2).map fun B => Coordinates.read inp.2.2.2.2.2.1 B).sum =
      inp.1.1.2.2.1)
    (hT : ∀ B < inp.1.1.2.2.2, 0 < Coordinates.read inp.2.2.2.2.2.1 B →
      E.region.plan.cost (s, reqOfBlock B (makeStaticC2 inp (powTable (computeZ inp)) (computeZ inp))) ≤ T) :
    let m := inp.1.1.2.1
    let J := inp.1.1.2.2.1
    let K := inp.1.1.2.2.2
    (evalF0Region E).plan.cost (s, inp) ≤
      30 * m + 27 * J + 39 * K + 9 * Nat.log2 (computeZ inp) + K * T + 100 := by
  intro m J K
  have hp := prepC1Region_cost inp hJ
  have hl := loopCost_le E T ((prepC1 inp).1.1, s, (prepC1 inp).1.2) (fun B _ hB hpos => by
    exact hT B hB hpos)
  change 1 + prepC1Region.plan.cost inp + 1 +
    loopCost E (stepBlockRegion E).plan.cost ((prepC1 inp).1.1, s, (prepC1 inp).1.2) + 1 +
    finishC3Region.plan.cost _ + 1 ≤ _
  rw [finishC3Region_cost]
  have hm_eq : (prepC1 inp).2.1.1 = m := rfl
  have hK_eq : (prepC1 inp).2.1.2.1 = K := rfl
  have hsub : (prepC1 inp).1.1.2 - (prepC1 inp).1.1.1 = K := by simp [prepC1, K]
  have hsum' : ((List.range ((prepC1 inp).1.1.2 - (prepC1 inp).1.1.1)).map fun d =>
      Coordinates.read ((prepC1 inp).1.1, s, (prepC1 inp).1.2).2.2.2.2.2.2.1.1
        (((prepC1 inp).1.1, s, (prepC1 inp).1.2).1.1 + d)).sum = J := by
    rw [hsub]
    simpa [prepC1, makeStaticC2, K, J] using hsum
  have hKmul : K * (T + 24) = K * T + 24 * K := by ring
  rw [hsum', hsub, hKmul] at hl
  dsimp only at hm_eq hK_eq ⊢
  rw [hm_eq, hK_eq]
  omega

end BlockFlow.Word.Setup.EvalF0


