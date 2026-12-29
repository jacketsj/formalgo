import Formalgo.Algorithms.Flow.LLMUnchecked.ExactMinCost.Helpers
import BlockFlow.MaxFlow.Public.Allocation
import BlockFlow.MaxFlow.Public.Trials
import BlockFlow.Word.Program.SolverRegion
import MachineKit.VerifiedGuardedBody

set_option linter.all false

/-! # Assembled Compiled `VerifiedRegion` for Exact Integral Minimum-Cost Flow

LLM-generated; not checked by a human.

Composes:
- Stage 0 (`O(n)`): demand-balance check (`∑ dem = 0`) and `n = 0` / `m = 0` shortcuts,
- Stage 1 (`O((n + m) polylog(n + m + U))`): one call to
  `BlockFlow.MaxFlow.Public.Setup.allocation (a + 3)` on `d.feasNetwork`,
- Stage 2 (`O((n + m) polylog(n + m + U))`): `GuardedCountdown.verified` running `d.boostRounds`
  boosting rounds, each calling `minCostDualSolverRegion (a + 3)`, `dyadicSnapRegion`,
  `BlockFlow.MaxFlow.GridWords.Integral`, and `updateBoostRegion`,
- Stage 3 (`O(n + m)`): unconditional exact integer feasibility & duality-gap (`< 1`) verification
  via `verifyExactRegion`.

Exports `exactMinCostSolver (a : ℕ)` for `ExactMinCost/Proof.lean`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option linter.style.longLine false

namespace Formalgo.Algorithms.Flow.LLMUnchecked.ExactMinCost

open Engine Engine.Coordinates Engine.Library Engine.FixedGrid
open MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.MaxFlow.Public
open BlockFlow.MaxFlow.GridWords
open BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.BinaryRounding.Words
open BlockFlow.Word.Program

/-! ## 1. Reusable `VerifiedRegion` Building Blocks -/

private theorem fill_cost {A B : Type} [Inhabited B] (n : A → ℕ) (f : A → ℕ → B) (x : A) :
    (Algorithm.fillRows n f).cost x ≤ 3 * n x + 4 := by
  change (n x + 1) + (2 * n x + 3) ≤ _; omega

private theorem fold_cost {A S : Type} (n : A → ℕ) (step : A → S → ℕ → S) (z : A × S) :
    (Algorithm.rangeCalls n step (Algorithm.act _)).cost z ≤ 4 * n z.1 + 3 := by
  have h := Algorithm.rangeCalls_cost_le n step (Algorithm.act _) (fun _ _ => 1) (fun _ => le_rfl) z
  simp only [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul, Nat.cast_id] at h
  omega

/-- Exact binary-rounding `VerifiedRegion` from `BlockFlow.MaxFlow.GridWords.Integral`. -/
noncomputable def intRoundRegion : VerifiedRegion Integral.output :=
  VerifiedRegion.ofBound Integral.plan Integral.code Integral.work Integral.plan_cost

/-- Slice `len` entries from `xs` starting at `off`, retaining `xs`. -/
def sliceList (z : List ℕ × ℕ × ℕ) : List ℕ :=
  (List.range z.2.2).map (fun i => z.1.getD (z.2.1 + i) 0)

private def sliceWork (z : List ℕ × ℕ × ℕ) : ℕ := 3 * z.2.2 + 4
private instance : Growth sliceWork := by unfold sliceWork; infer_instance

noncomputable def sliceListKeepRegion :
    VerifiedRegion (fun z : List ℕ × ℕ × ℕ => (z, sliceList z)) :=
  verified_bounded(Algorithm.fillRows (fun z : List ℕ × ℕ × ℕ => z.2.2)
      (fun z i => z.1.getD (z.2.1 + i) 0),
    sliceWork, fill_cost (fun z : List ℕ × ℕ × ℕ => z.2.2) (fun z i => z.1.getD (z.2.1 + i) 0))

theorem sliceListKeepRegion_cost (z : List ℕ × ℕ × ℕ) :
    sliceListKeepRegion.plan.cost z ≤ 3 * z.2.2 + 4 := le_rfl

private noncomputable def cloneExactRegion :
    VerifiedRegion (fun x : ExactData => (x, x)) :=
  VerifiedRegion.ofBound (ClonePlan.plan ExactData)
    (compile_moving_region((ClonePlan.plan ExactData).kernel))
    (ClonePlan.work (A := ExactData)) (fun _ => le_rfl)

private noncomputable def cloneStaticRegion :
    VerifiedRegion (fun x : ArcRowsWords.Input × List Parts => (x, x)) :=
  VerifiedRegion.ofBound (ClonePlan.plan (ArcRowsWords.Input × List Parts))
    (compile_moving_region((ClonePlan.plan (ArcRowsWords.Input × List Parts)).kernel))
    (ClonePlan.work (A := ArcRowsWords.Input × List Parts)) (fun _ => le_rfl)

private noncomputable def cloneSubInRegion :
    VerifiedRegion (fun x : ExactData × List ℕ × List (ℕ × ℕ) => (x, x)) :=
  VerifiedRegion.ofBound (ClonePlan.plan (ExactData × List ℕ × List (ℕ × ℕ)))
    (compile_moving_region((ClonePlan.plan (ExactData × List ℕ × List (ℕ × ℕ))).kernel))
    (ClonePlan.work (A := ExactData × List ℕ × List (ℕ × ℕ))) (fun _ => le_rfl)

/-! ## 2. Stage 0: Demand Sum & Positive Demand Sum (`O(n)`) -/

private def demScanStep (x : ExactData) (acc : (ℕ × ℕ) × (ℕ × ℕ)) (v : ℕ) :
    (ℕ × ℕ) × (ℕ × ℕ) :=
  let d := (edDems x).getD v (0, 0)
  let dn := sNorm d
  ((acc.1.1 + d.1, acc.1.2 + d.2),
   (acc.2.1 + dn.1, if dn.1 = 0 ∧ dn.2 = 0 then acc.2.2 else 0))

def demScan (x : ExactData) : (ℕ × ℕ) × (ℕ × ℕ) :=
  (List.range (edN x)).foldl (demScanStep x) ((0, 0), (0, 1))

private def demScanWork (z : ExactData × ((ℕ × ℕ) × (ℕ × ℕ))) : ℕ := 4 * edN z.1 + 3
private instance : Growth demScanWork := by unfold demScanWork edN; infer_instance

private noncomputable def demScanFoldReg :
    VerifiedRegion (fun z : ExactData × ((ℕ × ℕ) × (ℕ × ℕ)) =>
      (z.1, (List.range (edN z.1)).foldl (demScanStep z.1) z.2)) :=
  verified_bounded(Algorithm.rangeCalls edN demScanStep (Algorithm.act _),
    demScanWork, fold_cost edN demScanStep)

noncomputable def demScanKeepRegion :
    VerifiedRegion (fun x : ExactData => (x, demScan x)) :=
  ((verified_moving_action (fun x : ExactData => (x, ((0, 0), (0, 1)))))
    |>.thenDo demScanFoldReg).congr (fun _ => rfl)

theorem demScanKeepRegion_cost (x : ExactData) :
    demScanKeepRegion.plan.cost x ≤ 4 * edN x + 4 := by
  dsimp only [demScanKeepRegion, demScanFoldReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]
  change 1 + (4 * edN x + 3) ≤ _; omega

theorem demScan_spec (d : ExactMCData) (mfT subT : ℕ) :
    let r := demScan (exactDataOf d mfT subT)
    ((r.1.1 : ℤ) - (r.1.2 : ℤ) = ∑ v : Fin d.n, d.dem v) ∧
    (r.2.1 = d.posDemSum) ∧
    (r.2.2 = 1 ↔ ∀ v : Fin d.n, d.dem v = 0) := by
  set x := exactDataOf d mfT subT
  have hn : edN x = d.n := (exactDataOf_params d mfT subT).1
  let demAt : ℕ → ℤ := fun i => if hi : i < d.n then d.dem ⟨i, hi⟩ else 0
  suffices h : ∀ k (hk : k ≤ d.n),
      let r := (List.range k).foldl (demScanStep x) ((0, 0), (0, 1))
      ((r.1.1 : ℤ) - (r.1.2 : ℤ) = ∑ i ∈ Finset.range k, demAt i) ∧
      (r.2.1 = ∑ i ∈ Finset.range k, (demAt i).toNat) ∧
      (r.2.2 = 1 ↔ ∀ i (hi : i < k), d.dem ⟨i, by omega⟩ = 0) by
    have hfin := h d.n le_rfl
    unfold demScan
    rw [hn]
    refine ⟨?_, ?_, ?_⟩
    · rw [hfin.1, ← Fin.sum_univ_eq_sum_range demAt d.n]
      exact Finset.sum_congr rfl fun v _ => by simp [demAt, v.isLt]
    · rw [hfin.2.1]
      unfold ExactMCData.posDemSum
      rw [← Fin.sum_univ_eq_sum_range (fun i => (demAt i).toNat) d.n]
      exact Finset.sum_congr rfl fun v _ => by simp [demAt, v.isLt]
    · rw [hfin.2.2]
      exact ⟨fun hv v => hv v.val v.isLt, fun hv i hi => hv ⟨i, hi⟩⟩
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set acc := (List.range k).foldl (demScanStep x) ((0, 0), (0, 1))
    change (((acc.1.1 + ((edDems x).getD k (0, 0)).1 : ℕ) : ℤ) -
        ((acc.1.2 + ((edDems x).getD k (0, 0)).2 : ℕ) : ℤ) = ∑ i ∈ Finset.range (k + 1), demAt i) ∧
      (acc.2.1 + (sNorm ((edDems x).getD k (0, 0))).1 = ∑ i ∈ Finset.range (k + 1), (demAt i).toNat) ∧
      ((if (sNorm ((edDems x).getD k (0, 0))).1 = 0 ∧ (sNorm ((edDems x).getD k (0, 0))).2 = 0
          then acc.2.2 else 0) = 1 ↔ ∀ i (hi : i < k + 1), d.dem ⟨i, by omega⟩ = 0)
    have hdem : sVal ((edDems x).getD k (0, 0)) = d.dem ⟨k, by omega⟩ :=
      exactDataOf_dem d mfT subT ⟨k, by omega⟩
    have hdemAt : demAt k = d.dem ⟨k, by omega⟩ := by simp [demAt, show k < d.n by omega]
    have hnorm : sNorm ((edDems x).getD k (0, 0)) = integerParts (d.dem ⟨k, by omega⟩) :=
      sNorm_eq_integerParts _ _ hdem
    have hdn1 : (sNorm ((edDems x).getD k (0, 0))).1 = (d.dem ⟨k, by omega⟩).toNat := by
      rw [hnorm]; unfold integerParts; split_ifs with h0
      · rfl
      · exact (Int.toNat_of_nonpos (by omega)).symm
    have hdn0 : (sNorm ((edDems x).getD k (0, 0))).1 = 0 ∧
        (sNorm ((edDems x).getD k (0, 0))).2 = 0 ↔ d.dem ⟨k, by omega⟩ = 0 := by
      have hv := sVal_sNorm ((edDems x).getD k (0, 0))
      rw [hdem] at hv
      have hdisj : (sNorm ((edDems x).getD k (0, 0))).1 = 0 ∨
          (sNorm ((edDems x).getD k (0, 0))).2 = 0 := by
        unfold sNorm; split_ifs <;> simp
      unfold sVal at hv; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ, hdemAt]; unfold sVal at hdem; push_cast; omega
    · rw [Finset.sum_range_succ, hdemAt, h2, hdn1]
    · split_ifs with hz
      · rw [h3]
        constructor
        · intro hall i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hall i hlt
          · exact hdn0.mp hz
        · intro hall i hi; exact hall i (Nat.lt_succ_of_lt hi)
      · constructor
        · intro h0; cases h0
        · intro hall; exfalso; exact hz (hdn0.mpr (hall k (Nat.lt_succ_self k)))

/-! ## 3. Stage 1: Exact Feasibility Max-Flow & Initial `(f₀, P₀)` -/

noncomputable def stage1Fn (s : Setup) (z : ExactData × List ℕ × ℕ) :
    ℕ × List ℕ × List (ℕ × ℕ) :=
  let x := z.1
  let tape := z.2.1
  let posDem := z.2.2
  let mfTape := sliceList (tape, 0, edMfTapeLen x)
  let mfGraph := buildFeasGraph x
  let mfOut := s.run (mfGraph, mfTape)
  let stCode := if mfOut.1 = 0 then 0 else if mfOut.2.1 < posDem then 1 else 2
  let f0 := (List.range (edMStar x)).map (fun i => if i < edM x then mfOut.2.2.1.getD i 0 else 0)
  let P0 := (List.range (edNStar x)).map (fun _ => (0, 0))
  (stCode, f0, P0)

private def f0Entry (z : ExactData × List ℕ) (i : ℕ) : ℕ :=
  if i < edM z.1 then z.2.getD i 0 else 0

private def f0Work (z : ExactData × List ℕ) : ℕ := 3 * edMStar z.1 + 4
private instance : Growth f0Work := by unfold f0Work edMStar edM edN; infer_instance

private noncomputable def f0FillReg :
    VerifiedRegion (fun z : ExactData × List ℕ =>
      (z, (List.range (edMStar z.1)).map (f0Entry z))) :=
  verified_bounded(Algorithm.fillRows (fun z : ExactData × List ℕ => edMStar z.1) f0Entry,
    f0Work, fill_cost (fun z : ExactData × List ℕ => edMStar z.1) f0Entry)

private def p0Work (x : ExactData) : ℕ := 3 * edNStar x + 4
private instance : Growth p0Work := by unfold p0Work edNStar edN; infer_instance

private noncomputable def p0FillReg :
    VerifiedRegion (fun x : ExactData => (x, (List.range (edNStar x)).map (fun _ => (0, 0)))) :=
  verified_bounded(Algorithm.fillRows edNStar (fun _ _ => (0, 0)),
    p0Work, fill_cost edNStar (fun _ _ => (0, 0)))

noncomputable def stage1KeepRegion (s : Setup) :
    VerifiedRegion (fun z : ExactData × List ℕ × ℕ =>
      (z.1, z.2.1, stage1Fn s z)) :=
  let step1 := verified_moving_action
    (fun z : ExactData × List ℕ × ℕ => (z.1, (z.2.1, z.2.2)))
  let step2 := cloneExactRegion.first (List ℕ × ℕ)
  let step3 := verified_moving_action
    (fun z : (ExactData × ExactData) × (List ℕ × ℕ) =>
      ((z.2.1, 0, edMfTapeLen z.1.1), (z.1.1, z.1.2, z.2.2)))
  let step4 := sliceListKeepRegion.first (ExactData × ExactData × ℕ)
  let step5 := verified_moving_action
    (fun z : ((List ℕ × ℕ × ℕ) × List ℕ) × (ExactData × ExactData × ℕ) =>
      (z.2.1, (z.1.2, z.2.2.1, z.1.1.1, z.2.2.2)))
  let step6 := buildFeasGraphRegion.first (List ℕ × ExactData × List ℕ × ℕ)
  let step7 := verified_moving_action
    (fun z : BlockFlow.MaxFlow.Check.Graph × (List ℕ × ExactData × List ℕ × ℕ) =>
      ((z.1, z.2.1), (z.2.2.1, z.2.2.2.1, z.2.2.2.2)))
  let step8 := s.region.first (ExactData × List ℕ × ℕ)
  let step9 := verified_moving_action
    (fun z : (ℕ × ℕ × List ℕ × List ℕ) × (ExactData × List ℕ × ℕ) =>
      ((z.2.1, z.1.2.2.1),
       (if z.1.1 = 0 then 0 else if z.1.2.1 < z.2.2.2 then 1 else 2, z.2.2.1)))
  let step10 := f0FillReg.first (ℕ × List ℕ)
  let step11 := verified_moving_action
    (fun z : ((ExactData × List ℕ) × List ℕ) × (ℕ × List ℕ) =>
      (z.1.1.1, (z.2.2, z.2.1, z.1.2)))
  let step12 := p0FillReg.first (List ℕ × ℕ × List ℕ)
  let step13 := verified_moving_action
    (fun z : (ExactData × List (ℕ × ℕ)) × (List ℕ × ℕ × List ℕ) =>
      (z.1.1, z.2.1, (z.2.2.1, z.2.2.2, z.1.2)))
  (step1.thenDo step2 |>.thenDo step3 |>.thenDo step4 |>.thenDo step5 |>.thenDo step6
    |>.thenDo step7 |>.thenDo step8 |>.thenDo step9 |>.thenDo step10
    |>.thenDo step11 |>.thenDo step12 |>.thenDo step13).congr (fun _ => rfl)

theorem stage1KeepRegion_cost (s : Setup) (z : ExactData × List ℕ × ℕ) :
    (stage1KeepRegion s).plan.cost z ≤
      ClonePlan.work z.1 + (3 * edMfTapeLen z.1 + 4) + (3 * edMStar z.1 + 5) +
      s.region.plan.cost (buildFeasGraph z.1, sliceList (z.2.1, 0, edMfTapeLen z.1)) +
      3 * edMStar z.1 + 3 * edNStar z.1 + 20 := by
  dsimp only [stage1KeepRegion, cloneExactRegion, f0FillReg, p0FillReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have h2 := sliceListKeepRegion_cost (z.2.1, 0, edMfTapeLen z.1)
  have h3 := buildFeasGraphRegion_cost z.1
  dsimp only at h2
  change ((((((((((((1 + ClonePlan.work z.1) + 1) +
    sliceListKeepRegion.plan.cost (z.2.1, 0, edMfTapeLen z.1)) + 1) +
    buildFeasGraphRegion.plan.cost z.1) + 1) +
    s.region.plan.cost (buildFeasGraph z.1, sliceList (z.2.1, 0, edMfTapeLen z.1))) + 1) +
    (3 * edMStar z.1 + 4)) + 1) + (3 * edNStar z.1 + 4)) + 1) ≤ _
  omega

/-! ## 4. Stage 2: Guarded Boosting Loop (`GuardedCountdown.verified`) -/

abbrev BoostState :=
  ExactData × (ArcRowsWords.Input × List Parts) × List ℕ × (ℕ × ℕ × List ℕ × List (ℕ × ℕ))

def boostFlag (st : BoostState) : ℕ :=
  if st.2.2.2.1 = 0 then 1 else 0

def boostStep (mcRun : List ℕ × List ℕ → Output) (st : BoostState) : BoostState :=
  let x := st.1
  let env := st.2.1
  let tape := st.2.2.1
  let okFlag := st.2.2.2.1
  let tapePos := st.2.2.2.2.1
  let fCur := st.2.2.2.2.2.1
  let PCur := st.2.2.2.2.2.2
  let rawSub := buildSubRaw (x, fCur, PCur)
  let subTape := sliceList (tape, tapePos, edSubTapeLen x)
  let y := mcRun (rawSub, subTape)
  let okNext := if okFlag = 1 ∧ y.1 = 1 ∧ 0 < y.2.1 then 1 else 0
  let yDSafe := if 0 < y.2.1 then y.2.1 else 1
  let snapParts := dyadicSnapOut (x, yDSafe, y.2.2.1)
  let fCand := Integral.output ((edRoundBits x, edMStar x), env.1, env.2, snapParts)
  let upd := updateBoostOut (x, (fCur, PCur), (yDSafe, y.2.2.2, fCand))
  (x, env, tape, (okNext, tapePos + edSubTapeLen x, upd.1, upd.2))

noncomputable def boostStepRegion {mcRun : List ℕ × List ℕ → Output}
    (mcReg : VerifiedRegion mcRun) : VerifiedRegion (boostStep mcRun) :=
  let s1 := verified_moving_action (fun st : BoostState =>
    ((st.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2), (st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1)))
  let s2 := cloneSubInRegion.first
    ((ArcRowsWords.Input × List Parts) × List ℕ × ℕ × ℕ)
  let s3 := verified_moving_action
    (fun z : ((ExactData × List ℕ × List (ℕ × ℕ)) × (ExactData × List ℕ × List (ℕ × ℕ))) ×
        ((ArcRowsWords.Input × List Parts) × List ℕ × ℕ × ℕ) =>
      (z.1.1, (z.1.2, z.2)))
  let s4 := buildSubRawRegion.first
    ((ExactData × List ℕ × List (ℕ × ℕ)) × (ArcRowsWords.Input × List Parts) × List ℕ × ℕ × ℕ)
  let s5 := verified_moving_action
    (fun z : List ℕ × ((ExactData × List ℕ × List (ℕ × ℕ)) ×
        (ArcRowsWords.Input × List Parts) × List ℕ × ℕ × ℕ) =>
      ((z.2.2.2.1, z.2.2.2.2.2, edSubTapeLen z.2.1.1),
       (z.1, z.2.1, z.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2)))
  let s6 := sliceListKeepRegion.first
    (List ℕ × (ExactData × List ℕ × List (ℕ × ℕ)) × (ArcRowsWords.Input × List Parts) × ℕ × ℕ)
  let s7 := verified_moving_action
    (fun z : ((List ℕ × ℕ × ℕ) × List ℕ) ×
        (List ℕ × (ExactData × List ℕ × List (ℕ × ℕ)) × (ArcRowsWords.Input × List Parts) × ℕ × ℕ) =>
      ((z.2.1, z.1.2), (z.2.2.1, z.2.2.2.1, z.1.1.1, z.2.2.2.2.1, z.2.2.2.2.2)))
  let s8 := mcReg.first
    ((ExactData × List ℕ × List (ℕ × ℕ)) × (ArcRowsWords.Input × List Parts) × List ℕ × ℕ × ℕ)
  let s9 := verified_moving_action
    (fun z : Output × ((ExactData × List ℕ × List (ℕ × ℕ)) ×
        (ArcRowsWords.Input × List Parts) × List ℕ × ℕ × ℕ) =>
      (z.2.1.1, (z.1, z.2.1.2.1, z.2.1.2.2, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2)))
  let s10 := cloneExactRegion.first
    (Output × List ℕ × List (ℕ × ℕ) × (ArcRowsWords.Input × List Parts) × List ℕ × ℕ × ℕ)
  let s11 := verified_moving_action
    (fun z : (ExactData × ExactData) ×
        (Output × List ℕ × List (ℕ × ℕ) × (ArcRowsWords.Input × List Parts) × List ℕ × ℕ × ℕ) =>
      let y := z.2.1
      let yDSafe := if 0 < y.2.1 then y.2.1 else 1
      let okNext := if z.2.2.2.2.2.2.1 = 1 ∧ y.1 = 1 ∧ 0 < y.2.1 then 1 else 0
      ((z.1.1, yDSafe, y.2.2.1),
       (z.1.2, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1,
        okNext, z.2.2.2.2.2.2.2, yDSafe, y.2.2.2)))
  let s12 := dyadicSnapRegion.first
    (ExactData × List ℕ × List (ℕ × ℕ) × (ArcRowsWords.Input × List Parts) ×
     List ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ))
  let s13 := verified_moving_action
    (fun z : List Parts × (ExactData × List ℕ × List (ℕ × ℕ) ×
        (ArcRowsWords.Input × List Parts) × List ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) =>
      (z.2.2.2.2.1,
       (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.2.1,
        z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2.2)))
  let s14 := cloneStaticRegion.first
    (List Parts × ExactData × List ℕ × List (ℕ × ℕ) × List ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ))
  let s15 := verified_moving_action
    (fun z : ((ArcRowsWords.Input × List Parts) × (ArcRowsWords.Input × List Parts)) ×
        (List Parts × ExactData × List ℕ × List (ℕ × ℕ) × List ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) =>
      (((edRoundBits z.2.2.1, edMStar z.2.2.1), z.1.1.1, z.1.1.2, z.2.1),
       (z.2.2.1, z.1.2, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1,
        z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2.2)))
  let s16 := intRoundRegion.first
    (ExactData × (ArcRowsWords.Input × List Parts) × List ℕ × List (ℕ × ℕ) ×
     List ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ))
  let s17 := verified_moving_action
    (fun z : List ℕ × (ExactData × (ArcRowsWords.Input × List Parts) × List ℕ × List (ℕ × ℕ) ×
        List ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) =>
      (z.2.1, (z.1, z.2.2)))
  let s18 := cloneExactRegion.first
    (List ℕ × (ArcRowsWords.Input × List Parts) × List ℕ × List (ℕ × ℕ) ×
     List ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ))
  let s19 := verified_moving_action
    (fun z : (ExactData × ExactData) ×
        (List ℕ × (ArcRowsWords.Input × List Parts) × List ℕ × List (ℕ × ℕ) ×
         List ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) =>
      ((z.1.1, (z.2.2.2.1, z.2.2.2.2.1), (z.2.2.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2.2, z.2.1)),
       (z.1.2, z.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.1)))
  let s20 := updateBoostRegion.first
    (ExactData × (ArcRowsWords.Input × List Parts) × List ℕ × ℕ × ℕ)
  let s21 := verified_moving_action
    (fun z : (List ℕ × List (ℕ × ℕ)) ×
        (ExactData × (ArcRowsWords.Input × List Parts) × List ℕ × ℕ × ℕ) =>
      (z.2.1, z.2.2.1, z.2.2.2.1,
       (z.2.2.2.2.1, z.2.2.2.2.2 + edSubTapeLen z.2.1, z.1.1, z.1.2)))
  (s1.thenDo s2 |>.thenDo s3 |>.thenDo s4 |>.thenDo s5 |>.thenDo s6 |>.thenDo s7
    |>.thenDo s8 |>.thenDo s9 |>.thenDo s10 |>.thenDo s11 |>.thenDo s12 |>.thenDo s13
    |>.thenDo s14 |>.thenDo s15 |>.thenDo s16 |>.thenDo s17 |>.thenDo s18 |>.thenDo s19
    |>.thenDo s20 |>.thenDo s21).congr (fun _ => rfl)

theorem boostStepRegion_cost {mcRun : List ℕ × List ℕ → Output}
    (mcReg : VerifiedRegion mcRun) (st : BoostState) :
    let x := st.1
    let env := st.2.1
    let tape := st.2.2.1
    let tapePos := st.2.2.2.2.1
    let fCur := st.2.2.2.2.2.1
    let PCur := st.2.2.2.2.2.2
    let rawSub := buildSubRaw (x, fCur, PCur)
    let subTape := sliceList (tape, tapePos, edSubTapeLen x)
    let y := mcRun (rawSub, subTape)
    let yDSafe := if 0 < y.2.1 then y.2.1 else 1
    let snapParts := dyadicSnapOut (x, yDSafe, y.2.2.1)
    (boostStepRegion mcReg).plan.cost st ≤
      ClonePlan.work (x, fCur, PCur) + 2 * ClonePlan.work x + ClonePlan.work env +
      (11 * edMStar x + 111 * edM x + 144 * edN x + 3 * edNStar x + 3 * edSubTapeLen x + 230) +
      mcReg.plan.cost (rawSub, subTape) +
      Integral.work ((edRoundBits x, edMStar x), env.1, env.2, snapParts) := by
  dsimp only [boostStepRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set x := st.1
  set env := st.2.1
  set tape := st.2.2.1
  set tapePos := st.2.2.2.2.1
  set fCur := st.2.2.2.2.2.1
  set PCur := st.2.2.2.2.2.2
  set rawSub := buildSubRaw (x, fCur, PCur)
  set subTape := sliceList (tape, tapePos, edSubTapeLen x)
  set y := mcRun (rawSub, subTape)
  set yDSafe := if 0 < y.2.1 then y.2.1 else 1
  set snapParts := dyadicSnapOut (x, yDSafe, y.2.2.1)
  have h1 := buildSubRawRegion_cost (x, fCur, PCur)
  have h2 := sliceListKeepRegion_cost (tape, tapePos, edSubTapeLen x)
  have h3 := dyadicSnapRegion_cost (x, yDSafe, y.2.2.1)
  have h4 := updateBoostRegion_cost (x, (fCur, PCur), (yDSafe, y.2.2.2,
    Integral.output ((edRoundBits x, edMStar x), env.1, env.2, snapParts)))
  dsimp only at h1 h2 h3 h4
  have h5 : intRoundRegion.plan.cost ((edRoundBits x, edMStar x), env.1, env.2, snapParts) ≤
      Integral.work ((edRoundBits x, edMStar x), env.1, env.2, snapParts) := le_rfl
  dsimp only [cloneSubInRegion, cloneExactRegion, cloneStaticRegion]
  change ((((((((((((((((((((1 + ClonePlan.work (x, fCur, PCur)) + 1) +
    buildSubRawRegion.plan.cost (x, fCur, PCur)) + 1) +
    sliceListKeepRegion.plan.cost (tape, tapePos, edSubTapeLen x)) + 1) +
    mcReg.plan.cost (rawSub, subTape)) + 1) +
    ClonePlan.work x) + 1) +
    dyadicSnapRegion.plan.cost (x, yDSafe, y.2.2.1)) + 1) +
    ClonePlan.work env) + 1) +
    intRoundRegion.plan.cost ((edRoundBits x, edMStar x), env.1, env.2, snapParts)) + 1) +
    ClonePlan.work x) + 1) +
    updateBoostRegion.plan.cost (x, (fCur, PCur), (yDSafe, y.2.2.2,
      Integral.output ((edRoundBits x, edMStar x), env.1, env.2, snapParts)))) + 1) ≤ _
  omega

private def boostCopyFee (x : GuardedCountdown.Frame BoostState) : ℕ :=
  ClonePlan.work x.2 + 1
private instance : Growth boostCopyFee := by
  letI : Growth (fun x : GuardedCountdown.Frame BoostState => ClonePlan.work x.2) :=
    Growth.snd (ClonePlan.work (A := BoostState))
  unfold boostCopyFee; infer_instance

set_option maxHeartbeats 4000000 in
-- GuardedCountdown copy kernel on nested BoostState requires > 200k heartbeats to elaborate
private noncomputable def boostCopyRegion :
    VerifiedRegion (fun x : GuardedCountdown.Frame BoostState => (x.2, x)) :=
  VerifiedRegion.ofBound GuardedCountdown.prepare
    (compile_moving_region((GuardedCountdown.prepare (A := BoostState)).kernel))
    boostCopyFee (fun _ => le_rfl)

set_option maxHeartbeats 4000000 in
-- GuardedCountdown metric kernel on nested BoostState requires > 200k heartbeats to elaborate
private noncomputable def boostMeasureRegion :
    VerifiedRegion (fun x : BoostState => (x, RawMetricPlan.measure x)) :=
  VerifiedRegion.ofBound (RawMetricPlan.plan BoostState)
    (compile_invariant_region(InvariantProgram.infer (RawMetricPlan.plan BoostState).kernel))
    RawMetricPlan.work (fun _ => le_rfl)

private noncomputable def boostChooseRegion :
    VerifiedRegion (GuardedCountdown.finish (A := BoostState)) :=
  verified_moving_action(GuardedCountdown.finish (A := BoostState))

private noncomputable def boostGuardProbe :
    CheckedProbe (Countdown.more (GuardedCountdown.remaining (A := BoostState))
      (GuardedCountdown.flag boostFlag)) := by
  have h : Countdown.more (GuardedCountdown.remaining (A := BoostState))
      (GuardedCountdown.flag boostFlag) =
      fun x : GuardedCountdown.Frame BoostState =>
        0 < x.1.1 ∧ (if x.1.2.2 = 0 then (if x.2.2.2.2.1 = 0 then 1 else 0) else 1) = 0 := by
    funext x; rfl
  rw [h]
  exact compile_checked_probe
    (fun x : GuardedCountdown.Frame BoostState =>
      0 < x.1.1 ∧ (if x.1.2.2 = 0 then (if x.2.2.2.2.1 = 0 then 1 else 0) else 1) = 0)

noncomputable def boostLoopRegion {mcRun : List ℕ × List ℕ → Output}
    (mcReg : VerifiedRegion mcRun) :
    VerifiedRegion (GuardedCountdown.output (boostStep mcRun) boostFlag) :=
  GuardedCountdown.verified (boostStep mcRun) boostFlag
    (GuardedCountdown.verifiedBody (boostStep mcRun) (boostStepRegion mcReg)
      boostCopyRegion boostMeasureRegion boostChooseRegion)
    boostGuardProbe

def boostExtraCap (x : ExactData) (tape : List ℕ) : ℕ :=
  100 * (edNStar x + edMStar x + edQp x * edMbig x + edMbig x +
    tape.length + (edBoostT x + 1) * edSubTapeLen x + 10) + 100

def stage23Fn (mcRun : List ℕ × List ℕ → Output)
    (z : ExactData × List ℕ × List ℕ × List (ℕ × ℕ)) : ExactOut :=
  let x := z.1
  let tape := z.2.1
  let f0 := z.2.2.1
  let P0 := z.2.2.2
  let env := buildStaticStar x
  let st0 : BoostState := (x, env, tape, (1, edMfTapeLen x, f0, P0))
  let stats := RawMetricPlan.measure st0
  let cap := max stats.1 stats.2 + boostExtraCap x tape
  let res := GuardedCountdown.output (boostStep mcRun) boostFlag ((edBoostT x, cap, 0), st0)
  let xF := res.2.1
  let okF := res.2.2.2.2.1
  let fF := res.2.2.2.2.2.2.1
  let PF := res.2.2.2.2.2.2.2
  let ver := verifyExactOut (xF, fF, PF)
  let ok := if res.1.2.2 = 0 ∧ okF = 1 ∧ ver.1 = 1 then 1 else 0
  (ok, ok, ver.2.2)

noncomputable def stage23Region {mcRun : List ℕ × List ℕ → Output}
    (mcReg : VerifiedRegion mcRun) : VerifiedRegion (stage23Fn mcRun) :=
  let s1 := verified_moving_action
    (fun z : ExactData × List ℕ × List ℕ × List (ℕ × ℕ) => (z.1, z.2))
  let s2 := cloneExactRegion.first (List ℕ × List ℕ × List (ℕ × ℕ))
  let s3 := verified_moving_action
    (fun z : (ExactData × ExactData) × (List ℕ × List ℕ × List (ℕ × ℕ)) => (z.1.1, (z.1.2, z.2)))
  let s4 := buildStaticStarRegion.first (ExactData × List ℕ × List ℕ × List (ℕ × ℕ))
  let s5 := verified_moving_action
    (fun z : (ArcRowsWords.Input × List Parts) × (ExactData × List ℕ × List ℕ × List (ℕ × ℕ)) =>
      ((z.2.1, z.1, z.2.2.1, (1, edMfTapeLen z.2.1, z.2.2.2.1, z.2.2.2.2)) : BoostState))
  let s6 := boostMeasureRegion
  let s7 := verified_moving_action
    (fun z : BoostState × RawMetricPlan.Stats =>
      (((edBoostT z.1.1, max z.2.1 z.2.2 + boostExtraCap z.1.1 z.1.2.2.1, 0), z.1) :
        GuardedCountdown.Frame BoostState))
  let s8 := boostLoopRegion mcReg
  let s9 := verified_moving_action
    (fun res : GuardedCountdown.Frame BoostState =>
      ((res.2.1, res.2.2.2.2.2.2.1, res.2.2.2.2.2.2.2), (res.1.2.2, res.2.2.2.2.1)))
  let s10 := verifyExactRegion.first (ℕ × ℕ)
  let s11 := verified_moving_action
    (fun z : ExactOut × (ℕ × ℕ) =>
      let ok := if z.2.1 = 0 ∧ z.2.2 = 1 ∧ z.1.1 = 1 then 1 else 0
      (ok, ok, z.1.2.2))
  (s1.thenDo s2 |>.thenDo s3 |>.thenDo s4 |>.thenDo s5 |>.thenDo s6
    |>.thenDo s7 |>.thenDo s8 |>.thenDo s9 |>.thenDo s10 |>.thenDo s11).congr (fun _ => rfl)

private theorem cloneExactRegion_cost (x : ExactData) :
    cloneExactRegion.plan.cost x = ClonePlan.work x := rfl

private theorem boostMeasureRegion_cost (st : BoostState) :
    boostMeasureRegion.plan.cost st = RawMetricPlan.work st := rfl

private theorem boostLoopRegion_cost {mcRun : List ℕ × List ℕ → Output} (mcReg : VerifiedRegion mcRun)
    (fr : GuardedCountdown.Frame BoostState) :
    (boostLoopRegion mcReg).plan.cost fr =
      Countdown.metered (GuardedCountdown.remaining (A := BoostState))
        (GuardedCountdown.flag boostFlag)
        (GuardedCountdown.next (boostStep mcRun))
        (GuardedCountdown.verifiedBody (boostStep mcRun) (boostStepRegion mcReg)
          boostCopyRegion boostMeasureRegion boostChooseRegion).plan.cost fr := rfl

theorem stage23Region_cost {mcRun : List ℕ × List ℕ → Output} (mcReg : VerifiedRegion mcRun)
    (w : ExactData × List ℕ × List ℕ × List (ℕ × ℕ)) :
    let st0 : BoostState := (w.1, buildStaticStar w.1, w.2.1, (1, edMfTapeLen w.1, w.2.2.1, w.2.2.2))
    let cap0 := max (RawMetricPlan.measure st0).1 (RawMetricPlan.measure st0).2 + boostExtraCap w.1 w.2.1
    let res := GuardedCountdown.output (boostStep mcRun) boostFlag ((edBoostT w.1, cap0, 0), st0)
    (stage23Region mcReg).plan.cost w ≤
      ClonePlan.work w.1 + (6 * edMStar w.1 + 9) + RawMetricPlan.work st0 +
      Countdown.metered (GuardedCountdown.remaining (A := BoostState))
        (GuardedCountdown.flag boostFlag)
        (GuardedCountdown.next (boostStep mcRun))
        (GuardedCountdown.verifiedBody (boostStep mcRun) (boostStepRegion mcReg)
          boostCopyRegion boostMeasureRegion boostChooseRegion).plan.cost
        ((edBoostT w.1, cap0, 0), st0) +
      verifyExactRegion.plan.cost (res.2.1, res.2.2.2.2.2.2.1, res.2.2.2.2.2.2.2) + 20 := by
  intro st0 cap0 res
  dsimp only [stage23Region]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, cloneExactRegion_cost, boostMeasureRegion_cost, boostLoopRegion_cost]
  have hstat_c := buildStaticStarRegion_cost w.1
  change ((((((((((1 + ClonePlan.work w.1) + 1) + buildStaticStarRegion.plan.cost w.1) + 1) +
    RawMetricPlan.work st0) + 1) +
    Countdown.metered (GuardedCountdown.remaining (A := BoostState))
      (GuardedCountdown.flag boostFlag)
      (GuardedCountdown.next (boostStep mcRun))
      (GuardedCountdown.verifiedBody (boostStep mcRun) (boostStepRegion mcReg)
        boostCopyRegion boostMeasureRegion boostChooseRegion).plan.cost
      ((edBoostT w.1, cap0, 0), st0)) + 1) +
    verifyExactRegion.plan.cost (res.2.1, res.2.2.2.2.2.2.1, res.2.2.2.2.2.2.2)) + 1) ≤ _
  omega

/-! ## 5. Full Assembled Exact Minimum-Cost Flow Region -/

noncomputable def exactMinCostFn (s : Setup) (mcRun : List ℕ × List ℕ → Output)
    (z : ExactData × List ℕ) : ExactOut :=
  let x := z.1
  let tape := z.2
  let ds := demScan x
  if ds.1.1 ≠ ds.1.2 then (1, 0, [])
  else if edN x = 0 then (1, 1, [])
  else if edM x = 0 then (if ds.2.2 = 1 then (1, 1, []) else (1, 0, []))
  else
    let st1 := stage1Fn s (x, tape, ds.2.1)
    if st1.1 = 0 then (0, 0, [])
    else if st1.1 = 1 then (1, 0, [])
    else stage23Fn mcRun (x, tape, st1.2.1, st1.2.2)

private def emptyNatWork (_ : ℕ × ℕ) : ℕ := 4
private instance : Growth emptyNatWork := by unfold emptyNatWork; infer_instance

private theorem emptyNat_cost (p : ℕ × ℕ) :
    (Algorithm.fillRows (fun _ : ℕ × ℕ => 0) (fun _ _ => (0 : ℕ))).cost p ≤ emptyNatWork p := by
  simpa [emptyNatWork] using fill_cost (fun _ : ℕ × ℕ => 0) (fun _ _ => (0 : ℕ)) p

private noncomputable def emptyListOutReg {A : Type} [Layout A] [Code A ℕ] [Loader A]
    (f1 f2 : A → ℕ)
    (rPair : VerifiedRegion (fun x : A => (f1 x, f2 x))) :
    VerifiedRegion (fun x : A => ((f1 x, f2 x, ([] : List ℕ)) : ExactOut)) :=
  let allocZero : VerifiedRegion (fun p : ℕ × ℕ => (p, ([] : List ℕ))) :=
    (verified_bounded(Algorithm.fillRows (fun _ : ℕ × ℕ => 0) (fun _ _ => (0 : ℕ)),
      emptyNatWork, emptyNat_cost)).congr (fun _ => rfl)
  (rPair.thenDo allocZero |>.thenDo
    (verified_moving_action (fun z : (ℕ × ℕ) × List ℕ => ((z.1.1, z.1.2, z.2) : ExactOut)))).congr
    (fun _ => rfl)

private theorem emptyListOutReg_cost {A : Type} [Layout A] [Code A ℕ] [Loader A]
    (f1 f2 : A → ℕ) (rPair : VerifiedRegion (fun x : A => (f1 x, f2 x))) (x : A) :
    (emptyListOutReg f1 f2 rPair).plan.cost x = rPair.plan.cost x + 5 := by
  dsimp only [emptyListOutReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]
  change (rPair.plan.cost x + 4) + 1 = _; omega

noncomputable def exactMinCostRegion (s : Setup) {mcRun : List ℕ × List ℕ → Output}
    (mcReg : VerifiedRegion mcRun) : VerifiedRegion (exactMinCostFn s mcRun) :=
  let p1 := demScanKeepRegion.first (List ℕ)
  let trivialPair : VerifiedRegion (fun w : (ExactData × ((ℕ × ℕ) × (ℕ × ℕ))) × List ℕ =>
      let ds := w.1.2
      (1, if ds.1.1 ≠ ds.1.2 then 0
          else if edN w.1.1 = 0 then 1
          else if ds.2.2 = 1 then 1 else 0)) :=
    verified_moving_action (fun w : (ExactData × ((ℕ × ℕ) × (ℕ × ℕ))) × List ℕ =>
      let ds := w.1.2
      (1, if ds.1.1 ≠ ds.1.2 then 0
          else if edN w.1.1 = 0 then 1
          else if ds.2.2 = 1 then 1 else 0))
  let trivialBranch := emptyListOutReg _ _ trivialPair
  let nonTrivialBranch : VerifiedRegion (fun w : (ExactData × ((ℕ × ℕ) × (ℕ × ℕ))) × List ℕ =>
      let st1 := stage1Fn s (w.1.1, w.2, w.1.2.2.1)
      if st1.1 = 0 then (0, 0, [])
      else if st1.1 = 1 then (1, 0, [])
      else stage23Fn mcRun (w.1.1, w.2, st1.2.1, st1.2.2)) :=
    let q1 := verified_moving_action
      (fun w : (ExactData × ((ℕ × ℕ) × (ℕ × ℕ))) × List ℕ => (w.1.1, w.2, w.1.2.2.1))
    let q2 := stage1KeepRegion s
    let qStage23 := (verified_moving_action
      (fun u : ExactData × List ℕ × (ℕ × List ℕ × List (ℕ × ℕ)) =>
        (u.1, u.2.1, u.2.2.2.1, u.2.2.2.2))).thenDo (stage23Region mcReg)
    let qConst10 := emptyListOutReg
      (fun _ : ExactData × List ℕ × (ℕ × List ℕ × List (ℕ × ℕ)) => 1)
      (fun _ => 0)
      (verified_moving_action (fun _ : ExactData × List ℕ × (ℕ × List ℕ × List (ℕ × ℕ)) => (1, 0)))
    let qConst00 := emptyListOutReg
      (fun _ : ExactData × List ℕ × (ℕ × List ℕ × List (ℕ × ℕ)) => 0)
      (fun _ => 0)
      (verified_moving_action (fun _ : ExactData × List ℕ × (ℕ × List ℕ × List (ℕ × ℕ)) => (0, 0)))
    let qNotZero := VerifiedRegion.branch
      (fun u : ExactData × List ℕ × (ℕ × List ℕ × List (ℕ × ℕ)) => u.2.2.1 = 1)
      (compile_checked_probe
        (fun u : ExactData × List ℕ × (ℕ × List ℕ × List (ℕ × ℕ)) => u.2.2.1 = 1))
      qConst10
      qStage23
    let qBranch := VerifiedRegion.branch
      (fun u : ExactData × List ℕ × (ℕ × List ℕ × List (ℕ × ℕ)) => u.2.2.1 = 0)
      (compile_checked_probe
        (fun u : ExactData × List ℕ × (ℕ × List ℕ × List (ℕ × ℕ)) => u.2.2.1 = 0))
      qConst00
      qNotZero
    (q1.thenDo q2 |>.thenDo qBranch).congr (fun _ => rfl)
  let topBranch := VerifiedRegion.branch
    (fun w : (ExactData × ((ℕ × ℕ) × (ℕ × ℕ))) × List ℕ =>
      w.1.2.1.1 ≠ w.1.2.1.2 ∨ edN w.1.1 = 0 ∨ edM w.1.1 = 0)
    (compile_checked_probe
      (fun w : (ExactData × ((ℕ × ℕ) × (ℕ × ℕ))) × List ℕ =>
        w.1.2.1.1 ≠ w.1.2.1.2 ∨ edN w.1.1 = 0 ∨ edM w.1.1 = 0))
    trivialBranch
    nonTrivialBranch
  (p1.thenDo topBranch).congr (fun z => by
    unfold exactMinCostFn
    dsimp only
    by_cases h1 : (demScan z.1).1.1 ≠ (demScan z.1).1.2
    · simp [h1]
    · by_cases h2 : edN z.1 = 0
      · simp [h1, h2]
      · by_cases h3 : edM z.1 = 0
        · by_cases h4 : (demScan z.1).2.2 = 1 <;> simp [h1, h2, h3, h4]
        · simp [h1, h2, h3])

/-! ## 6. Unconditional Zero-Error Soundness -/

theorem exactMinCost_sound (s : Setup) (A b : ℕ) (hCov : s.Covers A b)
    (mcRun : List ℕ × List ℕ → Output)
    (d : ExactMCData) (subT : ℕ)
    (bs : List (Fin 2))
    (hbs_len : Setup.length A b (instanceOf d.feasNetwork) ≤ bs.length) :
    let mfT := Setup.length A b (instanceOf d.feasNetwork)
    let out := exactMinCostFn s mcRun (exactDataOf d mfT subT, bs.map Fin.val)
    (out.1 = 0 ∨ out.1 = 1) ∧
    (out.1 = 1 → out.2.1 = 0 → ¬ ∃ f, d.Feasible f) ∧
    (out.1 = 1 → out.2.1 ≠ 0 →
      out.2.2.length = d.m ∧
      let fG : Fin d.m → ℕ := fun e => out.2.2.getD e.val 0
      d.Feasible fG ∧ ∀ g, d.Feasible g →
        d.flowCost (fun e => (fG e : ℤ)) ≤ d.flowCost (fun e => (g e : ℤ))) := by
  intro mfT out
  set x := exactDataOf d mfT subT
  set tape := bs.map Fin.val
  have hp := exactDataOf_params d mfT subT
  have hn : edN x = d.n := hp.1
  have hm : edM x = d.m := hp.2.1
  have hmfT : edMfTapeLen x = mfT := hp.2.2.2.2.2.2.1
  have hbs_le : mfT ≤ bs.length := hbs_len
  obtain ⟨hds_sum, hds_pos, hds_zero⟩ := demScan_spec d mfT subT
  change ((demScan x).1.1 : ℤ) - ((demScan x).1.2 : ℤ) = ∑ v, d.dem v at hds_sum
  change (demScan x).2.1 = d.posDemSum at hds_pos
  change (demScan x).2.2 = 1 ↔ ∀ v : Fin d.n, d.dem v = 0 at hds_zero
  have hmfSlice : sliceList (tape, 0, mfT) = (bs.take mfT).map Fin.val := by
    apply List.ext_getElem
    · simp [sliceList, tape, hbs_le]
    · intro i hi1 _
      have hi : i < mfT := by simpa [sliceList] using hi1
      simp only [sliceList, List.getElem_map, List.getElem_range, Nat.zero_add,
        List.getElem_take, tape]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
  have hbtake_len : (bs.take mfT).length = mfT := by simp [hbs_le]
  dsimp only [out, exactMinCostFn]
  by_cases hbal : (demScan x).1.1 ≠ (demScan x).1.2
  · rw [if_pos hbal]
    refine ⟨Or.inr rfl, ?_, fun _ h => by simp at h⟩
    intro _ _ ⟨f, hf⟩
    have hsum0 := d.sum_dem_eq_zero_of_feasible hf
    omega
  · rw [if_neg hbal]
    by_cases hn0 : edN x = 0
    · rw [if_pos hn0]
      refine ⟨Or.inr rfl, fun _ h => by simp at h, ?_⟩
      intro _ _
      have hd0 : d.n = 0 := by omega
      have hfin0 : ∀ v : Fin d.n, False := fun v => absurd v.isLt (by omega)
      have hdm0 : d.m = 0 := by by_contra hm; exact hfin0 (d.tail ⟨0, Nat.pos_of_ne_zero hm⟩)
      refine ⟨by simp [hdm0], ⟨fun e => (hfin0 (d.tail e)).elim, fun v => (hfin0 v).elim⟩, fun g _ => ?_⟩
      unfold ExactMCData.flowCost
      exact le_of_eq (Finset.sum_congr rfl fun e _ => (hfin0 (d.tail e)).elim)
    · rw [if_neg hn0]
      by_cases hm0 : edM x = 0
      · rw [if_pos hm0]
        have hdm0 : d.m = 0 := by omega
        by_cases hdz : (demScan x).2.2 = 1
        · rw [if_pos hdz]
          refine ⟨Or.inr rfl, fun _ h => by simp at h, ?_⟩
          intro _ _
          have hall0 : ∀ v : Fin d.n, d.dem v = 0 := hds_zero.mp hdz
          refine ⟨by simp [hdm0], ⟨fun e => absurd e.isLt (by omega), fun v => ?_⟩, fun g _ => ?_⟩
          · rw [hall0 v]; unfold ExactMCData.netIn
            exact Finset.sum_eq_zero fun e _ => absurd e.isLt (by omega)
          · unfold ExactMCData.flowCost
            exact le_of_eq (Finset.sum_congr rfl fun e _ => absurd e.isLt (by omega))
        · rw [if_neg hdz]
          refine ⟨Or.inr rfl, ?_, fun _ h => by simp at h⟩
          intro _ _ ⟨f, hf⟩
          apply hdz
          rw [hds_zero]
          intro v
          rw [← hf.2 v]
          unfold ExactMCData.netIn
          exact Finset.sum_eq_zero fun e _ => absurd e.isLt (by omega)
      · rw [if_neg hm0]
        set st1 := stage1Fn s (x, tape, (demScan x).2.1)
        by_cases hs0 : st1.1 = 0
        · rw [if_pos hs0]
          exact ⟨Or.inl rfl, fun h => by simp at h, fun h => by simp at h⟩
        · rw [if_neg hs0]
          by_cases hs1 : st1.1 = 1
          · rw [if_pos hs1]
            refine ⟨Or.inr rfl, ?_, fun _ h => by simp at h⟩
            intro _ _ ⟨f, hf⟩
            have hst1_def : st1.1 =
                if (s.run (buildFeasGraph x, sliceList (tape, 0, edMfTapeLen x))).1 = 0 then 0
                else if (s.run (buildFeasGraph x, sliceList (tape, 0, edMfTapeLen x))).2.1 <
                  (demScan x).2.1 then 1 else 2 := rfl
            rw [hmfT, hmfSlice, buildFeasGraph_eq d mfT subT, hds_pos] at hst1_def
            have hmf_eq : (BlockFlow.MaxFlow.Check.graph (instanceOf d.feasNetwork),
                (bs.take mfT).map Fin.val) =
                raw (instanceOf d.feasNetwork) (bs.take mfT) := rfl
            rw [hmf_eq] at hst1_def
            let tr : Formalgo.Algorithms.MaxFlow.Trial (Setup.digits A b) :=
              ⟨d.feasNetwork, fun i => (bs.take mfT)[i.val]'(by rw [hbtake_len]; exact i.isLt)⟩
            have htr_bits : List.ofFn tr.bits = bs.take mfT := by
              apply List.ext_getElem (by simp [hbtake_len]; rfl)
              intro i hi1 _; simp [tr]
            have htr_data : tr.data = raw (instanceOf d.feasNetwork) (bs.take mfT) := by
              rw [BlockFlow.MaxFlow.Public.code, htr_bits]
            have hcorr := s.correct A b hCov tr
            rw [htr_data] at hcorr
            set mfOut := s.run (raw (instanceOf d.feasNetwork) (bs.take mfT))
            have hmf1 : mfOut.1 ≠ 0 := by intro h0; rw [h0] at hst1_def; simp at hst1_def; omega
            have hmf_lt : mfOut.2.1 < d.posDemSum := by
              by_contra hge
              rw [if_neg hmf1, if_neg hge] at hst1_def
              omega
            rcases hcorr with ⟨_, hopt⟩ | ⟨hfl0, _⟩
            · exact d.infeasible_of_feasNetwork_lt hopt hmf_lt ⟨f, hf⟩
            · exact hmf1 hfl0
          · rw [if_neg hs1]
            unfold stage23Fn
            dsimp only
            have hpres : ∀ (k : ℕ) (fr : GuardedCountdown.Frame BoostState),
                fr.2.1 = x →
                (Countdown.run (GuardedCountdown.flag boostFlag)
                  (GuardedCountdown.next (boostStep mcRun)) k fr).2.1 = x := by
              intro k
              induction k with
              | zero => intro fr hfr; exact hfr
              | succ k ih =>
                intro fr hfr
                rw [Countdown.run]
                split_ifs
                · exact ih _ (by unfold GuardedCountdown.next; split_ifs <;> exact hfr)
                · exact hfr
            generalize hres_def :
              GuardedCountdown.output (boostStep mcRun) boostFlag
                ((edBoostT x,
                  max (RawMetricPlan.measure (x, buildStaticStar x, tape, (1, edMfTapeLen x, st1.2.1, st1.2.2))).1
                    (RawMetricPlan.measure (x, buildStaticStar x, tape, (1, edMfTapeLen x, st1.2.1, st1.2.2))).2 +
                    boostExtraCap x tape, 0),
                  (x, buildStaticStar x, tape, (1, edMfTapeLen x, st1.2.1, st1.2.2))) = res
            have hres_x : res.2.1 = x := by
              rw [← hres_def]; exact hpres _ _ rfl
            by_cases hok : res.1.2.2 = 0 ∧ res.2.2.2.2.1 = 1 ∧
                (verifyExactOut (res.2.1, res.2.2.2.2.2.2.1, res.2.2.2.2.2.2.2)).1 = 1
            · rw [if_pos hok]
              refine ⟨Or.inr rfl, fun _ h => by omega, fun _ _ => ?_⟩
              have hv1 : (verifyExactOut (x, res.2.2.2.2.2.2.1, res.2.2.2.2.2.2.2)).1 = 1 := by
                have := hok.2.2; rwa [hres_x] at this
              have hv := (verifyExactOut_iff d mfT subT
                res.2.2.2.2.2.2.1 res.2.2.2.2.2.2.2).2 hv1
              rw [hres_x, hv.1]
              have hfun : ∀ e : Fin d.m, (List.ofFn fun e : Fin d.m =>
                  res.2.2.2.2.2.2.1.getD e.val 0).getD e.val 0 =
                  res.2.2.2.2.2.2.1.getD e.val 0 := fun e => by
                rw [List.getD_eq_getElem _ _ (by simp [e.isLt]), List.getElem_ofFn]
              refine ⟨by simp, by simpa only [hfun] using hv.2.1, fun g hg => ?_⟩
              simpa only [hfun] using hv.2.2 g hg
            · rw [if_neg hok]
              exact ⟨Or.inl rfl, fun h => by omega, fun h => by omega⟩

/-! ## 7. Adaptive Prefix-Conditioning Union Bound on `tapeFraction` -/

private def splitFin2 (A B : ℕ) : (Fin (A + B) → Fin 2) ≃ (Fin A → Fin 2) × (Fin B → Fin 2) where
  toFun f := (fun i => f (Fin.castAdd B i), fun j => f (Fin.natAdd A j))
  invFun p := Fin.addCases p.1 p.2
  left_inv f := by
    funext i
    by_cases h : i.val < A
    · have hi : i = Fin.castAdd B ⟨i.val, h⟩ := Fin.ext rfl
      rw [hi]; simp only [Fin.addCases_left]
    · have hi : i = Fin.natAdd A ⟨i.val - A, by omega⟩ := Fin.ext (by simp; omega)
      rw [hi]; simp only [Fin.addCases_right]
  right_inv p := by
    rcases p with ⟨f, g⟩
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_) <;> simp

private theorem ofFn_splitFin2_take (A B : ℕ) (f : Fin (A + B) → Fin 2) :
    (List.ofFn f).take A = List.ofFn (splitFin2 A B f).1 := by
  apply List.ext_getElem (by simp)
  intro i hi1 _; simp [splitFin2]

private theorem ofFn_splitFin2_drop (A B : ℕ) (f : Fin (A + B) → Fin 2) :
    (List.ofFn f).drop A = List.ofFn (splitFin2 A B f).2 := by
  apply List.ext_getElem (by simp)
  intro i hi1 _; simp [splitFin2]

theorem tapeFraction_adaptive_slice (off len rem : ℕ)
    (badAt : List Bool → List Bool → Prop) (q : ℝ)
    (hbound : ∀ p : List Bool, p.length = off → (tapeFraction len (badAt p) : ℝ) ≤ q) :
    (tapeFraction (off + len + rem)
      (fun bs => badAt (bs.take off) ((bs.drop off).take len)) : ℝ) ≤ q := by
  classical
  set N := off + len + rem
  have hcard :
      ((Finset.univ.filter (fun f : Fin N → Fin 2 =>
          badAt (((List.ofFn f).map finTwoEquiv).take off)
            ((((List.ofFn f).map finTwoEquiv).drop off).take len))).card : ℝ) ≤
        q * (2 : ℝ) ^ N := by
    let e1 := splitFin2 (off + len) rem
    let e2 := Equiv.prodCongr (splitFin2 off len) (Equiv.refl (Fin rem → Fin 2))
    let e := e1.trans e2
    have hbij :
        (Finset.univ.filter (fun f : Fin N → Fin 2 =>
          badAt (((List.ofFn f).map finTwoEquiv).take off)
            ((((List.ofFn f).map finTwoEquiv).drop off).take len))).card =
        ∑ p : Fin off → Fin 2, ∑ _r : Fin rem → Fin 2,
          (Finset.univ.filter (fun s : Fin len → Fin 2 =>
            badAt ((List.ofFn p).map finTwoEquiv) ((List.ofFn s).map finTwoEquiv))).card := by
      have hsum_eq :
          (Finset.univ.filter (fun f : Fin N → Fin 2 =>
            badAt (((List.ofFn f).map finTwoEquiv).take off)
              ((((List.ofFn f).map finTwoEquiv).drop off).take len))).card =
          (Finset.univ.filter (fun t : ((Fin off → Fin 2) × (Fin len → Fin 2)) × (Fin rem → Fin 2) =>
            badAt ((List.ofFn t.1.1).map finTwoEquiv) ((List.ofFn t.1.2).map finTwoEquiv))).card := by
        refine Finset.card_bij (fun f _ => e f) ?_ (fun _ _ _ _ h => e.injective h) ?_
        · intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          have ht1 : (List.ofFn f).take (off + len) = List.ofFn (e1 f).1 := ofFn_splitFin2_take _ _ f
          have ht2 : ((List.ofFn f).take (off + len)).take off = List.ofFn (e f).1.1 := by
            rw [ht1]; exact ofFn_splitFin2_take _ _ (e1 f).1
          have ht3 : ((List.ofFn f).take (off + len)).drop off = List.ofFn (e f).1.2 := by
            rw [ht1]; exact ofFn_splitFin2_drop _ _ (e1 f).1
          have htake : ((List.ofFn f).map finTwoEquiv).take off = (List.ofFn (e f).1.1).map finTwoEquiv := by
            rw [← List.map_take, ← ht2, List.take_take, min_eq_left (Nat.le_add_right off len)]
          have hslice : (((List.ofFn f).map finTwoEquiv).drop off).take len =
              (List.ofFn (e f).1.2).map finTwoEquiv := by
            rw [← List.map_drop, ← List.map_take, ← ht3, List.drop_take, Nat.add_sub_cancel_left]
          rwa [htake, hslice] at hf
        · intro t ht
          refine ⟨e.symm t, ?_, e.apply_symm_apply t⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          set f := e.symm t
          have hef : e f = t := e.apply_symm_apply t
          have ht1 : (List.ofFn f).take (off + len) = List.ofFn (e1 f).1 := ofFn_splitFin2_take _ _ f
          have ht2 : ((List.ofFn f).take (off + len)).take off = List.ofFn (e f).1.1 := by
            rw [ht1]; exact ofFn_splitFin2_take _ _ (e1 f).1
          have ht3 : ((List.ofFn f).take (off + len)).drop off = List.ofFn (e f).1.2 := by
            rw [ht1]; exact ofFn_splitFin2_drop _ _ (e1 f).1
          have htake : ((List.ofFn f).map finTwoEquiv).take off = (List.ofFn t.1.1).map finTwoEquiv := by
            rw [← List.map_take, ← hef, ← ht2, List.take_take, min_eq_left (Nat.le_add_right off len)]
          have hslice : (((List.ofFn f).map finTwoEquiv).drop off).take len =
              (List.ofFn t.1.2).map finTwoEquiv := by
            rw [← List.map_drop, ← List.map_take, ← hef, ← ht3, List.drop_take, Nat.add_sub_cancel_left]
          rwa [htake, hslice]
      rw [hsum_eq, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
    rw [hbij]
    push_cast
    calc ∑ p : Fin off → Fin 2, ∑ _r : Fin rem → Fin 2,
          ((Finset.univ.filter (fun s : Fin len → Fin 2 =>
            badAt ((List.ofFn p).map finTwoEquiv) ((List.ofFn s).map finTwoEquiv))).card : ℝ)
        ≤ ∑ _p : Fin off → Fin 2, ∑ _r : Fin rem → Fin 2, q * (2 : ℝ) ^ len := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun _ _ => ?_
          have hb := hbound ((List.ofFn p).map finTwoEquiv) (by simp)
          unfold tapeFraction at hb; push_cast at hb
          have hpos : (0 : ℝ) < (2 : ℝ) ^ len := by positivity
          exact (div_le_iff₀ hpos).mp hb
      _ = q * (2 : ℝ) ^ N := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, N]
          push_cast; rw [pow_add, pow_add]; ring
  unfold tapeFraction; push_cast
  have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  exact (div_le_iff₀ hpos).mpr hcard

theorem tapeFraction_union_fin {N T : ℕ} (E : Fin T → List Bool → Prop) :
    (tapeFraction N (fun bs => ∃ t : Fin T, E t bs) : ℝ) ≤
      ∑ t : Fin T, (tapeFraction N (E t) : ℝ) := by
  classical
  unfold tapeFraction; push_cast
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : Finset.univ.filter (fun bits : Fin N → Fin 2 =>
      ∃ t : Fin T, E t ((List.ofFn bits).map finTwoEquiv)) ⊆
    Finset.univ.biUnion (fun t : Fin T =>
      Finset.univ.filter (fun bits : Fin N → Fin 2 =>
        E t ((List.ofFn bits).map finTwoEquiv))) := by
    intro bits hbits
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hbits ⊢
    obtain ⟨t, ht⟩ := hbits; exact ⟨t, ht⟩
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le

theorem tapeFraction_or {N : ℕ} (P Q : List Bool → Prop) :
    (tapeFraction N (fun bs => P bs ∨ Q bs) : ℝ) ≤
      (tapeFraction N P : ℝ) + (tapeFraction N Q : ℝ) := by
  classical
  unfold tapeFraction; push_cast
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : Finset.univ.filter (fun bits : Fin N → Fin 2 =>
      P ((List.ofFn bits).map finTwoEquiv) ∨ Q ((List.ofFn bits).map finTwoEquiv)) ⊆
    Finset.univ.filter (fun bits : Fin N → Fin 2 => P ((List.ofFn bits).map finTwoEquiv)) ∪
    Finset.univ.filter (fun bits : Fin N → Fin 2 => Q ((List.ofFn bits).map finTwoEquiv)) := by
    intro bits h; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at h ⊢; exact h
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-! ## 8. Boosting Loop Invariant & Completeness on Good Tapes -/

private theorem boostState_inputMetric_le
    (x : ExactData) (env : ArcRowsWords.Input × List Parts) (tape : List ℕ)
    (ok0 tap0 : ℕ) (f0 : List ℕ) (P0 : List (ℕ × ℕ))
    (ok1 tap1 : ℕ) (f1 : List ℕ) (P1 : List (ℕ × ℕ))
    (hok1 : ok1 ≤ 1)
    (htap1 : tap1 ≤ tape.length + (edBoostT x + 1) * edSubTapeLen x)
    (hf1_len : f1.length = edMStar x)
    (hf1_le : ∀ v ∈ f1, v ≤ edMbig x)
    (hP1_len : P1.length = edNStar x)
    (hP1_le : ∀ p ∈ P1, p.1 ≤ edQp x * edMbig x ∧ p.2 ≤ edQp x * edMbig x) :
    let st0 : BoostState := (x, env, tape, (ok0, tap0, f0, P0))
    let st1 : BoostState := (x, env, tape, (ok1, tap1, f1, P1))
    inputMetric st1 ≤
      max (RawMetricPlan.measure st0).1 (RawMetricPlan.measure st0).2 + boostExtraCap x tape := by
  intro st0 st1
  rw [RawMetricPlan.metric_eq]
  have hst : ∀ (s : BoostState),
      inputMetric s = max (RawMetricPlan.codeStats (Code.encode (Value := ℕ) s)).1
        (RawMetricPlan.codeStats (Code.encode (Value := ℕ) s)).2 := fun s => by
    rw [← RawMetricPlan.metric_eq]
    have hme : RawMetricPlan.measure s = RawMetricPlan.codeStats (Code.encode (Value := ℕ) s) :=
      RawMetricPlan.Measure.exactStats s
    rw [hme]
  rw [hst st1, hst st0]
  set cPref := RawMetricPlan.codeStats (Code.encode (Value := ℕ) (x, env, tape))
  set cTail0 := RawMetricPlan.codeStats (Code.encode (Value := ℕ) (ok0, tap0, f0, P0))
  set cTail1 := RawMetricPlan.codeStats (Code.encode (Value := ℕ) (ok1, tap1, f1, P1))
  have hm0 : RawMetricPlan.codeStats (Code.encode (Value := ℕ) st0) =
      RawMetricPlan.merge cPref cTail0 := by
    have heq : Code.encode (Value := ℕ) st0 =
        Code.encode (Value := ℕ) (x, env, tape) ++
        Code.encode (Value := ℕ) (ok0, tap0, f0, P0) := by
      change Code.encode (Value := ℕ) x ++ (Code.encode (Value := ℕ) env ++
        (Code.encode (Value := ℕ) tape ++ Code.encode (Value := ℕ) (ok0, tap0, f0, P0))) =
        (Code.encode (Value := ℕ) x ++ (Code.encode (Value := ℕ) env ++ Code.encode (Value := ℕ) tape)) ++
        Code.encode (Value := ℕ) (ok0, tap0, f0, P0)
      simp [List.append_assoc]
    rw [heq, RawMetricPlan.codeStats_append]
  have hm1 : RawMetricPlan.codeStats (Code.encode (Value := ℕ) st1) =
      RawMetricPlan.merge cPref cTail1 := by
    have heq : Code.encode (Value := ℕ) st1 =
        Code.encode (Value := ℕ) (x, env, tape) ++
        Code.encode (Value := ℕ) (ok1, tap1, f1, P1) := by
      change Code.encode (Value := ℕ) x ++ (Code.encode (Value := ℕ) env ++
        (Code.encode (Value := ℕ) tape ++ Code.encode (Value := ℕ) (ok1, tap1, f1, P1))) =
        (Code.encode (Value := ℕ) x ++ (Code.encode (Value := ℕ) env ++ Code.encode (Value := ℕ) tape)) ++
        Code.encode (Value := ℕ) (ok1, tap1, f1, P1)
      simp [List.append_assoc]
    rw [heq, RawMetricPlan.codeStats_append]
  rw [hm0, hm1]
  unfold RawMetricPlan.merge
  have hcode_list_nat : ∀ l : List ℕ, Code.encode (Value := ℕ) l = l.length :: l := fun l => by
    change [l.length] ++ l.flatMap (fun n => [n]) = l.length :: l; simp
  have hcode_list_pair : ∀ l : List (ℕ × ℕ),
      Code.encode (Value := ℕ) l = l.length :: l.flatMap (fun p => [p.1, p.2]) := fun l => rfl
  have hfold_le : ∀ (l : List ℕ) (B : ℕ), (∀ w ∈ l, w ≤ B) → l.foldr max 0 ≤ B := by
    intro l B hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldr_cons]
      exact max_le (hl a List.mem_cons_self) (ih fun w hw => hl w (List.mem_cons_of_mem _ hw))
  have hcTail1_len : cTail1.1 ≤ boostExtraCap x tape := by
    dsimp only [cTail1, RawMetricPlan.codeStats]
    change (Code.encode (Value := ℕ) ok1 ++ (Code.encode (Value := ℕ) tap1 ++
      (Code.encode (Value := ℕ) f1 ++ Code.encode (Value := ℕ) P1))).length ≤ _
    rw [hcode_list_nat, hcode_list_pair]
    have hfl_len : ∀ l : List (ℕ × ℕ), (l.flatMap (fun p => [p.1, p.2])).length = 2 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons _ t ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]; omega
    simp only [List.length_append, List.length_cons, hfl_len P1, hf1_len, hP1_len]
    change 1 + (1 + (edMStar x + 1 + (2 * edNStar x + 1))) ≤ boostExtraCap x tape
    unfold boostExtraCap; omega
  have hcTail1_max : cTail1.2 ≤ boostExtraCap x tape := by
    dsimp only [cTail1, RawMetricPlan.codeStats]
    apply hfold_le
    intro w hw
    change w ∈ [ok1] ++ ([tap1] ++ (Code.encode (Value := ℕ) f1 ++ Code.encode (Value := ℕ) P1)) at hw
    rw [hcode_list_nat, hcode_list_pair] at hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hw
    unfold boostExtraCap
    rcases hw with rfl | rfl | (rfl | hw1) | (rfl | ⟨p, hp, hwp⟩)
    · omega
    · omega
    · rw [hf1_len]; omega
    · have := hf1_le w hw1; omega
    · rw [hP1_len]; omega
    · have := hP1_le p hp
      rcases hwp with rfl | rfl <;> omega
  omega

def subSizeBound (n m : ℕ) : ℕ :=
  solverSize (n + 1) (m + 2 * n) (m + 2 * n) 1 1 1 5 1

def subRBound (n m U : ℕ) : ℕ :=
  let mStar := m + 2 * n
  let Mbig := 2 * m * U * U + 2
  let Cstar := (2 * m + n + 2) * U + 2
  let Qp := 64 * (n * U + 2 * mStar * Cstar + 1)
  let Qf := 4 * (m + 2) * (mStar + 1)
  let Usub := Qp * Qf * (3 * mStar * Mbig * Cstar + 16)
  2 * (2 + (n + 1) + mStar + Usub)

theorem boostMinCostData_R_eq (d : ExactMCData) (f : Fin d.mStar → ℤ) (P : Fin d.nStar → ℤ) :
    (d.boostMinCostData f P).R = subRBound d.n d.m d.U := by
  have h1 : (d.boostMinCostData f P).R = 2 * (2 + d.nStar + d.mStar + d.Usub) := by
    unfold MinCostData.R MinCostData.N ExactMCData.boostMinCostData; rfl
  rw [h1]
  unfold subRBound ExactMCData.Usub ExactMCData.Qp ExactMCData.Qf ExactMCData.nStar
    ExactMCData.mStar ExactMCData.Cstar ExactMCData.Mbig
  dsimp only
  have hM : 2 * d.m * d.U ^ 2 = 2 * d.m * d.U * d.U := by ring
  rw [hM]

private lemma orig_bounds_of_cost_le (d : ExactMCData) {f : Fin d.mStar → ℤ}
    (hf : d.FeasibleStarZ f) (hcost : d.costStarInt f ≤ (d.m * d.U ^ 2 : ℤ)) (e : Fin d.m) :
    0 ≤ f (d.eOrig e) ∧ f (d.eOrig e) ≤ (d.cap e : ℤ) := by
  have h0 := (hf.1 (d.eOrig e)).1
  have hcap := (d.restrict_of_costStarInt_le hf hcost).2.1.1 e
  dsimp only at hcap
  omega

private theorem boostRounds_le_subRBound (d : ExactMCData) :
    d.boostRounds ≤ subRBound d.n d.m d.U := by
  have h2T : d.boostRounds ≤ 8 * d.m * d.U ^ 2 + 16 := by
    unfold ExactMCData.boostRounds
    have hlog : Nat.log 2 (4 * d.m * d.U ^ 2 + 4) ≤ 4 * d.m * d.U ^ 2 + 4 :=
      Nat.log_le_self _ _
    have h8 : 8 * d.m * d.U ^ 2 = 2 * (4 * d.m * d.U ^ 2) := by ring
    omega
  have hRbig : 8 * d.m * d.U ^ 2 + 16 ≤ subRBound d.n d.m d.U := by
    unfold subRBound; dsimp only
    set A := 64 * (d.n * d.U + 2 * (d.m + 2 * d.n) * ((2 * d.m + d.n + 2) * d.U + 2) + 1)
    set B := 4 * (d.m + 2) * (d.m + 2 * d.n + 1)
    set C := 3 * (d.m + 2 * d.n) * (2 * d.m * d.U * d.U + 2) * ((2 * d.m + d.n + 2) * d.U + 2) + 16
    have h1 : 64 ≤ A := by
      dsimp only [A]
      exact Nat.le_mul_of_pos_right 64 (Nat.succ_pos _)
    have h2 : 8 ≤ B := by
      dsimp only [B]
      have hb1 : 8 ≤ 4 * (d.m + 2) := by omega
      exact hb1.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have h3 : 2 * d.m * d.U ^ 2 + 2 ≤ C := by
      dsimp only [C]
      have hsq : d.m * d.U * d.U = d.m * d.U ^ 2 := by ring
      rw [show 2 * d.m * d.U * d.U = 2 * (d.m * d.U * d.U) by ring, hsq]
      by_cases hm0 : d.m = 0
      · rw [hm0]; simp
      · have h3a : 1 ≤ 3 * (d.m + 2 * d.n) := by omega
        have h3b : 1 ≤ (2 * d.m + d.n + 2) * d.U + 2 := by omega
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul_right (2 * (d.m * d.U ^ 2) + 2) h3a) h3b
        have hmul' : 1 * (2 * (d.m * d.U ^ 2) + 2) * 1 = 2 * d.m * d.U ^ 2 + 2 := by ring
        rw [hmul'] at hmul
        exact hmul.trans (Nat.le_add_right _ 16)
    have hAB : 4 ≤ A * B := by
      have := Nat.mul_le_mul h1 h2; omega
    have h4 : 8 * d.m * d.U ^ 2 + 16 ≤ 2 * (A * B * C) := by
      have h4a : 4 * (2 * d.m * d.U ^ 2 + 2) ≤ A * B * C := Nat.mul_le_mul hAB h3
      have h4b : 8 * d.m * d.U ^ 2 + 16 ≤ 2 * (4 * (2 * d.m * d.U ^ 2 + 2)) := by
        have : 2 * (4 * (2 * d.m * d.U ^ 2 + 2)) = 2 * (8 * d.m * d.U ^ 2) + 16 := by ring
        omega
      exact h4b.trans (Nat.mul_le_mul_left 2 h4a)
    have h5 : 2 * (A * B * C) ≤ 2 * (2 + (d.n + 1) + (d.m + 2 * d.n) + A * B * C) :=
      Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
    exact h4.trans h5
  exact h2T.trans hRbig

private theorem div_div_four_le_five {u : ℕ} (hu : 16 ≤ u) : u / (u / 4) ≤ 5 := by
  have hq : 0 < u / 4 := by omega
  rw [Nat.div_le_iff_le_mul_add_pred hq]
  omega

private theorem solverSize_mono_ratio {n m K k T D U₁ eps₁ U₂ eps₂ : ℕ}
    (h : U₁ / eps₁ ≤ U₂ / eps₂) :
    solverSize n m K k T D U₁ eps₁ ≤ solverSize n m K k T D U₂ eps₂ := by
  unfold solverSize
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sqrt_le_sqrt h) 1)

set_option maxHeartbeats 800000 in
-- `boostMinCostData` has several nested closures whose field projections need > 200k heartbeats
theorem boostMinCostData_size_le (d : ExactMCData) (f : Fin d.mStar → ℤ) (P : Fin d.nStar → ℤ)
    (hvalid : (d.boostMinCostData f P).Valid) :
    PublicInput.size (⟨d.boostMinCostData f P, hvalid⟩ : MinCostInput) ≤ subSizeBound d.n d.m := by
  have h5 : d.Usub / (d.Usub / 4) ≤ 5 / 1 := div_div_four_le_five d.Usub_ge_16
  have hmono := solverSize_mono_ratio (n := d.n + 1) (m := d.m + 2 * d.n) (K := d.m + 2 * d.n)
    (k := 1) (T := 1) (D := 1) (U₁ := d.Usub) (eps₁ := d.Usub / 4) (U₂ := 5) (eps₂ := 1) h5
  have hsz : PublicInput.size (⟨d.boostMinCostData f P, hvalid⟩ : MinCostInput) =
      solverSize (d.n + 1) (d.m + 2 * d.n) (d.m + 2 * d.n) 1 1 1 d.Usub (d.Usub / 4) := by
    change solverSize (d.boostMinCostData f P).n (d.boostMinCostData f P).m
      (d.boostMinCostData f P).m 1 1 1 (d.boostMinCostData f P).U (d.boostMinCostData f P).eps = _
    have hn : (d.boostMinCostData f P).n = d.n + 1 := rfl
    have hm : (d.boostMinCostData f P).m = d.m + 2 * d.n := rfl
    have hU : (d.boostMinCostData f P).U = d.Usub := rfl
    have he : (d.boostMinCostData f P).eps = d.Usub / 4 := rfl
    rw [hn, hm, hU, he]
  have hsub : subSizeBound d.n d.m =
      solverSize (d.n + 1) (d.m + 2 * d.n) (d.m + 2 * d.n) 1 1 1 5 1 := rfl
  rw [hsz, hsub]
  exact hmono

theorem subRBound_ge (n m U : ℕ) :
    20 * (n + m + 2) ^ 2 ≤ subRBound n m U := by
  unfold subRBound
  dsimp only
  set A := 64 * (n * U + 2 * (m + 2 * n) * ((2 * m + n + 2) * U + 2) + 1)
  set B := 4 * (m + 2) * (m + 2 * n + 1)
  set C := 3 * (m + 2 * n) * (2 * m * U * U + 2) * ((2 * m + n + 2) * U + 2) + 16
  have hQp : 64 * (n + m + 1) ≤ A := by
    dsimp only [A]
    have hCs : 2 ≤ (2 * m + n + 2) * U + 2 := by omega
    have : 2 * (m + 2 * n) * 2 ≤ 2 * (m + 2 * n) * ((2 * m + n + 2) * U + 2) :=
      Nat.mul_le_mul_left _ hCs
    omega
  have hQf : 4 * (n + m + 1) ≤ B := by
    dsimp only [B]
    have : 4 * 2 * (m + 2 * n + 1) ≤ 4 * (m + 2) * (m + 2 * n + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have h4 : 256 * (n + m + 1) ^ 2 ≤ A * B :=
    calc 256 * (n + m + 1) ^ 2 = (64 * (n + m + 1)) * (4 * (n + m + 1)) := by ring
      _ ≤ A * B := Nat.mul_le_mul hQp hQf
  have h5 : 20 * (n + m + 2) ^ 2 ≤ 256 * (n + m + 1) ^ 2 :=
    calc 20 * (n + m + 2) ^ 2
        ≤ 20 * (2 * (n + m + 1)) ^ 2 := Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (by omega) 2)
      _ = 80 * (n + m + 1) ^ 2 := by ring
      _ ≤ 256 * (n + m + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)
  have h6 : 20 * (n + m + 2) ^ 2 ≤ A * B * C :=
    (h5.trans h4).trans (Nat.le_mul_of_pos_right _ (by dsimp only [C]; omega))
  exact h6.trans ((Nat.le_add_left (A * B * C) (2 + (n + 1) + (m + 2 * n))).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))

/-- One good boosting step preserves feasibility, bounds, and contracts the duality gap by `1/4`. -/
private theorem boost_one_step_good (d : ExactMCData) (mfT subT : ℕ)
    (hsum : ∑ v : Fin d.n, d.dem v = 0)
    (mcRun : List ℕ × List ℕ → Output)
    (fCur : List ℕ) (PCur : List (ℕ × ℕ))
    (f : Fin d.mStar → ℤ) (P : Fin d.nStar → ℤ)
    (hf : ∀ e : Fin d.mStar, (fCur.getD e.val 0 : ℤ) = f e)
    (hf_feas : d.FeasibleStarZ f)
    (hf_cost_le : d.costStarInt f ≤ (d.m * d.U ^ 2 : ℤ))
    (hP : ∀ v : Fin d.nStar, sVal (PCur.getD v.val (0, 0)) = P v)
    (hP_bnd : ∀ v : Fin d.nStar, (P v).natAbs ≤ d.Mbig * d.Qp)
    (subSlice : List ℕ)
    (hacc : MinCostInput.acceptsDual
      ⟨d.boostMinCostData f P, d.boostMinCostData_valid hf_feas
        (d.restrict_of_costStarInt_le hf_feas hf_cost_le).1 hP_bnd⟩
      (mcRun (buildSubRaw (exactDataOf d mfT subT, fCur, PCur), subSlice))) :
    let x := exactDataOf d mfT subT
    let env := buildStaticStar x
    let y := mcRun (buildSubRaw (x, fCur, PCur), subSlice)
    let yDSafe := if 0 < y.2.1 then y.2.1 else 1
    let snapParts := dyadicSnapOut (x, yDSafe, y.2.2.1)
    let fCand := Integral.output ((edRoundBits x, edMStar x), env.1, env.2, snapParts)
    let upd := updateBoostOut (x, (fCur, PCur), (yDSafe, y.2.2.2, fCand))
    let fNext : Fin d.mStar → ℤ := fun e => (upd.1.getD e.val 0 : ℤ)
    let PNext : Fin d.nStar → ℤ := fun v => sVal (upd.2.getD v.val (0, 0))
    0 < y.2.1 ∧
    upd.1.length = d.mStar ∧
    (∀ v ∈ upd.1, v ≤ d.Mbig) ∧
    upd.2.length = d.nStar ∧
    (∀ p ∈ upd.2, p.1 ≤ d.Qp * d.Mbig ∧ p.2 ≤ d.Qp * d.Mbig) ∧
    (∀ v : Fin d.nStar, (PNext v).natAbs ≤ d.Mbig * d.Qp) ∧
    d.FeasibleStarZ fNext ∧
    d.costStarInt fNext ≤ d.costStarInt f ∧
    (d.costStarInt fNext : ℝ) - d.dualStar (fun v => (PNext v : ℝ) / d.Qp) ≤
      (1 / 4 : ℝ) * ((d.costStarInt f : ℝ) - d.dualStar (fun v => (P v : ℝ) / d.Qp)) + 1 / 4 := by
  intro x env y yDSafe snapParts fCand upd fNext PNext
  have hp := exactDataOf_params d mfT subT
  have hnS : edNStar x = d.nStar := hp.2.2.2.2.2.2.2.2.1
  have hmS : edMStar x = d.mStar := hp.2.2.2.2.2.2.2.2.2.1
  have hrb : edRoundBits x = d.roundBits := hp.2.2.2.1
  have hMbig : edMbig x = d.Mbig := hp.2.2.2.2.2.2.2.2.2.2.1
  have hQp : edQp x = d.Qp := hp.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hyD : 0 < y.2.1 := hacc.1
  have hyDSafe : yDSafe = y.2.1 := if_pos hyD
  set B := d.boostMinCostData f P
  have hBval := d.boostMinCostData_valid hf_feas
    (d.restrict_of_costStarInt_le hf_feas hf_cost_le).1 hP_bnd
  have hnum_eq : ∀ e : Fin d.mStar, (sVal (y.2.2.1.getD e.val (0, 0)) : ℝ) / y.2.1 = y.flow e := by
    intro e
    unfold Output.flow readNumber sVal
    push_cast; rfl
  have hpr_eq : ∀ v : Fin d.nStar, (sVal (y.2.2.2.getD v.val (0, 0)) : ℝ) / y.2.1 = y.price v := by
    intro v
    unfold Output.price readNumber sVal
    push_cast; rfl
  set yNum : Fin d.mStar → ℤ := fun e => sVal (y.2.2.1.getD e.val (0, 0))
  have hUpos : (d.Usub : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := d.Usub_ge_16; omega)
  have hy_feas : ∀ e : Fin d.mStar, 0 ≤ y.flow e ∧ y.flow e ≤ d.capStar e := by
    intro e
    have hfB := hacc.2.2.2.1.1 e
    have hlo : B.val (B.lower e) = 0 := by
      unfold NetData.val B ExactMCData.boostMinCostData; simp
    have hhi : B.val (B.upper e) = (d.capStar e : ℝ) := by
      unfold NetData.val B ExactMCData.boostMinCostData; dsimp only
      push_cast; field_simp [hUpos]
    rw [hlo, hhi] at hfB; exact hfB
  have hy_bal : ∀ v : Fin d.nStar, d.graphStar.inflow y.flow v = d.demStar v := by
    intro v
    have hbv := hacc.2.2.2.1.2 v
    have hdB : B.val (B.demand v) = (d.demStar v : ℝ) := by
      unfold NetData.val B ExactMCData.boostMinCostData; dsimp only
      push_cast; field_simp [hUpos]
    rw [hdB] at hbv; exact hbv
  have hyNum_orig : ∀ e : Fin d.m, 0 < d.cap e →
      0 ≤ yNum (d.eOrig e) ∧ yNum (d.eOrig e) ≤ (y.2.1 : ℤ) * (d.cap e : ℤ) := by
    intro e hc
    have hfe := hy_feas (d.eOrig e)
    rw [d.capStar_eOrig, if_pos hc] at hfe
    have hDpos : (0 : ℝ) < y.2.1 := Nat.cast_pos.mpr hyD
    have h1 := hnum_eq (d.eOrig e)
    rw [← h1] at hfe
    have hloR : (0 : ℝ) ≤ (yNum (d.eOrig e) : ℝ) := by
      have := div_nonneg_iff.mp hfe.1; rcases this with ⟨ha, _⟩ | ⟨_, hb⟩; exact ha; linarith
    have hhiR : (yNum (d.eOrig e) : ℝ) ≤ (y.2.1 : ℝ) * (d.cap e : ℝ) := by
      have := (div_le_iff₀ hDpos).mp hfe.2; linarith
    exact ⟨by exact_mod_cast hloR, by exact_mod_cast hhiR⟩
  have hsnap_rep : IntVectorRep snapParts (Vector.ofFn (d.dyadicSnap y.2.1 yNum)) := by
    dsimp only [snapParts]; rw [hyDSafe]
    exact dyadicSnapOut_rep d mfT subT hyD y.2.2.1 yNum (fun _ => rfl) hyNum_orig
  have hstat := buildStaticStar_rep d mfT subT
  have hpass : PassRep (Integral.loopInput ((d.roundBits, d.mStar), env.1, env.2, snapParts)).2
      (eulerInputStar d) (Vector.ofFn d.costStar) (Vector.ofFn (d.dyadicSnap y.2.1 yNum)) := by
    refine ⟨hstat.1, ?_, hstat.2, hsnap_rep⟩
    change ArcRowsWords.output env.1 = _
    rw [hstat.1]
  have hbits := hpass.bits d.roundBits
  have hy_feas_num : d.FeasibleStarR (fun e => (yNum e : ℝ) / y.2.1) := by
    have hfun : (fun e : Fin d.mStar => (yNum e : ℝ) / y.2.1) = y.flow := funext hnum_eq
    rw [hfun]; exact ⟨hy_feas, hy_bal⟩
  have hsnap_corr := d.dyadicSnap_correct hsum hyD yNum hy_feas_num
  have hsnap_cost : (d.costStarInt (d.dyadicSnap y.2.1 yNum) : ℝ) / (2 : ℝ) ^ d.roundBits ≤
      d.costStarReal y.flow + 1 / 16 := by
    have hfun : (fun e : Fin d.mStar => (yNum e : ℝ) / y.2.1) = y.flow := funext hnum_eq
    have hc := hsnap_corr.2.2
    rwa [hfun] at hc
  have hround := roundBitsPlan_correct (eulerInputStar d) (Vector.ofFn d.costStar)
    (fun _ => 0) (fun e => (d.capStar e : ℤ)) d.demStar d.roundBits
    (Vector.ofFn (d.dyadicSnap y.2.1 yNum))
    (fun e => by simpa [vectorFn] using (hsnap_corr.1 e).1)
    (fun e => by simpa [vectorFn] using (hsnap_corr.1 e).2)
    (fun v => by
      have hv_eq : vectorFn (Vector.ofFn (d.dyadicSnap y.2.1 yNum)) = d.dyadicSnap y.2.1 yNum :=
        funext fun _ => by simp [vectorFn]
      rw [eulerInputStar_storedGraph, hv_eq]
      exact hsnap_corr.2.1 v)
  set Y := vectorFn (roundBitsPlan (eulerInputStar d) (Vector.ofFn d.costStar)
      d.roundBits (Vector.ofFn (d.dyadicSnap y.2.1 yNum))).value
  have hfCand_entry : ∀ e : Fin d.mStar, (fCand.getD e.val 0 : ℤ) = Y e := by
    intro e
    dsimp only [fCand]
    rw [hrb, hmS]
    unfold Integral.output Integral.restrictOutput
    rw [List.getD_eq_getElem _ _ (by simp [Integral.edgeCount]), List.getElem_map, List.getElem_range,
      Integral.entry_toNat]
    dsimp only [Integral.loopInput, Integral.edgeCount, Integral.bitCount]
    have he := hbits.entry e
    dsimp only [Integral.loopInput] at he
    rw [he]
    exact Int.toNat_of_nonneg (hround.1 e).1
  have hfCand_feas : d.FeasibleStarZ (fun e => (fCand.getD e.val 0 : ℤ)) := by
    constructor
    · intro e; dsimp only; rw [hfCand_entry e]; exact hround.1 e
    · intro v
      have hfun : (fun e => (fCand.getD e.val 0 : ℤ)) = Y := funext hfCand_entry
      rw [hfun]
      have hin := congrFun hround.2.1 v
      rwa [eulerInputStar_storedGraph] at hin
  have hfCand_cost : (d.costStarInt (fun e => (fCand.getD e.val 0 : ℤ)) : ℝ) ≤
      d.costStarReal y.flow + 1 / 16 := by
    have hfun : (fun e => (fCand.getD e.val 0 : ℤ)) = Y := funext hfCand_entry
    rw [hfun]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ d.roundBits := by positivity
    have hle1 : ((2 : ℤ) ^ d.roundBits : ℝ) * (d.costStarInt Y : ℝ) ≤
        ((∑ e : Fin d.mStar, d.costStar e * d.dyadicSnap y.2.1 yNum e : ℤ) : ℝ) := by
      have hc := hround.2.2
      have hlhs : (∑ e : Fin d.mStar, vectorFn (Vector.ofFn d.costStar) e * Y e) =
          d.costStarInt Y := by
        unfold ExactMCData.costStarInt; refine Finset.sum_congr rfl fun e _ => ?_; simp [vectorFn]
      have hrhs : (∑ e : Fin d.mStar, vectorFn (Vector.ofFn d.costStar) e *
          vectorFn (Vector.ofFn (d.dyadicSnap y.2.1 yNum)) e) =
          ∑ e : Fin d.mStar, d.costStar e * d.dyadicSnap y.2.1 yNum e := by
        refine Finset.sum_congr rfl fun e _ => ?_; simp [vectorFn]
      rw [hlhs, hrhs] at hc
      exact_mod_cast hc
    have hle2 : ((∑ e : Fin d.mStar, d.costStar e * d.dyadicSnap y.2.1 yNum e : ℤ) : ℝ) /
        (2 : ℝ) ^ d.roundBits ≤ d.costStarReal y.flow + 1 / 16 := hsnap_cost
    rw [Int.cast_ofNat] at hle1
    have hdiv : (d.costStarInt Y : ℝ) ≤
        ((∑ e : Fin d.mStar, d.costStar e * d.dyadicSnap y.2.1 yNum e : ℤ) : ℝ) /
          (2 : ℝ) ^ d.roundBits := (le_div_iff₀ h2pos).mpr (by linarith)
    linarith
  have hupd_f_len : upd.1.length = d.mStar := by unfold upd updateBoostOut; simp [hmS]
  have hupd_P_len : upd.2.length = d.nStar := by unfold upd updateBoostOut; simp [hnS]
  have hcost_fCur : sVal (costStarPair x fCur) = d.costStarInt f := by
    rw [costStarPair_val d mfT subT fCur]
    congr 1; exact funext hf
  have hcost_fCand : sVal (costStarPair x fCand) =
      d.costStarInt (fun e => (fCand.getD e.val 0 : ℤ)) :=
    costStarPair_val d mfT subT fCand
  have hfNext_eq : fNext =
      if d.costStarInt (fun e => (fCand.getD e.val 0 : ℤ)) ≤ d.costStarInt f then
        (fun e => (fCand.getD e.val 0 : ℤ))
      else f := by
    unfold fNext upd updateBoostOut selectFlowEntry
    dsimp only
    have hiff : ((costStarPair x fCand).1 + (costStarPair x fCur).2 ≤
        (costStarPair x fCur).1 + (costStarPair x fCand).2) ↔
        d.costStarInt (fun e => (fCand.getD e.val 0 : ℤ)) ≤ d.costStarInt f := by
      unfold sVal at hcost_fCur hcost_fCand; omega
    funext e
    rw [List.getD_eq_getElem _ _ (by simp [hmS, e.isLt]), List.getElem_map, List.getElem_range]
    by_cases hcond : d.costStarInt (fun e => (fCand.getD e.val 0 : ℤ)) ≤ d.costStarInt f
    · rw [if_pos hcond, if_pos (hiff.mpr hcond)]
    · rw [if_neg hcond, if_neg (mt hiff.mp hcond)]; exact hf e
  have hPNext_approx : ∀ v : Fin d.nStar,
      |d.clampPot (fun u => ((P u : ℝ) / d.Qp + y.price u) -
          ((P d.vStar : ℝ) / d.Qp + y.price d.vStar)) v -
        (PNext v : ℝ) / d.Qp| ≤ 1 / (d.Qp : ℝ) := by
    intro v
    have hpn : PNext v = sVal (pNextEntry (x, PCur, y.2.1, y.2.2.2) v.val) := by
      unfold PNext upd updateBoostOut; dsimp only
      rw [List.getD_eq_getElem _ _ (by simp [hnS, v.isLt]), List.getElem_map, List.getElem_range, hyDSafe]
    rw [hpn]
    exact pNextEntry_approx d mfT subT PCur P hP hyD y.2.2.2 y.price hpr_eq v
  obtain ⟨hfN_feas, hfN_cost, hcontract⟩ :=
    d.boost_step_gap_contract hsum hf_feas hfCand_feas hBval y hacc hfCand_cost hPNext_approx
  rw [← hfNext_eq] at hfN_feas hfN_cost hcontract
  have hfNext_mem_le : ∀ v ∈ upd.1, v ≤ d.Mbig := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have hi_lt : i < d.mStar := by rwa [hupd_f_len] at hi
    have heq : upd.1[i]'hi = upd.1.getD i 0 := (List.getD_eq_getElem _ _ hi).symm
    rw [heq]
    have hrestr := d.restrict_of_costStarInt_le hfN_feas (hfN_cost.trans hf_cost_le)
    by_cases h1 : i < d.m
    · have hbd : fNext (d.eOrig ⟨i, h1⟩) ≤ (d.cap ⟨i, h1⟩ : ℤ) :=
        (orig_bounds_of_cost_le d hfN_feas (hfN_cost.trans hf_cost_le) ⟨i, h1⟩).2
      have hcu : d.cap ⟨i, h1⟩ ≤ d.U := d.cap_le_U ⟨i, h1⟩
      have hU_le_M : d.U ≤ d.Mbig := by
        unfold ExactMCData.Mbig
        have h1u : 1 ≤ d.U := d.U_pos
        have hm1 : 1 ≤ d.m := by omega
        nlinarith
      dsimp only [fNext, ExactMCData.eOrig] at hbd; omega
    · have hnon : d.isNonOrigEdge ⟨i, hi_lt⟩ = true := by
        unfold ExactMCData.isNonOrigEdge; simp [h1]
      have hz := hrestr.1 ⟨i, hi_lt⟩ hnon
      dsimp only [fNext] at hz; omega
  have hPNext_mem_le : ∀ p ∈ upd.2, p.1 ≤ d.Qp * d.Mbig ∧ p.2 ≤ d.Qp * d.Mbig := by
    intro p hp_mem
    unfold upd updateBoostOut at hp_mem
    dsimp only at hp_mem
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp_mem
    unfold pNextEntry sClamp; dsimp only
    rw [hQp, hMbig]
    exact ⟨Nat.min_le_left _ _, Nat.min_le_left _ _⟩
  have hPNext_bnd : ∀ v : Fin d.nStar, (PNext v).natAbs ≤ d.Mbig * d.Qp := by
    intro v
    have hmem : upd.2.getD v.val (0, 0) ∈ upd.2 := by
      rw [List.getD_eq_getElem _ _ (by rw [hupd_P_len]; exact v.isLt)]
      exact List.getElem_mem _
    have ⟨h1, h2⟩ := hPNext_mem_le _ hmem
    unfold PNext sVal; rw [Nat.mul_comm d.Mbig d.Qp]; omega
  exact ⟨hyD, hupd_f_len, hfNext_mem_le, hupd_P_len, hPNext_mem_le, hPNext_bnd,
    hfN_feas, hfN_cost, hcontract⟩

/-! ## 9. Main Solver Packaging Theorem (`exactMinCostSolver`) -/

def mfTapeFor (A b : ℕ) (d : ExactMCData) : ℕ :=
  Setup.length A b (instanceOf d.feasNetwork)

def subTapeFor (C_tape d_tape : ℕ) (n m U : ℕ) : ℕ :=
  C_tape * subSizeBound n m * (Nat.clog 2 (subRBound n m U) + 1) ^ d_tape

def totalTapeFor (A b C_tape d_tape : ℕ) (d : ExactMCData) : ℕ :=
  mfTapeFor A b d + d.boostRounds * subTapeFor C_tape d_tape d.n d.m d.U

/-- Uniform logarithmic helper bounds in `L = Nat.log 2 (d.n + d.m + d.U + 2) + 1`. -/
private theorem log_bounds_of_exactMCData (d : ExactMCData) :
    let L := Nat.log 2 (d.n + d.m + d.U + 2) + 1
    (2 ≤ L) ∧
    (Nat.clog 2 (subRBound d.n d.m d.U) + 1 ≤ 30 * L) ∧
    (BlockFlow.MaxFlow.Pack.labelBits (instanceOf d.feasNetwork) + 1 ≤ 12 * L) ∧
    (d.boostRounds ≤ 12 * L) ∧
    (d.roundBits ≤ 16 * L) := by
  intro L
  have hU1 : 1 ≤ d.U := d.U_pos
  have hL2 : 2 ≤ L := by
    have : 1 ≤ Nat.log 2 (d.n + d.m + d.U + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
    omega
  obtain ⟨P, hP_eq⟩ : ∃ P, P = 2 ^ L := ⟨2 ^ L, rfl⟩
  have hpow : d.n + d.m + d.U + 2 ≤ P := hP_eq ▸ (Nat.lt_pow_succ_log_self (by decide) _).le
  have hP4 : 4 ≤ P := hP_eq ▸ (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hL2)
  have hnP : d.n ≤ P := by omega
  have hmP : d.m ≤ P := by omega
  have hUP : d.U ≤ P := by omega
  -- 1. subRBound ≤ 2^(28*L)
  have hsubR_le : subRBound d.n d.m d.U ≤ 2 ^ (28 * L) := by
    unfold subRBound; dsimp only
    have hmS : d.m + 2 * d.n ≤ 3 * P := by omega
    have hMb : 2 * d.m * d.U * d.U + 2 ≤ 3 * P ^ 3 := by
      have h1 : d.m * d.U ≤ P * P := Nat.mul_le_mul hmP hUP
      have h2 : d.m * d.U * d.U ≤ P * P * P := Nat.mul_le_mul h1 hUP
      have h3 : 2 ≤ P ^ 3 := by nlinarith
      have h4 : P * P * P = P ^ 3 := by ring
      have h5 : 2 * d.m * d.U * d.U = 2 * (d.m * d.U * d.U) := by ring
      omega
    have hCs : (2 * d.m + d.n + 2) * d.U + 2 ≤ 5 * P ^ 2 := by
      have h1 : (2 * d.m + d.n + 2) * d.U ≤ (4 * P) * P := Nat.mul_le_mul (by omega) hUP
      have h2 : 2 ≤ P ^ 2 := by nlinarith
      have h3 : 4 * P * P = 4 * P ^ 2 := by ring
      omega
    have hQp : 64 * (d.n * d.U + 2 * (d.m + 2 * d.n) * ((2 * d.m + d.n + 2) * d.U + 2) + 1) ≤
        2048 * P ^ 3 := by
      have h1 : d.n * d.U ≤ P ^ 2 := by have := Nat.mul_le_mul hnP hUP; nlinarith
      have h2 : (d.m + 2 * d.n) * ((2 * d.m + d.n + 2) * d.U + 2) ≤ (3 * P) * (5 * P ^ 2) :=
        Nat.mul_le_mul hmS hCs
      have h2' : 2 * (d.m + 2 * d.n) * ((2 * d.m + d.n + 2) * d.U + 2) =
          2 * ((d.m + 2 * d.n) * ((2 * d.m + d.n + 2) * d.U + 2)) := by ring
      have h3 : 3 * P * (5 * P ^ 2) = 15 * P ^ 3 := by ring
      have h4 : P ^ 2 ≤ P ^ 3 := by nlinarith
      have h5 : 1 ≤ P ^ 3 := by nlinarith
      omega
    have hQf : 4 * (d.m + 2) * ((d.m + 2 * d.n) + 1) ≤ 32 * P ^ 2 := by
      have h1 : (d.m + 2) * ((d.m + 2 * d.n) + 1) ≤ (2 * P) * (4 * P) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h1' : 4 * (d.m + 2) * ((d.m + 2 * d.n) + 1) = 4 * ((d.m + 2) * ((d.m + 2 * d.n) + 1)) := by ring
      have h2 : 2 * P * (4 * P) = 8 * P ^ 2 := by ring
      omega
    have hMid : 3 * (d.m + 2 * d.n) * (2 * d.m * d.U * d.U + 2) *
        ((2 * d.m + d.n + 2) * d.U + 2) + 16 ≤ 150 * P ^ 6 := by
      have h1 : 3 * (d.m + 2 * d.n) * (2 * d.m * d.U * d.U + 2) ≤ (9 * P) * (3 * P ^ 3) :=
        Nat.mul_le_mul (by omega) hMb
      have h2 := Nat.mul_le_mul h1 hCs
      have h3 : 9 * P * (3 * P ^ 3) * (5 * P ^ 2) = 135 * P ^ 6 := by ring
      have h4 : 16 ≤ P ^ 6 := by
        have h46 : 4 ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left hP4 2
        have h26 : P ^ 2 ≤ P ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
        omega
      omega
    have hUsub :
        (64 * (d.n * d.U + 2 * (d.m + 2 * d.n) * ((2 * d.m + d.n + 2) * d.U + 2) + 1)) *
        (4 * (d.m + 2) * ((d.m + 2 * d.n) + 1)) *
        (3 * (d.m + 2 * d.n) * (2 * d.m * d.U * d.U + 2) *
          ((2 * d.m + d.n + 2) * d.U + 2) + 16) ≤ 2 ^ 24 * P ^ 11 := by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul hQp hQf) hMid
      have hconst : 2048 * 32 * 150 ≤ 2 ^ 24 := by norm_num
      calc _ ≤ 2048 * P ^ 3 * (32 * P ^ 2) * (150 * P ^ 6) := h1
        _ = (2048 * 32 * 150) * P ^ 11 := by ring
        _ ≤ 2 ^ 24 * P ^ 11 := Nat.mul_le_mul_right _ hconst
    have hP24 : 2 ^ 25 ≤ P ^ 13 := by
      calc 2 ^ 25 ≤ 4 ^ 13 := by norm_num
        _ ≤ P ^ 13 := Nat.pow_le_pow_left hP4 13
    have hP11 : 2 + (d.n + 1) + (d.m + 2 * d.n) ≤ P ^ 11 := by
      have h1 : 2 + (d.n + 1) + (d.m + 2 * d.n) ≤ 4 * P := by omega
      have h2 : 4 * P ≤ P * P := Nat.mul_le_mul_right P hP4
      have h3 : P * P = P ^ 2 := by ring
      have h4 : P ^ 2 ≤ P ^ 11 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    have htot : 2 * (2 + (d.n + 1) + (d.m + 2 * d.n) +
        (64 * (d.n * d.U + 2 * (d.m + 2 * d.n) * ((2 * d.m + d.n + 2) * d.U + 2) + 1)) *
        (4 * (d.m + 2) * ((d.m + 2 * d.n) + 1)) *
        (3 * (d.m + 2 * d.n) * (2 * d.m * d.U * d.U + 2) *
          ((2 * d.m + d.n + 2) * d.U + 2) + 16)) ≤ P ^ 28 := by
      have h2_le_P13 : 2 ≤ P ^ 13 := (by norm_num : 2 ≤ 2 ^ 25).trans hP24
      calc _ ≤ 2 * (P ^ 11 + 2 ^ 24 * P ^ 11) := Nat.mul_le_mul_left 2 (Nat.add_le_add hP11 hUsub)
        _ = (2 + 2 ^ 25) * P ^ 11 := by ring
        _ ≤ (P ^ 13 + P ^ 13) * P ^ 11 := Nat.mul_le_mul_right _ (Nat.add_le_add h2_le_P13 hP24)
        _ = 2 * P ^ 24 := by ring
        _ ≤ P * P ^ 24 := Nat.mul_le_mul_right _ (by omega)
        _ = P ^ 25 := by ring
        _ ≤ P ^ 28 := Nat.pow_le_pow_right (by omega) (by decide)
    have hpow28 : P ^ 28 = 2 ^ (28 * L) := by
      rw [hP_eq, ← pow_mul, Nat.mul_comm]
    rwa [← hpow28]
  have hclog_subR : Nat.clog 2 (subRBound d.n d.m d.U) + 1 ≤ 30 * L := by
    have := Nat.clog_le_of_le_pow hsubR_le
    omega
  -- 2. labelBits (feasNetwork) + 1 ≤ 12 * L
  have hlabel : BlockFlow.MaxFlow.Pack.labelBits (instanceOf d.feasNetwork) + 1 ≤ 12 * L := by
    have hcapMax_le : (instanceOf d.feasNetwork).capMax ≤ d.U := by
      unfold BlockFlow.MaxFlow.Input.capMax
      refine Finset.sup_le fun e _ => ?_
      dsimp only [instanceOf, ExactMCData.feasNetwork]
      split_ifs with h1 h2
      · exact d.cap_le_U _
      · have := d.dem_bounds ⟨e.val - d.m, by omega⟩; omega
      · have := d.dem_bounds ⟨e.val - (d.m + d.n), by omega⟩; omega
    have hnm_fn : (instanceOf d.feasNetwork).n = d.n + 2 ∧ (instanceOf d.feasNetwork).m = d.m + 2 * d.n :=
      ⟨rfl, rfl⟩
    unfold BlockFlow.MaxFlow.Pack.labelBits BlockFlow.MaxFlow.Input.inputBits
    rw [hnm_fn.1, hnm_fn.2]
    have h8P : 8 * P = 2 ^ (L + 3) := by
      rw [hP_eq, pow_add]; ring
    have h2P : 2 * P = 2 ^ (L + 1) := by
      rw [hP_eq, pow_add]; ring
    have hclog1 : Nat.clog 2 (3 * (d.m + 2 * d.n) + 4) ≤ L + 3 :=
      Nat.clog_le_of_le_pow (by rw [← h8P]; omega)
    have hclog2 : Nat.clog 2 ((instanceOf d.feasNetwork).capMax + 3) ≤ L + 1 :=
      Nat.clog_le_of_le_pow (by rw [← h2P]; omega)
    have hlog3 : (d.n + 2).log2 ≤ L + 1 := by
      have hdn : d.n + 2 ≤ 2 ^ (L + 1) := by rw [← h2P]; omega
      rw [Nat.log2_eq_log_two]
      exact (Nat.log_mono_right hdn).trans (by rw [Nat.log_pow (by decide)])
    omega
  -- 3. boostRounds ≤ 12 * L
  have hboost : d.boostRounds ≤ 12 * L := by
    unfold ExactMCData.boostRounds
    have hP3_ge : 64 ≤ P ^ 3 := (by norm_num : 64 ≤ 4 ^ 3).trans (Nat.pow_le_pow_left hP4 3)
    have h1 : 4 * d.m * d.U ^ 2 + 4 ≤ 2 ^ (5 * L) := by
      have hmU : d.m * d.U ^ 2 ≤ P ^ 3 := by
        have h := Nat.mul_le_mul hmP (Nat.pow_le_pow_left hUP 2)
        have h' : P * P ^ 2 = P ^ 3 := by ring
        omega
      have h4mU : 4 * d.m * d.U ^ 2 = 4 * (d.m * d.U ^ 2) := by ring
      have h5P : 5 * P ^ 3 ≤ P ^ 2 * P ^ 3 :=
        Nat.mul_le_mul_right _ ((by norm_num : 5 ≤ 4 ^ 2).trans (Nat.pow_le_pow_left hP4 2))
      calc 4 * d.m * d.U ^ 2 + 4 ≤ 5 * P ^ 3 := by omega
        _ ≤ P ^ 2 * P ^ 3 := h5P
        _ = P ^ 5 := by ring
        _ = 2 ^ (5 * L) := by rw [hP_eq, ← pow_mul, Nat.mul_comm]
    have hlog := (Nat.log_mono_right h1).trans (by rw [Nat.log_pow (by decide)])
    omega
  -- 4. roundBits ≤ 16 * L
  have hrb : d.roundBits ≤ 16 * L := by
    unfold ExactMCData.roundBits ExactMCData.Mbig
    have hP3_ge : 64 ≤ P ^ 3 := (by norm_num : 64 ≤ 4 ^ 3).trans (Nat.pow_le_pow_left hP4 3)
    have hMb : 2 * d.m * d.U ^ 2 + 2 + 1 ≤ 3 * P ^ 3 := by
      have h1 : d.m * d.U ^ 2 ≤ P ^ 3 := by
        have h := Nat.mul_le_mul hmP (Nat.pow_le_pow_left hUP 2)
        have h' : P * P ^ 2 = P ^ 3 := by ring
        omega
      have h2mU : 2 * d.m * d.U ^ 2 = 2 * (d.m * d.U ^ 2) := by ring
      omega
    have h1 : 64 * (d.m + d.n + 1) * (2 * d.m * d.U ^ 2 + 2 + 1) ≤ 2 ^ (10 * L) := by
      have hmn : d.m + d.n + 1 ≤ 2 * P := by omega
      have hmul := Nat.mul_le_mul hmn hMb
      have h384 : 384 ≤ P ^ 6 :=
        (by norm_num : 384 ≤ 4 ^ 6).trans (Nat.pow_le_pow_left hP4 6)
      calc 64 * (d.m + d.n + 1) * (2 * d.m * d.U ^ 2 + 2 + 1)
          ≤ 64 * (2 * P * (3 * P ^ 3)) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 64 hmul
        _ = 384 * P ^ 4 := by ring
        _ ≤ P ^ 6 * P ^ 4 := Nat.mul_le_mul_right _ h384
        _ = P ^ 10 := by ring
        _ = 2 ^ (10 * L) := by rw [hP_eq, ← pow_mul, Nat.mul_comm]
    have hclog : Nat.clog 2 (64 * (d.m + d.n + 1) * (2 * d.m * d.U ^ 2 + 2 + 1)) ≤ 10 * L :=
      Nat.clog_le_of_le_pow h1
    exact hclog.trans (by omega)
  exact ⟨hL2, hclog_subR, hlabel, hboost, hrb⟩

/-- Helper: `ClonePlan.work` and `RawMetricPlan.work` bounds on `ExactData` and `BoostState`. -/
private theorem clone_rawMetric_bounds (x : ExactData) (env : ArcRowsWords.Input × List Parts)
    (tape : List ℕ) (okFlag tapePos : ℕ) (fCur : List ℕ) (PCur : List (ℕ × ℕ))
    (hf : fCur.length = edMStar x) (hP : PCur.length = edNStar x)
    (he : (edEdges x).length = edM x) (hd : (edDems x).length = edN x)
    (henv1 : env.1.2.2.length = edMStar x) (henv2 : env.2.length = edMStar x) :
    let st : BoostState := (x, env, tape, (okFlag, tapePos, fCur, PCur))
    ClonePlan.work x ≤ 7 * edM x + 7 * edN x + 30 ∧
    ClonePlan.work env ≤ 14 * edMStar x + 20 ∧
    ClonePlan.work (x, fCur, PCur) ≤ 7 * edM x + 7 * edN x + 7 * edMStar x + 7 * edNStar x + 50 ∧
    ClonePlan.work st ≤ 7 * edM x + 7 * edN x + 21 * edMStar x + 7 * edNStar x + 7 * tape.length + 100 ∧
    RawMetricPlan.work st ≤ edM x + edN x + 3 * edMStar x + edNStar x + tape.length + 60 := by
  intro st
  have hcx : ClonePlan.work x ≤ 7 * (edEdges x).length + 7 * (edDems x).length + 30 := by
    rcases x with ⟨⟨⟨a1, a2⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩⟩, ⟨edges, dems⟩⟩
    simp only [ClonePlan.work_prod, ClonePlan.work_nat, ClonePlan.work_list, edEdges, edDems]; omega
  have hcenv : ClonePlan.work env ≤ 7 * env.1.2.2.length + 7 * env.2.length + 20 := by
    rcases env with ⟨⟨a1, a2, es⟩, cs⟩
    simp only [ClonePlan.work_prod, ClonePlan.work_nat, ClonePlan.work_list]; omega
  have hrx : RawMetricPlan.work x ≤ (edEdges x).length + (edDems x).length + 30 := by
    rcases x with ⟨⟨⟨a1, a2⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩⟩, ⟨edges, dems⟩⟩
    simp only [RawMetricPlan.work_prod, RawMetricPlan.work_nat, RawMetricPlan.work_list, edEdges, edDems]; omega
  have hrenv : RawMetricPlan.work env ≤ env.1.2.2.length + env.2.length + 15 := by
    rcases env with ⟨⟨a1, a2, es⟩, cs⟩
    simp only [RawMetricPlan.work_prod, RawMetricPlan.work_nat, RawMetricPlan.work_list]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · rw [ClonePlan.work_prod (x, (fCur, PCur)), ClonePlan.work_prod (fCur, PCur),
      ClonePlan.work_list, ClonePlan.work_list, hf, hP]; dsimp only; omega
  · dsimp only [st]
    rw [ClonePlan.work_prod (x, (env, tape, (okFlag, tapePos, fCur, PCur))),
      ClonePlan.work_prod (env, (tape, (okFlag, tapePos, fCur, PCur))),
      ClonePlan.work_prod (tape, (okFlag, tapePos, fCur, PCur)),
      ClonePlan.work_prod (okFlag, (tapePos, fCur, PCur)),
      ClonePlan.work_prod (tapePos, (fCur, PCur)),
      ClonePlan.work_prod (fCur, PCur),
      ClonePlan.work_nat, ClonePlan.work_nat, ClonePlan.work_list, ClonePlan.work_list,
      ClonePlan.work_list, hf, hP]; dsimp only; omega
  · dsimp only [st]
    rw [RawMetricPlan.work_prod (x, (env, tape, (okFlag, tapePos, fCur, PCur))),
      RawMetricPlan.work_prod (env, (tape, (okFlag, tapePos, fCur, PCur))),
      RawMetricPlan.work_prod (tape, (okFlag, tapePos, fCur, PCur)),
      RawMetricPlan.work_prod (okFlag, (tapePos, fCur, PCur)),
      RawMetricPlan.work_prod (tapePos, (fCur, PCur)),
      RawMetricPlan.work_prod (fCur, PCur),
      RawMetricPlan.work_nat, RawMetricPlan.work_nat, RawMetricPlan.work_list, RawMetricPlan.work_list,
      RawMetricPlan.work_list, hf, hP]; dsimp only; omega

/-- Helper: `Integral.work` bound on `G*` in terms of `edNStar x, edMStar x, edRoundBits x`. -/
private theorem integral_work_le (d : ExactMCData) (mfT subT : ℕ)
    (snapParts : List Parts) (hsnap_len : snapParts.length = d.mStar) :
    let x := exactDataOf d mfT subT
    let env := buildStaticStar x
    let L := Nat.log 2 (d.n + d.m + d.U + 2) + 1
    Integral.work ((edRoundBits x, edMStar x), env.1, env.2, snapParts) ≤
      100000 * (d.n + d.m + 1) * L ^ 2 := by
  intro x env L
  have hp := exactDataOf_params d mfT subT
  have hnS : edNStar x = d.nStar := hp.2.2.2.2.2.2.2.2.1
  have hmS : edMStar x = d.mStar := hp.2.2.2.2.2.2.2.2.2.1
  have hrb : edRoundBits x = d.roundBits := hp.2.2.2.1
  obtain ⟨hL2, _, _, _, hrb_le⟩ := log_bounds_of_exactMCData d
  have hgn : env.1.1 = d.nStar := by unfold env buildStaticStar; exact hnS
  have hgm : env.1.2.1 = d.mStar := by unfold env buildStaticStar; exact hmS
  have hlog_nm : (d.nStar * (2 * d.mStar + 1) + 2 * d.mStar).log2 + 1 ≤ 6 * L := by
    obtain ⟨P, hP_eq⟩ : ∃ P, P = 2 ^ L := ⟨2 ^ L, rfl⟩
    have hpow : d.n + d.m + d.U + 2 ≤ P := hP_eq ▸ (Nat.lt_pow_succ_log_self (by decide) _).le
    have hP4 : 4 ≤ P := hP_eq ▸ (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hL2)
    have h1 : d.nStar * (2 * d.mStar + 1) + 2 * d.mStar ≤ 2 ^ (5 * L) := by
      have ha : d.nStar ≤ P := by unfold ExactMCData.nStar; omega
      have hb : 2 * d.mStar + 1 ≤ 6 * P := by unfold ExactMCData.mStar; omega
      have hmul := Nat.mul_le_mul ha hb
      have hP3 : 12 ≤ P ^ 3 :=
        (by norm_num : 12 ≤ 4 ^ 3).trans (Nat.pow_le_pow_left hP4 3)
      calc d.nStar * (2 * d.mStar + 1) + 2 * d.mStar
          ≤ P * (6 * P) + 6 * P := by omega
        _ ≤ 12 * P ^ 2 := by nlinarith
        _ ≤ P ^ 3 * P ^ 2 := Nat.mul_le_mul_right _ hP3
        _ = P ^ 5 := by ring
        _ = 2 ^ (5 * L) := by rw [hP_eq, ← pow_mul, Nat.mul_comm]
    rw [Nat.log2_eq_log_two]
    have := (Nat.log_mono_right h1).trans (by rw [Nat.log_pow (by decide)])
    omega
  unfold Integral.work Integral.graph Integral.edgeCount Integral.loopInput
    EulerWords.BinaryLoop.work EulerWords.BinaryPass.work ArcRowsWords.work
  dsimp only [Integral.bitCount, Integral.flow, Integral.graph]
  rw [hrb, hmS, hgn, hgm, hsnap_len]
  set M := (d.n + d.m + 1) * L ^ 2
  have hL_le : L ≤ L ^ 2 := by nlinarith
  have h1_le : 1 ≤ L ^ 2 := by nlinarith
  have hM1 : 1 ≤ M := Nat.mul_pos (Nat.succ_pos _) h1_le
  have hnm_le_M : d.n + d.m + 1 ≤ M := Nat.le_mul_of_pos_right _ h1_le
  have harc : ((d.nStar * (2 * d.mStar + 1) + 2 * d.mStar).log2 + 1) * (5 * (2 * d.mStar) + 18) +
      3 * (2 * d.mStar) + 11 + 10 * (2 * d.mStar) + 2 * d.nStar + 24 + 6 * d.mStar + 5 + 1 ≤
      600 * M := by
    have h1 := Nat.mul_le_mul hlog_nm (show 5 * (2 * d.mStar) + 18 ≤ 30 * (d.n + d.m + 1) by
      unfold ExactMCData.mStar; omega)
    have h1' : (6 * L) * (30 * (d.n + d.m + 1)) ≤ 180 * M := by
      calc (6 * L) * (30 * (d.n + d.m + 1))
          = 180 * ((d.n + d.m + 1) * L) := by ring
        _ ≤ 180 * M := Nat.mul_le_mul_left 180 (Nat.mul_le_mul_left _ hL_le)
    have h2 : 3 * (2 * d.mStar) + 11 + 10 * (2 * d.mStar) + 2 * d.nStar + 24 + 6 * d.mStar + 5 + 1 ≤
        100 * (d.n + d.m + 1) := by unfold ExactMCData.nStar ExactMCData.mStar; omega
    have h1b := h1.trans h1'
    have h2b := h2.trans (Nat.mul_le_mul_left 100 hnm_le_M)
    omega
  have hbp : d.roundBits * (6 * d.mStar + 5 * d.nStar + 13 * d.mStar + 26 + 4) + 3 ≤ 50000 * M := by
    have hinner : 6 * d.mStar + 5 * d.nStar + 13 * d.mStar + 26 + 4 ≤ 100 * (d.n + d.m + 1) := by
      unfold ExactMCData.nStar ExactMCData.mStar; omega
    have h1 : d.roundBits * (6 * d.mStar + 5 * d.nStar + 13 * d.mStar + 26 + 4) ≤
        (16 * L) * (100 * (d.n + d.m + 1)) := Nat.mul_le_mul hrb_le hinner
    have h1' : (16 * L) * (100 * (d.n + d.m + 1)) ≤ 1600 * M := by
      calc (16 * L) * (100 * (d.n + d.m + 1))
          = 1600 * ((d.n + d.m + 1) * L) := by ring
        _ ≤ 1600 * M := Nat.mul_le_mul_left 1600 (Nat.mul_le_mul_left _ hL_le)
    have h1b := h1.trans h1'
    omega
  have hmS_le : 3 * d.mStar + 5 ≤ 10 * M := by
    have h1 : 3 * d.mStar + 5 ≤ 10 * (d.n + d.m + 1) := by unfold ExactMCData.mStar; omega
    exact h1.trans (Nat.mul_le_mul_left 10 hnm_le_M)
  have hrhs : 100000 * (d.n + d.m + 1) * L ^ 2 = 100000 * M := by rw [Nat.mul_assoc]
  rw [hrhs]; omega

private theorem stage23Fn_fst_eq {mcRun : List ℕ × List ℕ → Output}
    (w : ExactData × List ℕ × List ℕ × List (ℕ × ℕ)) :
    (stage23Fn mcRun w).1 =
      let st0 : BoostState := (w.1, buildStaticStar w.1, w.2.1, (1, edMfTapeLen w.1, w.2.2.1, w.2.2.2))
      let cap0 := max (RawMetricPlan.measure st0).1 (RawMetricPlan.measure st0).2 + boostExtraCap w.1 w.2.1
      let res := Countdown.run (GuardedCountdown.flag boostFlag)
        (GuardedCountdown.next (boostStep mcRun)) (edBoostT w.1) ((edBoostT w.1, cap0, 0), st0)
      if res.1.2.2 = 0 ∧ res.2.2.2.2.1 = 1 ∧
          (verifyExactOut (res.2.1, res.2.2.2.2.2.2.1, res.2.2.2.2.2.2.2)).1 = 1
        then 1 else 0 := rfl

set_option maxHeartbeats 2400000 in
-- Long multi-stage boosting probability proof (~750 lines)
/-- Helper: failure probability bound (`≤ 1 / (n + m + 2)^a`) for `exactMinCostFn`. -/
private theorem exactMinCost_prob_bound (a : ℕ) (s : Setup) (A b : ℕ)
    (hsa : s.a = a + 3) (hCov : s.Covers A b)
    (mcRun : List ℕ × List ℕ → Output) (C_tape d_tape : ℕ)
    (hmc_sound : ∀ (x : MinCostInput) (xs : List ℕ),
      (mcRun (Code.encode (Value := ℕ) (PublicInput.encode x), xs)).1 = 1 →
        x.acceptsDual (mcRun (Code.encode (Value := ℕ) (PublicInput.encode x), xs)))
    (hmc_prob : ∀ (x : MinCostInput) (N : ℕ),
      C_tape * PublicInput.size x * (logScale x) ^ d_tape ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ (a + 3) ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            (mcRun (Code.encode (Value := ℕ) (PublicInput.encode x),
              bs.map (fun b => if b then 1 else 0))).1 = 1)
    (d : ExactMCData) :
    let mfT := mfTapeFor A b d
    let subT := subTapeFor C_tape d_tape d.n d.m d.U
    let N := totalTapeFor A b C_tape d_tape d
    let x := exactDataOf d mfT subT
    ∃ bad : List Bool → Prop,
      (tapeFraction N bad : ℝ) ≤ 1 / ((d.n + d.m + 2 : ℝ)) ^ a ∧
      ∀ bs : List Bool, bs.length = N → ¬ bad bs →
        (exactMinCostFn s mcRun (x, bs.map (fun b => if b then 1 else 0))).1 = 1 := by
  classical
  intro mfT subT N x
  have hp := exactDataOf_params d mfT subT
  have hn : edN x = d.n := hp.1
  have hm : edM x = d.m := hp.2.1
  have hbt : edBoostT x = d.boostRounds := hp.2.2.2.2.2.1
  have hmfT_eq : edMfTapeLen x = mfT := hp.2.2.2.2.2.2.1
  have hsubT_eq : edSubTapeLen x = subT := hp.2.2.2.2.2.2.2.1
  have hnS : edNStar x = d.nStar := hp.2.2.2.2.2.2.2.2.1
  have hmS : edMStar x = d.mStar := hp.2.2.2.2.2.2.2.2.2.1
  have hN_ge : mfT ≤ N := Nat.le_add_right _ _
  obtain ⟨hds_sum, hds_pos, _⟩ := demScan_spec d mfT subT
  change ((demScan x).1.1 : ℤ) - ((demScan x).1.2 : ℤ) = ∑ v, d.dem v at hds_sum
  change (demScan x).2.1 = d.posDemSum at hds_pos
  by_cases htriv : (demScan x).1.1 ≠ (demScan x).1.2 ∨ d.n = 0 ∨ d.m = 0
  · refine ⟨fun _ => False, ?_, fun bs _ _ => ?_⟩
    · have hz : tapeFraction N (fun _ => False) = 0 := by unfold tapeFraction; simp
      rw [hz]; simp; positivity
    · dsimp only [exactMinCostFn]
      rcases htriv with h1 | h2 | h3
      · rw [if_pos h1]
      · by_cases h1 : (demScan x).1.1 ≠ (demScan x).1.2
        · rw [if_pos h1]
        · rw [if_neg h1, if_pos (by omega : edN x = 0)]
      · by_cases h1 : (demScan x).1.1 ≠ (demScan x).1.2
        · rw [if_pos h1]
        · by_cases h2 : edN x = 0
          · rw [if_neg h1, if_pos h2]
          · rw [if_neg h1, if_neg h2, if_pos (by omega : edM x = 0)]
            split_ifs <;> rfl
  · push Not at htriv
    obtain ⟨hbal_eq, hn_pos, hm_pos⟩ := htriv
    have hsum0 : ∑ v : Fin d.n, d.dem v = 0 := by omega
    let boolToFin2 : Bool → Fin 2 := fun b => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
    have hbtf_val : ∀ b : Bool, (boolToFin2 b).val = if b then 1 else 0 := fun b => by
      cases b <;> rfl
    have hfin2_eq : ∀ b : Fin 2, boolToFin2 (finTwoEquiv b) = b := fun b => by
      fin_cases b <;> rfl
    let badMF : List Bool → Prop := fun p =>
      BlockFlow.MaxFlow.Return.result (instanceOf d.feasNetwork)
        (s.result (instanceOf d.feasNetwork) (p.map boolToFin2)) = none
    have hbadMF_frac : (tapeFraction mfT badMF : ℝ) ≤ 1 / ((d.n + d.m + 2 : ℝ)) ^ (a + 3) := by
      have hmf_prob := s.failure_full A b hCov (instanceOf d.feasNetwork)
      have heq : tapeFraction mfT badMF =
          (Engine.Independent.Law.uniform (Fin 2)).probability mfT
            (fun xs => BlockFlow.MaxFlow.Return.result (instanceOf d.feasNetwork)
              (s.result (instanceOf d.feasNetwork) xs) = none) := by
        rw [BlockFlow.MaxFlow.Public.tape_probability]
        unfold tapeFraction Engine.Independent.Law.indicator
        congr 1
        rw [Finset.card_filter]; push_cast
        refine Finset.sum_congr rfl fun b _ => ?_
        have heq_p : badMF ((List.ofFn b).map finTwoEquiv) ↔
            BlockFlow.MaxFlow.Return.result (instanceOf d.feasNetwork)
              (s.result (instanceOf d.feasNetwork) (List.ofFn b)) = none := by
          simp only [badMF, List.map_map, Function.comp_def, hfin2_eq, List.map_id, List.map_id']
        by_cases h : BlockFlow.MaxFlow.Return.result (instanceOf d.feasNetwork)
            (s.result (instanceOf d.feasNetwork) (List.ofFn b)) = none
        · rw [if_pos (heq_p.mpr h), if_pos h]
        · rw [if_neg (mt heq_p.mp h), if_neg h]
      rw [heq]
      have hprobR : ((Engine.Independent.Law.uniform (Fin 2)).probability mfT
          (fun xs => BlockFlow.MaxFlow.Return.result (instanceOf d.feasNetwork)
            (s.result (instanceOf d.feasNetwork) xs) = none) : ℝ) ≤
          1 / (((instanceOf d.feasNetwork).m : ℝ) + 1) ^ (a + 3) := by
        dsimp only [mfT, mfTapeFor]
        rw [← hsa]
        have hcast := Rat.cast_le (K := ℝ).mpr hmf_prob
        push_cast at hcast
        exact hcast
      refine hprobR.trans ?_
      apply one_div_le_one_div_of_le (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      have hmn : d.n + d.m + 2 ≤ (instanceOf d.feasNetwork).m + 1 := by
        dsimp only [instanceOf, ExactMCData.feasNetwork]; omega
      exact_mod_cast hmn
    let env := buildStaticStar x
    let st1Of : List Bool → ℕ × List ℕ × List (ℕ × ℕ) := fun p =>
      stage1Fn s (x, (p.map fun b => if b then 1 else 0), d.posDemSum)
    let traceState : ∀ t : ℕ, List Bool → GuardedCountdown.Frame BoostState := fun t p =>
      let st1 := st1Of (p.take mfT)
      let tape := p.map fun b => if b then 1 else 0
      let st0 : BoostState := (x, env, tape, (1, mfT, st1.2.1, st1.2.2))
      let stats := RawMetricPlan.measure st0
      let cap := max stats.1 stats.2 + boostExtraCap x tape
      Countdown.run (GuardedCountdown.flag boostFlag)
        (GuardedCountdown.next (boostStep mcRun)) t ((d.boostRounds, cap, 0), st0)
    let badSubAt : Fin d.boostRounds → List Bool → List Bool → Prop := fun t p slice =>
      let fr := traceState t.val p
      let fCur := fr.2.2.2.2.2.2.1
      let PCur := fr.2.2.2.2.2.2.2
      let f : Fin d.mStar → ℤ := fun e => (fCur.getD e.val 0 : ℤ)
      let P : Fin d.nStar → ℤ := fun v => sVal (PCur.getD v.val (0, 0))
      if _h : d.FeasibleStarZ f ∧ d.costStarInt f ≤ (d.m * d.U ^ 2 : ℤ) ∧
          ∀ v : Fin d.nStar, (P v).natAbs ≤ d.Mbig * d.Qp then
        (mcRun (buildSubRaw (x, fCur, PCur), slice.map fun b => if b then 1 else 0)).1 ≠ 1
      else False
    have hbadSub_frac : ∀ (t : Fin d.boostRounds) (p : List Bool),
        (tapeFraction subT (badSubAt t p) : ℝ) ≤ 1 / ((subRBound d.n d.m d.U : ℝ)) ^ (a + 3) := by
      intro t p
      dsimp only [badSubAt]
      set fr := traceState t.val p
      set fCur := fr.2.2.2.2.2.2.1
      set PCur := fr.2.2.2.2.2.2.2
      set f : Fin d.mStar → ℤ := fun e => (fCur.getD e.val 0 : ℤ)
      set P : Fin d.nStar → ℤ := fun v => sVal (PCur.getD v.val (0, 0))
      split_ifs with hinv
      · obtain ⟨hf_feas, hf_cost, hP_bnd⟩ := hinv
        let B_in : MinCostInput :=
          ⟨d.boostMinCostData f P, d.boostMinCostData_valid hf_feas
            (d.restrict_of_costStarInt_le hf_feas hf_cost).1 hP_bnd⟩
        have hraw_eq : buildSubRaw (x, fCur, PCur) =
            Code.encode (Value := ℕ) (PublicInput.encode B_in) :=
          buildSubRaw_eq d mfT subT fCur PCur f P (fun _ => rfl)
            (orig_bounds_of_cost_le d hf_feas hf_cost) (fun _ => rfl)
        have hR_eq : PublicInput.R B_in = subRBound d.n d.m d.U :=
          boostMinCostData_R_eq d f P
        have hneed : C_tape * PublicInput.size B_in * (logScale B_in) ^ d_tape ≤ subT := by
          unfold subT subTapeFor logScale
          rw [hR_eq]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (boostMinCostData_size_le d f P _))
        obtain ⟨badB, hbadB_le, hbadB_ok⟩ := hmc_prob B_in subT hneed
        have hmono : tapeFraction subT
            (fun slice => (mcRun (buildSubRaw (x, fCur, PCur),
              slice.map fun b => if b then 1 else 0)).1 ≠ 1) ≤ tapeFraction subT badB :=
          tapeFraction_mono fun slice hsl hne => by
            by_contra hnb
            have h1 := hbadB_ok slice hsl hnb
            rw [← hraw_eq] at h1
            exact hne h1
        have hRcast : (PublicInput.R B_in : ℝ) = (subRBound d.n d.m d.U : ℝ) := by exact_mod_cast hR_eq
        exact (Rat.cast_le.mpr hmono).trans (hRcast ▸ hbadB_le)
      · have hz : tapeFraction subT (fun _ => False) = 0 := by unfold tapeFraction; simp
        rw [hz, Rat.cast_zero]; positivity
    let bad : List Bool → Prop := fun bs =>
      badMF (bs.take mfT) ∨
      ∃ t : Fin d.boostRounds,
        badSubAt t (bs.take (mfT + t.val * subT))
          ((bs.drop (mfT + t.val * subT)).take subT)
    have hN_def : N = mfT + d.boostRounds * subT := rfl
    refine ⟨bad, ?_, ?_⟩
    · have h1 : (tapeFraction N (fun bs => badMF (bs.take mfT)) : ℝ) ≤
          1 / ((d.n + d.m + 2 : ℝ)) ^ (a + 3) := by
        have hN_eq : N = 0 + mfT + d.boostRounds * subT := by rw [hN_def, Nat.zero_add]
        rw [hN_eq]
        have := tapeFraction_adaptive_slice 0 mfT (d.boostRounds * subT)
          (fun _ s => badMF s) (1 / ((d.n + d.m + 2 : ℝ)) ^ (a + 3))
          (fun _ _ => hbadMF_frac)
        simpa only [List.drop_zero] using this
      have h2 : ∀ t : Fin d.boostRounds,
          (tapeFraction N (fun bs => badSubAt t (bs.take (mfT + t.val * subT))
            ((bs.drop (mfT + t.val * subT)).take subT)) : ℝ) ≤
            1 / ((subRBound d.n d.m d.U : ℝ)) ^ (a + 3) := fun t => by
        have hrem_eq : N = (mfT + t.val * subT) + subT +
            ((d.boostRounds - t.val - 1) * subT) := by
          have ht : t.val + 1 + (d.boostRounds - t.val - 1) = d.boostRounds := by
            have := t.isLt; omega
          calc N = mfT + d.boostRounds * subT := hN_def
            _ = mfT + (t.val + 1 + (d.boostRounds - t.val - 1)) * subT :=
                congrArg (fun k => mfT + k * subT) ht.symm
            _ = (mfT + t.val * subT) + subT + (d.boostRounds - t.val - 1) * subT := by ring
        rw [hrem_eq]
        exact tapeFraction_adaptive_slice (mfT + t.val * subT) subT
          ((d.boostRounds - t.val - 1) * subT) (badSubAt t)
          (1 / ((subRBound d.n d.m d.U : ℝ)) ^ (a + 3))
          (fun p _ => hbadSub_frac t p)
      have hsum_bad : (tapeFraction N bad : ℝ) ≤
          1 / ((d.n + d.m + 2 : ℝ)) ^ (a + 3) +
          (d.boostRounds : ℝ) / ((subRBound d.n d.m d.U : ℝ)) ^ (a + 3) := by
        calc (tapeFraction N bad : ℝ)
            ≤ (tapeFraction N (fun bs => badMF (bs.take mfT)) : ℝ) +
              (tapeFraction N (fun bs => ∃ t : Fin d.boostRounds,
                badSubAt t (bs.take (mfT + t.val * subT))
                  ((bs.drop (mfT + t.val * subT)).take subT)) : ℝ) := tapeFraction_or _ _
          _ ≤ 1 / ((d.n + d.m + 2 : ℝ)) ^ (a + 3) +
              ∑ t : Fin d.boostRounds,
                (tapeFraction N (fun bs => badSubAt t (bs.take (mfT + t.val * subT))
                  ((bs.drop (mfT + t.val * subT)).take subT)) : ℝ) :=
              add_le_add h1 (tapeFraction_union_fin _)
          _ ≤ 1 / ((d.n + d.m + 2 : ℝ)) ^ (a + 3) +
              ∑ _t : Fin d.boostRounds, (1 / ((subRBound d.n d.m d.U : ℝ)) ^ (a + 3)) :=
              add_le_add le_rfl (Finset.sum_le_sum fun t _ => h2 t)
          _ = 1 / ((d.n + d.m + 2 : ℝ)) ^ (a + 3) +
              (d.boostRounds : ℝ) / ((subRBound d.n d.m d.U : ℝ)) ^ (a + 3) := by
              simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      set K : ℝ := (d.n + d.m + 2 : ℝ)
      have hK2 : (2 : ℝ) ≤ K := by dsimp only [K]; norm_cast; omega
      have hKpos : (0 : ℝ) < K := by linarith
      have hterm1 : 1 / K ^ (a + 3) ≤ 1 / (2 * K ^ a) := by
        apply one_div_le_one_div_of_le (by positivity)
        rw [pow_add]
        have hK3 : (2 : ℝ) ≤ K ^ 3 :=
          (by norm_num : (2 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hK2 3)
        nlinarith [pow_nonneg hKpos.le a]
      have hterm2 : (d.boostRounds : ℝ) / ((subRBound d.n d.m d.U : ℝ)) ^ (a + 3) ≤
          1 / (2 * K ^ a) := by
        have hRge : 20 * K ^ 2 ≤ (subRBound d.n d.m d.U : ℝ) := by
          have h := Nat.cast_le (α := ℝ).mpr (subRBound_ge d.n d.m d.U)
          push_cast at h
          exact h
        have hTle : (d.boostRounds : ℝ) ≤ 2 * (subRBound d.n d.m d.U : ℝ) := by
          have : (d.boostRounds : ℝ) ≤ (subRBound d.n d.m d.U : ℝ) := by
            exact_mod_cast boostRounds_le_subRBound d
          linarith
        have hRpos : (0 : ℝ) < (subRBound d.n d.m d.U : ℝ) := by
          nlinarith only [hRge, hK2]
        have hK_le_R : K ≤ (subRBound d.n d.m d.U : ℝ) := by
          nlinarith only [hRge, hK2]
        have hRpow : 4 * K ^ a ≤ (subRBound d.n d.m d.U : ℝ) ^ (a + 2) := by
          rw [pow_add]
          have hKa : K ^ a ≤ (subRBound d.n d.m d.U : ℝ) ^ a := pow_le_pow_left₀ hKpos.le hK_le_R a
          have hR2 : (4 : ℝ) ≤ (subRBound d.n d.m d.U : ℝ) ^ 2 := by
            nlinarith only [hK_le_R, hK2]
          nlinarith only [hKa, hR2, pow_nonneg hKpos.le a]
        rw [div_le_div_iff₀ (pow_pos hRpos _) (by positivity)]
        calc (d.boostRounds : ℝ) * (2 * K ^ a)
            ≤ (2 * (subRBound d.n d.m d.U : ℝ)) * (2 * K ^ a) := by
              nlinarith only [hTle, pow_nonneg hKpos.le a]
          _ = (subRBound d.n d.m d.U : ℝ) * (4 * K ^ a) := by ring
          _ ≤ (subRBound d.n d.m d.U : ℝ) * (subRBound d.n d.m d.U : ℝ) ^ (a + 2) :=
              mul_le_mul_of_nonneg_left hRpow hRpos.le
          _ = 1 * (subRBound d.n d.m d.U : ℝ) ^ (a + 3) := by rw [one_mul, ← pow_succ']
      have hhalf : 1 / (2 * K ^ a) + 1 / (2 * K ^ a) = 1 / K ^ a := by ring
      linarith only [hsum_bad, hterm1, hterm2, hhalf]
    · intro bs hbs hnotbad
      have hnotMF : ¬ badMF (bs.take mfT) := fun h => hnotbad (Or.inl h)
      have hnotSub : ∀ t : Fin d.boostRounds,
          ¬ badSubAt t (bs.take (mfT + t.val * subT))
              ((bs.drop (mfT + t.val * subT)).take subT) :=
        fun t ht => hnotbad (Or.inr ⟨t, ht⟩)
      set tape := bs.map fun b => if b then 1 else 0
      dsimp only [exactMinCostFn]
      rw [if_neg (not_not.mpr hbal_eq), if_neg (by omega : ¬ edN x = 0), if_neg (by omega : ¬ edM x = 0)]
      have hmfSlice : sliceList (tape, 0, edMfTapeLen x) =
          ((bs.take mfT).map boolToFin2).map Fin.val := by
        rw [hmfT_eq]
        apply List.ext_getElem
        · simp [sliceList, tape, hbs, hN_ge]
        · intro i hi1 _
          have hi : i < mfT := by simpa [sliceList] using hi1
          simp only [sliceList, List.getElem_map, List.getElem_range, Nat.zero_add,
            List.getElem_take, tape, hbtf_val]
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
      have hbtake_len : ((bs.take mfT).map boolToFin2).length = mfT := by simp [hbs, hN_ge]
      let tr : Formalgo.Algorithms.MaxFlow.Trial (Setup.digits A b) :=
        ⟨d.feasNetwork, fun i =>
          ((bs.take mfT).map boolToFin2)[i.val]'(by rw [hbtake_len]; exact i.isLt)⟩
      have htr_bits : List.ofFn tr.bits = (bs.take mfT).map boolToFin2 := by
        apply List.ext_getElem (by simp [hbtake_len, hbs, hN_ge]; rfl)
        intro i hi1 _; simp [tr]
      have htr_data : tr.data = raw (instanceOf d.feasNetwork) ((bs.take mfT).map boolToFin2) := by
        rw [BlockFlow.MaxFlow.Public.code, htr_bits]
      have hcorr := s.correct A b hCov tr
      rw [htr_data] at hcorr
      have hnot_sbad : ¬ s.bad A b tr := by
        unfold Setup.bad; rw [htr_bits]; exact hnotMF
      have hmf_ok : (s.run (raw (instanceOf d.feasNetwork) ((bs.take mfT).map boolToFin2))).1 = 1 ∧
          d.feasNetwork.optimal
            (s.run (raw (instanceOf d.feasNetwork) ((bs.take mfT).map boolToFin2))).2.1
            (s.run (raw (instanceOf d.feasNetwork) ((bs.take mfT).map boolToFin2))).2.2.1
            (s.run (raw (instanceOf d.feasNetwork) ((bs.take mfT).map boolToFin2))).2.2.2 := by
        rcases hcorr with ⟨h1, hopt⟩ | ⟨_, hbad⟩
        · exact ⟨h1, hopt⟩
        · exact absurd hbad hnot_sbad
      set st1 := stage1Fn s (x, tape, (demScan x).2.1)
      have hst1_eq : st1 = st1Of (bs.take mfT) := by
        dsimp only [st1, st1Of, stage1Fn]
        rw [hds_pos, hmfSlice]
        have hmfSlice2 : sliceList ((bs.take mfT).map (fun b => if b then 1 else 0), 0, edMfTapeLen x) =
            ((bs.take mfT).map boolToFin2).map Fin.val := by
          rw [hmfT_eq]
          apply List.ext_getElem (by simp [sliceList, hbs, hN_ge])
          intro i hi1 _
          have hi : i < mfT := by simpa [sliceList] using hi1
          simp only [sliceList, List.getElem_map, List.getElem_range, Nat.zero_add, hbtf_val]
          rw [List.getD_eq_getElem _ _ (by simp [hbs, hN_ge]; omega), List.getElem_map]
        rw [hmfSlice2]
      have hst1_mf : s.run (buildFeasGraph x, sliceList (tape, 0, edMfTapeLen x)) =
          s.run (raw (instanceOf d.feasNetwork) ((bs.take mfT).map boolToFin2)) := by
        rw [buildFeasGraph_eq d mfT subT, hmfSlice]; rfl
      have hst1_ne0 : st1.1 ≠ 0 := by
        change (if (s.run (buildFeasGraph x, sliceList (tape, 0, edMfTapeLen x))).1 = 0 then 0
          else if (s.run (buildFeasGraph x, sliceList (tape, 0, edMfTapeLen x))).2.1 <
            (demScan x).2.1 then 1 else 2) ≠ 0
        rw [hst1_mf, hmf_ok.1]
        simp only [Nat.one_ne_zero, ↓reduceIte]
        split_ifs <;> omega
      rw [if_neg hst1_ne0]
      by_cases hst1_1 : st1.1 = 1
      · rw [if_pos hst1_1]
      · rw [if_neg hst1_1]
        have hmf_ge : d.posDemSum ≤
            (s.run (raw (instanceOf d.feasNetwork) ((bs.take mfT).map boolToFin2))).2.1 := by
          by_contra hlt; push Not at hlt
          apply hst1_1
          change (if (s.run (buildFeasGraph x, sliceList (tape, 0, edMfTapeLen x))).1 = 0 then 0
            else if (s.run (buildFeasGraph x, sliceList (tape, 0, edMfTapeLen x))).2.1 <
              (demScan x).2.1 then 1 else 2) = 1
          rw [hst1_mf, hmf_ok.1, hds_pos]
          simp only [Nat.one_ne_zero, ↓reduceIte, hlt]
        have hf0_orig_feas : d.Feasible (fun e => st1.2.1.getD e.val 0) := by
          have hfeas_mf := hmf_ok.2.2.1.1
          have hval_mf := hmf_ok.2.2.2.1
          have hge_mf : (d.posDemSum : ℤ) ≤
              d.feasNetwork.netIn (fun e =>
                (s.run (raw (instanceOf d.feasNetwork) ((bs.take mfT).map boolToFin2))).2.2.1.getD e.val 0)
                d.feasNetwork.sink := by
            rw [hval_mf]; exact_mod_cast hmf_ge
          have hf := d.feasible_of_feasNetwork_eq hsum0 hfeas_mf hge_mf
          convert hf using 1
          funext e
          change ((List.range (edMStar x)).map (fun i =>
            if i < edM x then (s.run (buildFeasGraph x, sliceList (tape, 0, edMfTapeLen x))).2.2.1.getD i 0
            else 0)).getD e.val 0 = _
          rw [List.getD_eq_getElem _ _ (by simp [hmS]; exact (d.eOrig e).isLt),
            List.getElem_map, List.getElem_range, hm, if_pos e.isLt, hst1_mf]
        have hf0_ext : ∀ e : Fin d.mStar, (st1.2.1.getD e.val 0 : ℤ) =
            d.extendFlow (fun e => st1.2.1.getD e.val 0) e := by
          intro e
          unfold ExactMCData.extendFlow
          change (((List.range (edMStar x)).map (fun i =>
            if i < edM x then (s.run (buildFeasGraph x, sliceList (tape, 0, edMfTapeLen x))).2.2.1.getD i 0
            else 0)).getD e.val 0 : ℤ) = _
          rw [List.getD_eq_getElem _ _ (by simp [hmS, e.isLt]), List.getElem_map, List.getElem_range, hm]
          split_ifs with h1
          · change ((s.run (buildFeasGraph x, sliceList (tape, 0, edMfTapeLen x))).2.2.1.getD e.val 0 : ℤ) =
              ((((List.range (edMStar x)).map (fun i =>
                if i < edM x then (s.run (buildFeasGraph x, sliceList (tape, 0, edMfTapeLen x))).2.2.1.getD i 0
                else 0)).getD e.val 0 : ℕ) : ℤ)
            conv_rhs =>
              rw [List.getD_eq_getElem _ _ (by simp [hmS, e.isLt]),
                List.getElem_map, List.getElem_range, hm, if_pos h1]
          · rfl
        have hf0_feas : d.FeasibleStarZ (fun e => (st1.2.1.getD e.val 0 : ℤ)) := by
          have heq : (fun e : Fin d.mStar => (st1.2.1.getD e.val 0 : ℤ)) =
              d.extendFlow (fun e => st1.2.1.getD e.val 0) := funext hf0_ext
          rw [heq]; exact (d.extendFlow_feasible hf0_orig_feas).1
        have hP0_zero : ∀ v : Fin d.nStar, sVal (st1.2.2.getD v.val (0, 0)) = 0 := by
          intro v
          change sVal (((List.range (edNStar x)).map (fun _ => (0, 0))).getD v.val (0, 0)) = 0
          rw [List.getD_eq_getElem _ _ (by simp [hnS, v.isLt]), List.getElem_map]
          rfl
        set st0 : BoostState := (x, env, tape, (1, edMfTapeLen x, st1.2.1, st1.2.2))
        set cap0 := max (RawMetricPlan.measure st0).1 (RawMetricPlan.measure st0).2 + boostExtraCap x tape
        set fr0 : GuardedCountdown.Frame BoostState := ((edBoostT x, cap0, 0), st0)
        let runAt : ℕ → GuardedCountdown.Frame BoostState := fun t =>
          Countdown.run (GuardedCountdown.flag boostFlag)
            (GuardedCountdown.next (boostStep mcRun)) t fr0
        have hrun_inv : ∀ t (ht : t ≤ d.boostRounds),
            let fr := runAt t
            let f_t : Fin d.mStar → ℤ := fun e => (fr.2.2.2.2.2.2.1.getD e.val 0 : ℤ)
            let P_t : Fin d.nStar → ℤ := fun v => sVal (fr.2.2.2.2.2.2.2.getD v.val (0, 0))
            fr.1.1 = d.boostRounds - t ∧
            fr.1.2.1 = cap0 ∧
            fr.1.2.2 = 0 ∧
            fr.2.1 = x ∧
            fr.2.2.1 = env ∧
            fr.2.2.2.1 = tape ∧
            fr.2.2.2.2.1 = 1 ∧
            fr.2.2.2.2.2.1 = mfT + t * subT ∧
            fr.2.2.2.2.2.2.1 = (traceState t (bs.take (mfT + t * subT))).2.2.2.2.2.2.1 ∧
            fr.2.2.2.2.2.2.2 = (traceState t (bs.take (mfT + t * subT))).2.2.2.2.2.2.2 ∧
            d.FeasibleStarZ f_t ∧
            d.costStarInt f_t ≤ (d.m * d.U ^ 2 : ℤ) ∧
            ((d.costStarInt f_t : ℝ) - d.dualStar (fun v => (P_t v : ℝ) / d.Qp)) - 1 / 3 ≤
              (1 / 4 : ℝ) ^ t * (2 * (d.m : ℝ) * (d.U : ℝ) ^ 2 - 1 / 3) := by
          have hboth : ∀ (t : ℕ) (ht : t ≤ d.boostRounds),
              ∀ (p : List Bool) (hp_pre : p.take (mfT + t * subT) = bs.take (mfT + t * subT))
                (hp_len : mfT + t * subT ≤ p.length),
              let tp := p.map fun b => if b then 1 else 0
              let s0p : BoostState := (x, env, tp, (1, mfT, st1.2.1, st1.2.2))
              let cp := max (RawMetricPlan.measure s0p).1 (RawMetricPlan.measure s0p).2 + boostExtraCap x tp
              let fr := Countdown.run (GuardedCountdown.flag boostFlag)
                (GuardedCountdown.next (boostStep mcRun)) t ((d.boostRounds, cp, 0), s0p)
              let f_t : Fin d.mStar → ℤ := fun e => (fr.2.2.2.2.2.2.1.getD e.val 0 : ℤ)
              let P_t : Fin d.nStar → ℤ := fun v => sVal (fr.2.2.2.2.2.2.2.getD v.val (0, 0))
              fr.1.1 = d.boostRounds - t ∧
              fr.1.2.1 = cp ∧
              fr.1.2.2 = 0 ∧
              fr.2.1 = x ∧
              fr.2.2.1 = env ∧
              fr.2.2.2.1 = tp ∧
              fr.2.2.2.2.1 = 1 ∧
              fr.2.2.2.2.2.1 = mfT + t * subT ∧
              (∀ (p2 : List Bool) (hp2_pre : p2.take (mfT + t * subT) = bs.take (mfT + t * subT))
                  (hp2_len : mfT + t * subT ≤ p2.length),
                let tp2 := p2.map fun b => if b then 1 else 0
                let s0p2 : BoostState := (x, env, tp2, (1, mfT, st1.2.1, st1.2.2))
                let cp2 := max (RawMetricPlan.measure s0p2).1 (RawMetricPlan.measure s0p2).2 + boostExtraCap x tp2
                let fr2 := Countdown.run (GuardedCountdown.flag boostFlag)
                  (GuardedCountdown.next (boostStep mcRun)) t ((d.boostRounds, cp2, 0), s0p2)
                fr.2.2.2.2.2.2 = fr2.2.2.2.2.2.2) ∧
              d.FeasibleStarZ f_t ∧
              d.costStarInt f_t ≤ (d.m * d.U ^ 2 : ℤ) ∧
              (∀ v : Fin d.nStar, (P_t v).natAbs ≤ d.Mbig * d.Qp) ∧
              ((d.costStarInt f_t : ℝ) - d.dualStar (fun v => (P_t v : ℝ) / d.Qp)) - 1 / 3 ≤
                (1 / 4 : ℝ) ^ t * (2 * (d.m : ℝ) * (d.U : ℝ) ^ 2 - 1 / 3) := by
            intro t
            induction t with
            | zero =>
              intro _ p _ _
              simp only [Countdown.run, Nat.sub_zero, Nat.zero_mul, Nat.add_zero]
              refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
                fun _ _ _ => trivial, hf0_feas, ?_, ?_, ?_⟩
              · have heq : (fun e : Fin d.mStar => (st1.2.1.getD e.val 0 : ℤ)) =
                    d.extendFlow (fun e => st1.2.1.getD e.val 0) := funext hf0_ext
                rw [heq, (d.extendFlow_feasible hf0_orig_feas).2.1]
                exact (d.flowCost_abs_le hf0_orig_feas.1).2
              · intro v; rw [hP0_zero v]; simp
              · have heq : (fun e : Fin d.mStar => (st1.2.1.getD e.val 0 : ℤ)) =
                    d.extendFlow (fun e => st1.2.1.getD e.val 0) := funext hf0_ext
                have hP0 : (fun v : Fin d.nStar => ((sVal (st1.2.2.getD v.val (0, 0)) : ℤ) : ℝ) / d.Qp) = 0 := by
                  funext v; rw [hP0_zero v]; simp
                rw [heq, hP0, pow_zero, one_mul]
                linarith [d.initial_gap_le hf0_orig_feas]
            | succ t ih =>
              intro ht p hp_pre hp_len
              have hle_t : mfT + t * subT ≤ mfT + (t + 1) * subT := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              have hp_pre_t : p.take (mfT + t * subT) = bs.take (mfT + t * subT) := by
                calc p.take (mfT + t * subT)
                    = (p.take (mfT + (t + 1) * subT)).take (mfT + t * subT) := by
                        rw [List.take_take, min_eq_left hle_t]
                  _ = (bs.take (mfT + (t + 1) * subT)).take (mfT + t * subT) := by rw [hp_pre]
                  _ = bs.take (mfT + t * subT) := by rw [List.take_take, min_eq_left hle_t]
              obtain ⟨hr_rem, hr_cap, hr_ab, hr_x, hr_env, hr_tp, hr_ok, hr_pos, hr_ind,
                hr_feas, hr_cost, hr_Pbnd, hr_gap⟩ := ih (by omega) p hp_pre_t (hle_t.trans hp_len)
              have hrun_succ : ∀ (flag : GuardedCountdown.Frame BoostState → ℕ)
                  (step : GuardedCountdown.Frame BoostState → GuardedCountdown.Frame BoostState)
                  (k : ℕ) (z : GuardedCountdown.Frame BoostState),
                  Countdown.run flag step (k + 1) z =
                    if flag (Countdown.run flag step k z) = 0 then
                      step (Countdown.run flag step k z)
                    else Countdown.run flag step k z := by
                intro fl stp k
                induction k with
                | zero => intro z; simp [Countdown.run]
                | succ k ihk =>
                  intro z
                  by_cases h0 : fl z = 0
                  · rw [Countdown.run, if_pos h0]
                    conv_rhs => rw [Countdown.run, if_pos h0]
                    exact ihk (stp z)
                  · rw [Countdown.run, if_neg h0]
                    conv_rhs => rw [Countdown.run, if_neg h0]
                    rw [if_neg h0]
              dsimp only
              rw [hrun_succ]
              set tp := p.map fun b => if b then 1 else 0
              set s0p : BoostState := (x, env, tp, (1, mfT, st1.2.1, st1.2.2))
              set cp := max (RawMetricPlan.measure s0p).1 (RawMetricPlan.measure s0p).2 + boostExtraCap x tp
              set fr := Countdown.run (GuardedCountdown.flag boostFlag)
                (GuardedCountdown.next (boostStep mcRun)) t ((d.boostRounds, cp, 0), s0p)
              have hfl0 : GuardedCountdown.flag boostFlag fr = 0 := by
                unfold GuardedCountdown.flag GuardedCountdown.aborted boostFlag
                rw [hr_ab, if_pos rfl, hr_ok]; rfl
              rw [if_pos hfl0]
              have hslice_eq : sliceList (tp, mfT + t * subT, subT) =
                  ((bs.drop (mfT + t * subT)).take subT).map (fun b => if b then 1 else 0) := by
                have hsub_eq : (p.drop (mfT + t * subT)).take subT =
                    (bs.drop (mfT + t * subT)).take subT := by
                  have h1 : (p.drop (mfT + t * subT)).take subT =
                      (p.take (mfT + (t + 1) * subT)).drop (mfT + t * subT) := by
                    rw [List.drop_take]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
                  have h2 : (bs.drop (mfT + t * subT)).take subT =
                      (bs.take (mfT + (t + 1) * subT)).drop (mfT + t * subT) := by
                    rw [List.drop_take]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
                  rw [h1, h2, hp_pre]
                rw [← hsub_eq]
                apply List.ext_getElem
                · have hlen_sub : subT ≤ p.length - (mfT + t * subT) := by
                    rw [Nat.add_mul, Nat.one_mul] at hp_len; omega
                  simp [sliceList, hlen_sub]
                · intro i hi1 _
                  have hi : i < subT := by simpa [sliceList] using hi1
                  have hltp : mfT + t * subT + i < p.length := by
                    rw [Nat.add_mul, Nat.one_mul] at hp_len; omega
                  simp only [sliceList, List.getElem_map, List.getElem_range, List.getElem_take,
                    List.getElem_drop, tp]
                  rw [List.getD_eq_getElem _ _ (by simp [hltp]), List.getElem_map]
              have hbst_pre : (bs.take (mfT + t * subT)).take mfT = bs.take mfT := by
                rw [List.take_take, min_eq_left (Nat.le_add_right mfT _)]
              have htr_same : fr.2.2.2.2.2.2 =
                  (traceState t (bs.take (mfT + t * subT))).2.2.2.2.2.2 := by
                have h1 := hr_ind (bs.take (mfT + t * subT))
                  (by rw [List.take_take, min_self])
                  (by simp [hbs]; dsimp only [N, mfT, subT, totalTapeFor]; have : t * subTapeFor C_tape d_tape d.n d.m d.U ≤ d.boostRounds * subTapeFor C_tape d_tape d.n d.m d.U :=
                    Nat.mul_le_mul_right _ (by omega); omega)
                dsimp only [traceState]
                rwa [hbst_pre, ← hst1_eq]
              have hmc_fl1 : (mcRun (buildSubRaw (x, fr.2.2.2.2.2.2.1, fr.2.2.2.2.2.2.2),
                  ((bs.drop (mfT + t * subT)).take subT).map (fun b => if b then 1 else 0))).1 = 1 := by
                have hnb := hnotSub ⟨t, ht⟩
                dsimp only [badSubAt] at hnb
                have hf1 : fr.2.2.2.2.2.2.1 = (traceState t (bs.take (mfT + t * subT))).2.2.2.2.2.2.1 :=
                  congrArg Prod.fst htr_same
                have hP1 : fr.2.2.2.2.2.2.2 = (traceState t (bs.take (mfT + t * subT))).2.2.2.2.2.2.2 :=
                  congrArg Prod.snd htr_same
                rw [← hf1, ← hP1, dif_pos ⟨hr_feas, hr_cost, hr_Pbnd⟩] at hnb
                exact of_not_not hnb
              have hBacc : MinCostInput.acceptsDual
                  ⟨d.boostMinCostData (fun e => (fr.2.2.2.2.2.2.1.getD e.val 0 : ℤ))
                      (fun v => sVal (fr.2.2.2.2.2.2.2.getD v.val (0, 0))),
                    d.boostMinCostData_valid hr_feas
                      (d.restrict_of_costStarInt_le hr_feas hr_cost).1 hr_Pbnd⟩
                  (mcRun (buildSubRaw (x, fr.2.2.2.2.2.2.1, fr.2.2.2.2.2.2.2),
                    ((bs.drop (mfT + t * subT)).take subT).map (fun b => if b then 1 else 0))) := by
                have hraw_eq : buildSubRaw (x, fr.2.2.2.2.2.2.1, fr.2.2.2.2.2.2.2) =
                    Code.encode (Value := ℕ) (PublicInput.encode
                      (⟨d.boostMinCostData (fun e => (fr.2.2.2.2.2.2.1.getD e.val 0 : ℤ))
                          (fun v => sVal (fr.2.2.2.2.2.2.2.getD v.val (0, 0))),
                        d.boostMinCostData_valid hr_feas
                          (d.restrict_of_costStarInt_le hr_feas hr_cost).1 hr_Pbnd⟩ : MinCostInput)) :=
                  buildSubRaw_eq d mfT subT fr.2.2.2.2.2.2.1 fr.2.2.2.2.2.2.2
                    (fun e => (fr.2.2.2.2.2.2.1.getD e.val 0 : ℤ))
                    (fun v => sVal (fr.2.2.2.2.2.2.2.getD v.val (0, 0)))
                    (fun _ => rfl) (orig_bounds_of_cost_le d hr_feas hr_cost) (fun _ => rfl)
                have hsd := hmc_sound ⟨d.boostMinCostData _ _, d.boostMinCostData_valid hr_feas
                  (d.restrict_of_costStarInt_le hr_feas hr_cost).1 hr_Pbnd⟩
                rw [← hraw_eq] at hsd
                exact hsd _ hmc_fl1
              obtain ⟨hyD, hfN_len, hfN_mem, hPN_len, hPN_mem, hPN_bnd, hfN_feas, hfN_cost, hN_gap⟩ :=
                boost_one_step_good d mfT subT hsum0 mcRun
                  fr.2.2.2.2.2.2.1 fr.2.2.2.2.2.2.2
                  (fun e => (fr.2.2.2.2.2.2.1.getD e.val 0 : ℤ))
                  (fun v => sVal (fr.2.2.2.2.2.2.2.getD v.val (0, 0)))
                  (fun _ => rfl) hr_feas hr_cost (fun _ => rfl) hr_Pbnd _ hBacc
              have hstep_eq : boostStep mcRun fr.2 =
                  (x, env, tp, (1, mfT + (t + 1) * subT,
                    (updateBoostOut (x, (fr.2.2.2.2.2.2.1, fr.2.2.2.2.2.2.2),
                      (if 0 < (mcRun (buildSubRaw (x, fr.2.2.2.2.2.2.1, fr.2.2.2.2.2.2.2),
                          ((bs.drop (mfT + t * subT)).take subT).map (fun b => if b then 1 else 0))).2.1
                        then (mcRun (buildSubRaw (x, fr.2.2.2.2.2.2.1, fr.2.2.2.2.2.2.2),
                          ((bs.drop (mfT + t * subT)).take subT).map (fun b => if b then 1 else 0))).2.1
                        else 1,
                       (mcRun (buildSubRaw (x, fr.2.2.2.2.2.2.1, fr.2.2.2.2.2.2.2),
                          ((bs.drop (mfT + t * subT)).take subT).map (fun b => if b then 1 else 0))).2.2.2,
                       Integral.output ((edRoundBits x, edMStar x), env.1, env.2,
                         dyadicSnapOut (x,
                           if 0 < (mcRun (buildSubRaw (x, fr.2.2.2.2.2.2.1, fr.2.2.2.2.2.2.2),
                             ((bs.drop (mfT + t * subT)).take subT).map (fun b => if b then 1 else 0))).2.1
                           then (mcRun (buildSubRaw (x, fr.2.2.2.2.2.2.1, fr.2.2.2.2.2.2.2),
                             ((bs.drop (mfT + t * subT)).take subT).map (fun b => if b then 1 else 0))).2.1
                           else 1,
                           (mcRun (buildSubRaw (x, fr.2.2.2.2.2.2.1, fr.2.2.2.2.2.2.2),
                             ((bs.drop (mfT + t * subT)).take subT).map (fun b => if b then 1 else 0))).2.2.1))))).1,
                    (updateBoostOut (x, (fr.2.2.2.2.2.2.1, fr.2.2.2.2.2.2.2),
                      (if 0 < (mcRun (buildSubRaw (x, fr.2.2.2.2.2.2.1, fr.2.2.2.2.2.2.2),
                          ((bs.drop (mfT + t * subT)).take subT).map (fun b => if b then 1 else 0))).2.1
                        then (mcRun (buildSubRaw (x, fr.2.2.2.2.2.2.1, fr.2.2.2.2.2.2.2),
                          ((bs.drop (mfT + t * subT)).take subT).map (fun b => if b then 1 else 0))).2.1
                        else 1,
                       (mcRun (buildSubRaw (x, fr.2.2.2.2.2.2.1, fr.2.2.2.2.2.2.2),
                          ((bs.drop (mfT + t * subT)).take subT).map (fun b => if b then 1 else 0))).2.2.2,
                       Integral.output ((edRoundBits x, edMStar x), env.1, env.2,
                         dyadicSnapOut (x,
                           if 0 < (mcRun (buildSubRaw (x, fr.2.2.2.2.2.2.1, fr.2.2.2.2.2.2.2),
                             ((bs.drop (mfT + t * subT)).take subT).map (fun b => if b then 1 else 0))).2.1
                           then (mcRun (buildSubRaw (x, fr.2.2.2.2.2.2.1, fr.2.2.2.2.2.2.2),
                             ((bs.drop (mfT + t * subT)).take subT).map (fun b => if b then 1 else 0))).2.1
                           else 1,
                           (mcRun (buildSubRaw (x, fr.2.2.2.2.2.2.1, fr.2.2.2.2.2.2.2),
                             ((bs.drop (mfT + t * subT)).take subT).map (fun b => if b then 1 else 0))).2.2.1))))).2)) := by
                unfold boostStep
                dsimp only
                rw [hr_x, hr_env, hr_tp, hr_ok, hr_pos, hsubT_eq, hslice_eq]
                have hok1 : (if 1 = 1 ∧ (mcRun (buildSubRaw (x, fr.2.2.2.2.2.2.1, fr.2.2.2.2.2.2.2),
                    List.map (fun b => if b = true then 1 else 0) (List.take subT (List.drop (mfT + t * subT) bs)))).1 = 1 ∧
                    0 < (mcRun (buildSubRaw (x, fr.2.2.2.2.2.2.1, fr.2.2.2.2.2.2.2),
                    List.map (fun b => if b = true then 1 else 0) (List.take subT (List.drop (mfT + t * subT) bs)))).2.1
                    then 1 else 0) = 1 := if_pos ⟨rfl, hmc_fl1, hyD⟩
                have hpos1 : mfT + t * subT + subT = mfT + (t + 1) * subT := by
                  rw [Nat.add_mul, Nat.one_mul]; omega
                rw [hok1, hpos1]
              have hacc_cap : GuardedCountdown.accepted (boostStep mcRun) fr := by
                unfold GuardedCountdown.accepted GuardedCountdown.cap
                rw [hr_cap, hstep_eq]
                have htap_le : mfT + (t + 1) * subT ≤ tp.length + (edBoostT x + 1) * edSubTapeLen x := by
                  simp only [tp, List.length_map]; exact Nat.le_add_right_of_le hp_len
                exact boostState_inputMetric_le x env tp 1 mfT st1.2.1 st1.2.2
                  1 (mfT + (t + 1) * subT) _ _ le_rfl htap_le
                  (by rw [hmS]; exact hfN_len)
                  (by rw [hp.2.2.2.2.2.2.2.2.2.2.1]; exact hfN_mem)
                  (by rw [hnS]; exact hPN_len)
                  (by rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1]; exact hPN_mem)
              unfold GuardedCountdown.next
              rw [if_pos hacc_cap, hstep_eq]
              refine ⟨?_, hr_cap, hr_ab, rfl, rfl, rfl, rfl, rfl, ?_, hfN_feas,
                hfN_cost.trans hr_cost, hPN_bnd, ?_⟩
              · change fr.1.1 - 1 = d.boostRounds - (t + 1); rw [hr_rem]; omega
              · intro p2 hp2_pre hp2_len
                have hp2_pre_t : p2.take (mfT + t * subT) = bs.take (mfT + t * subT) := by
                  calc p2.take (mfT + t * subT)
                      = (p2.take (mfT + (t + 1) * subT)).take (mfT + t * subT) := by
                          rw [List.take_take, min_eq_left hle_t]
                    _ = (bs.take (mfT + (t + 1) * subT)).take (mfT + t * subT) := by rw [hp2_pre]
                    _ = bs.take (mfT + t * subT) := by rw [List.take_take, min_eq_left hle_t]
                obtain ⟨_, hr2_cap, hr2_ab, hr2_x, hr2_env, hr2_tp, hr2_ok, hr2_pos, _, _, _, _, _⟩ :=
                  ih (by omega) p2 hp2_pre_t (hle_t.trans hp2_len)
                have hfr12 := hr_ind p2 hp2_pre_t (hle_t.trans hp2_len)
                set tp2 := p2.map fun b => if b then 1 else 0
                set s0p2 : BoostState := (x, env, tp2, (1, mfT, st1.2.1, st1.2.2))
                set cp2 := max (RawMetricPlan.measure s0p2).1 (RawMetricPlan.measure s0p2).2 + boostExtraCap x tp2
                set fr2 := Countdown.run (GuardedCountdown.flag boostFlag)
                  (GuardedCountdown.next (boostStep mcRun)) t ((d.boostRounds, cp2, 0), s0p2)
                have hfl02 : GuardedCountdown.flag boostFlag fr2 = 0 := by
                  unfold GuardedCountdown.flag GuardedCountdown.aborted boostFlag
                  rw [hr2_ab, if_pos rfl, hr2_ok]; rfl
                change _ =
                  (Countdown.run (GuardedCountdown.flag boostFlag)
                    (GuardedCountdown.next (boostStep mcRun)) (t + 1) ((d.boostRounds, cp2, 0), s0p2)).2.2.2.2.2.2
                rw [hrun_succ, if_pos hfl02]
                have hslice_eq2 : sliceList (tp2, mfT + t * subT, subT) =
                    ((bs.drop (mfT + t * subT)).take subT).map (fun b => if b then 1 else 0) := by
                  have hsub_eq : (p2.drop (mfT + t * subT)).take subT =
                      (bs.drop (mfT + t * subT)).take subT := by
                    have h1 : (p2.drop (mfT + t * subT)).take subT =
                        (p2.take (mfT + (t + 1) * subT)).drop (mfT + t * subT) := by
                      rw [List.drop_take]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
                    have h2 : (bs.drop (mfT + t * subT)).take subT =
                        (bs.take (mfT + (t + 1) * subT)).drop (mfT + t * subT) := by
                      rw [List.drop_take]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
                    rw [h1, h2, hp2_pre]
                  rw [← hsub_eq]
                  apply List.ext_getElem
                  · have hlen_sub : subT ≤ p2.length - (mfT + t * subT) := by
                      rw [Nat.add_mul, Nat.one_mul] at hp2_len; omega
                    simp [sliceList, hlen_sub]
                  · intro i hi1 _
                    have hi : i < subT := by simpa [sliceList] using hi1
                    have hltp : mfT + t * subT + i < p2.length := by
                      rw [Nat.add_mul, Nat.one_mul] at hp2_len; omega
                    simp only [sliceList, List.getElem_map, List.getElem_range, List.getElem_take,
                      List.getElem_drop, tp2]
                    rw [List.getD_eq_getElem _ _ (by simp [hltp]), List.getElem_map]
                have hf12 : fr2.2.2.2.2.2.2.1 = fr.2.2.2.2.2.2.1 := (congrArg Prod.fst hfr12).symm
                have hP12 : fr2.2.2.2.2.2.2.2 = fr.2.2.2.2.2.2.2 := (congrArg Prod.snd hfr12).symm
                have hstep_eq2 : boostStep mcRun fr2.2 =
                    (x, env, tp2, (1, mfT + (t + 1) * subT,
                      (boostStep mcRun fr.2).2.2.2.2.2.1, (boostStep mcRun fr.2).2.2.2.2.2.2)) := by
                  rw [hstep_eq]
                  unfold boostStep; dsimp only
                  rw [hr2_x, hr2_env, hr2_tp, hr2_ok, hr2_pos, hsubT_eq, hslice_eq2, hf12, hP12]
                  have hok1 : (if 1 = 1 ∧ (mcRun (buildSubRaw (x, fr.2.2.2.2.2.2.1, fr.2.2.2.2.2.2.2),
                      List.map (fun b => if b = true then 1 else 0) (List.take subT (List.drop (mfT + t * subT) bs)))).1 = 1 ∧
                      0 < (mcRun (buildSubRaw (x, fr.2.2.2.2.2.2.1, fr.2.2.2.2.2.2.2),
                      List.map (fun b => if b = true then 1 else 0) (List.take subT (List.drop (mfT + t * subT) bs)))).2.1
                      then 1 else 0) = 1 := if_pos ⟨rfl, hmc_fl1, hyD⟩
                  have hpos1 : mfT + t * subT + subT = mfT + (t + 1) * subT := by
                    rw [Nat.add_mul, Nat.one_mul]; omega
                  rw [hok1, hpos1]
                have hacc_cap2 : GuardedCountdown.accepted (boostStep mcRun) fr2 := by
                  unfold GuardedCountdown.accepted GuardedCountdown.cap
                  rw [hr2_cap, hstep_eq2, hstep_eq]
                  have htap_le : mfT + (t + 1) * subT ≤ tp2.length + (edBoostT x + 1) * edSubTapeLen x := by
                    simp only [tp2, List.length_map]; exact Nat.le_add_right_of_le hp2_len
                  exact boostState_inputMetric_le x env tp2 1 mfT st1.2.1 st1.2.2
                    1 (mfT + (t + 1) * subT) _ _ le_rfl htap_le
                    (by rw [hmS]; exact hfN_len)
                    (by rw [hp.2.2.2.2.2.2.2.2.2.2.1]; exact hfN_mem)
                    (by rw [hnS]; exact hPN_len)
                    (by rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1]; exact hPN_mem)
                change _ = (GuardedCountdown.next (boostStep mcRun) fr2).2.2.2.2.2.2
                unfold GuardedCountdown.next
                rw [if_pos hacc_cap2, hstep_eq2, hstep_eq]
              · rw [pow_succ']
                have hmul := mul_le_mul_of_nonneg_left hr_gap (by norm_num : (0 : ℝ) ≤ 1 / 4)
                linarith only [hmul, hN_gap]
          intro t ht
          have hN_t : mfT + t * subT ≤ bs.length := by
            rw [hbs]; dsimp only [N, mfT, subT, totalTapeFor]
            exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, h12⟩ := hboth t ht bs rfl hN_t
          have hbst_pre : (bs.take (mfT + t * subT)).take mfT = bs.take mfT := by
            rw [List.take_take, min_eq_left (Nat.le_add_right mfT _)]
          have htr_eq := h9 (bs.take (mfT + t * subT))
            (by rw [List.take_take, min_self]) (by simp [hN_t])
          dsimp only [runAt, fr0, st0, cap0]
          rw [hbt, hmfT_eq]
          refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_, h10, h11, h12⟩
          · dsimp only [traceState]; rw [hbst_pre, ← hst1_eq]; exact congrArg Prod.fst htr_eq
          · dsimp only [traceState]; rw [hbst_pre, ← hst1_eq]; exact congrArg Prod.snd htr_eq
        obtain ⟨_, _, hrT_ab, hrT_x, _, _, hrT_ok, _, _, _, hrT_feas, hrT_cost, hrT_gap⟩ :=
          hrun_inv d.boostRounds le_rfl
        have hgap_lt :
            (d.costStarInt (fun e => ((runAt d.boostRounds).2.2.2.2.2.2.1.getD e.val 0 : ℤ)) : ℝ) -
            d.dualStar (fun v => (sVal ((runAt d.boostRounds).2.2.2.2.2.2.2.getD v.val (0, 0)) : ℝ) / d.Qp) < 1 := by
          have h4pow : (4 * d.m * d.U ^ 2 + 4 : ℝ) ≤ (4 : ℝ) ^ d.boostRounds := by
            have hlog := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (4 * d.m * d.U ^ 2 + 4)
            have h2 : 2 ^ (Nat.log 2 (4 * d.m * d.U ^ 2 + 4) + 1) ≤ 4 ^ d.boostRounds :=
              calc 2 ^ (Nat.log 2 (4 * d.m * d.U ^ 2 + 4) + 1)
                  ≤ 2 ^ (2 * d.boostRounds) :=
                    Nat.pow_le_pow_right (by decide) (by unfold ExactMCData.boostRounds; omega)
                _ = (2 ^ 2) ^ d.boostRounds := pow_mul 2 2 d.boostRounds
                _ = 4 ^ d.boostRounds := rfl
            exact_mod_cast hlog.le.trans h2
          have h4pos : (0 : ℝ) < (4 : ℝ) ^ d.boostRounds := by positivity
          rw [show (1 / 4 : ℝ) ^ d.boostRounds = 1 / (4 : ℝ) ^ d.boostRounds by
            rw [one_div, inv_pow, one_div]] at hrT_gap
          have hbound : (1 / (4 : ℝ) ^ d.boostRounds) * (2 * (d.m : ℝ) * (d.U : ℝ) ^ 2 - 1 / 3) ≤ 1 / 2 := by
            rw [one_div, inv_mul_le_iff₀ h4pos]; linarith only [h4pow]
          linarith only [hrT_gap, hbound]
        have hexact := d.exact_optimal_of_star_gap_lt_one hrT_feas hrT_cost
          (fun v => (sVal ((runAt d.boostRounds).2.2.2.2.2.2.2.getD v.val (0, 0)) : ℝ) / d.Qp) hgap_lt
        have hv1 : (verifyExactOut (x, (runAt d.boostRounds).2.2.2.2.2.2.1,
            (runAt d.boostRounds).2.2.2.2.2.2.2)).1 = 1 := by
          rw [(verifyExactOut_iff d mfT subT _ _).1]
          have hfun_eq : (fun e : Fin d.m => (runAt d.boostRounds).2.2.2.2.2.2.1.getD e.val 0) =
              (fun e : Fin d.m => ((runAt d.boostRounds).2.2.2.2.2.2.1.getD (d.eOrig e).val 0 : ℤ).toNat) := by
            funext e; simp [ExactMCData.eOrig]
          have hP_eq : (fun v : Fin d.n =>
              (sVal ((runAt d.boostRounds).2.2.2.2.2.2.2.getD v.val (0, 0)) : ℝ) / d.Qp) =
              (fun v : Fin d.n =>
                (sVal ((runAt d.boostRounds).2.2.2.2.2.2.2.getD (d.vOrig v).val (0, 0)) : ℝ) / d.Qp) := by
            funext v; rfl
          rw [hfun_eq, hP_eq]
          exact ⟨hexact.1, hexact.2.1⟩
        rw [stage23Fn_fst_eq]
        dsimp only
        have hres_eq : Countdown.run (GuardedCountdown.flag boostFlag)
            (GuardedCountdown.next (boostStep mcRun)) (edBoostT x) fr0 = runAt d.boostRounds := by
          dsimp only [runAt]; rw [hbt]
        have hst0_eq : (x, buildStaticStar x, tape, (1, edMfTapeLen x, st1.2.1, st1.2.2)) = st0 := rfl
        have hcap0_eq : max (RawMetricPlan.measure st0).1 (RawMetricPlan.measure st0).2 + boostExtraCap x tape = cap0 := rfl
        rw [hst0_eq, hcap0_eq]
        change (if (Countdown.run (GuardedCountdown.flag boostFlag)
            (GuardedCountdown.next (boostStep mcRun)) (edBoostT x) fr0).1.2.2 = 0 ∧
            (Countdown.run (GuardedCountdown.flag boostFlag)
            (GuardedCountdown.next (boostStep mcRun)) (edBoostT x) fr0).2.2.2.2.1 = 1 ∧
            (verifyExactOut ((Countdown.run (GuardedCountdown.flag boostFlag)
            (GuardedCountdown.next (boostStep mcRun)) (edBoostT x) fr0).2.1,
            (Countdown.run (GuardedCountdown.flag boostFlag)
            (GuardedCountdown.next (boostStep mcRun)) (edBoostT x) fr0).2.2.2.2.2.2.1,
            (Countdown.run (GuardedCountdown.flag boostFlag)
            (GuardedCountdown.next (boostStep mcRun)) (edBoostT x) fr0).2.2.2.2.2.2.2)).1 = 1
          then 1 else 0) = 1
        rw [hres_eq, hrT_ab, hrT_ok, hrT_x, hv1]; simp

set_option maxHeartbeats 2400000 in
-- Long multi-stage boosting cost proof (~620 lines)
/-- Helper: near-linear cost bound on every length-`N` binary tape for `exactMinCostRegion`. -/
private theorem exactMinCost_cost_bound (s : Setup) (A b : ℕ) (hCov : s.Covers A b)
    (mcRun : List ℕ × List ℕ → Output) (mcReg : VerifiedRegion mcRun)
    (C_tape d_tape C_mc d_mc C_mf d_mf : ℕ)
    (hmc_sound : ∀ (x : MinCostInput) (xs : List ℕ),
      (mcRun (Code.encode (Value := ℕ) (PublicInput.encode x), xs)).1 = 1 →
        x.acceptsDual (mcRun (Code.encode (Value := ℕ) (PublicInput.encode x), xs)))
    (hmc_cost : ∀ (x : MinCostInput) (xs : List ℕ),
      mcReg.plan.cost (Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
        C_mc * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_mc)
    (hmf_bnd : ∀ (G : BlockFlow.MaxFlow.Input),
      Setup.length A b G ≤ (G.m + 1) * (C_mf * (BlockFlow.MaxFlow.Pack.labelBits G + 1) ^ d_mf) ∧
      ∀ (xs : List (Fin 2)), xs.length = Setup.length A b G →
        1 * total s.region.plan.cost (raw G xs) ≤
          (G.m + 1) * (C_mf * (BlockFlow.MaxFlow.Pack.labelBits G + 1) ^ d_mf))
    (d : ExactMCData) (bs : List (Fin 2)) (hbs : bs.length = totalTapeFor A b C_tape d_tape d) :
    let d_loop := max (max d_mf (d_tape + 2)) (d_tape + d_mc + 2)
    let d_cost := d_loop + 1
    let C_tape_eff := max C_tape 1
    let C_sub_poly := 100 * C_tape_eff * 30 ^ d_tape
    let C_mf_poly := 4 * C_mf * 12 ^ d_mf
    let C_tot_tape := C_mf_poly + 12 * C_sub_poly + 100
    let C_step_mc := (C_mc + 1) * (100 + C_sub_poly) * 30 ^ d_mc
    let C_cost := 200 * (C_tot_tape + C_step_mc + C_mf_poly + 200000)
    (exactMinCostRegion s mcReg).plan.cost
        (exactDataOf d (mfTapeFor A b d) (subTapeFor C_tape d_tape d.n d.m d.U), bs.map Fin.val) ≤
      C_cost * (d.n + d.m + 1) * (Nat.log 2 (d.n + d.m + d.U + 2) + 1) ^ d_cost := by
  intro d_loop d_cost C_tape_eff C_sub_poly C_mf_poly C_tot_tape C_step_mc C_cost
  set mfT := mfTapeFor A b d
  set subT := subTapeFor C_tape d_tape d.n d.m d.U
  set N := totalTapeFor A b C_tape d_tape d
  set x := exactDataOf d mfT subT
  set L := Nat.log 2 (d.n + d.m + d.U + 2) + 1
  set tape := bs.map Fin.val
  have htape_len : tape.length = N := by simp [tape, hbs]
  have hp := exactDataOf_params d mfT subT
  have hn : edN x = d.n := hp.1
  have hm : edM x = d.m := hp.2.1
  have hbt : edBoostT x = d.boostRounds := hp.2.2.2.2.2.1
  have hmfT_eq : edMfTapeLen x = mfT := hp.2.2.2.2.2.2.1
  have hsubT_eq : edSubTapeLen x = subT := hp.2.2.2.2.2.2.2.1
  have hnS : edNStar x = d.nStar := hp.2.2.2.2.2.2.2.2.1
  have hmS : edMStar x = d.mStar := hp.2.2.2.2.2.2.2.2.2.1
  have hN_ge : mfT ≤ N := Nat.le_add_right _ _
  obtain ⟨hds_sum, hds_pos, _⟩ := demScan_spec d mfT subT
  change ((demScan x).1.1 : ℤ) - ((demScan x).1.2 : ℤ) = ∑ v, d.dem v at hds_sum
  change (demScan x).2.1 = d.posDemSum at hds_pos
  obtain ⟨hL2, hclog_subR, hlab, hboost, _⟩ := log_bounds_of_exactMCData d
  have hL1 : 1 ≤ L := by omega
  have hL_pow : ∀ k, k ≤ d_cost → L ^ k ≤ L ^ d_cost := fun k hk =>
    Nat.pow_le_pow_right hL1 hk
  have hsubSize_le : subSizeBound d.n d.m ≤ 50 * (d.n + d.m + 1) := by
    unfold subSizeBound solverSize
    have hsq : Nat.sqrt (5 / 1) ≤ 2 :=
      Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide : 5 / 1 < 3 * 3))
    nlinarith
  have hmfT_le : mfT ≤ C_mf_poly * (d.n + d.m + 1) * L ^ d_mf := by
    have hb1 := (hmf_bnd (instanceOf d.feasNetwork)).1
    dsimp only [mfT, mfTapeFor]
    have hm1 : (instanceOf d.feasNetwork).m + 1 ≤ 3 * (d.n + d.m + 1) := by
      dsimp only [instanceOf, ExactMCData.feasNetwork]; omega
    calc Setup.length A b (instanceOf d.feasNetwork)
        ≤ ((instanceOf d.feasNetwork).m + 1) *
            (C_mf * (BlockFlow.MaxFlow.Pack.labelBits (instanceOf d.feasNetwork) + 1) ^ d_mf) := hb1
      _ ≤ (3 * (d.n + d.m + 1)) * (C_mf * (12 * L) ^ d_mf) :=
          Nat.mul_le_mul hm1 (Nat.mul_le_mul_left C_mf (Nat.pow_le_pow_left hlab d_mf))
      _ = (3 * C_mf * 12 ^ d_mf) * (d.n + d.m + 1) * L ^ d_mf := by rw [mul_pow]; ring
      _ ≤ C_mf_poly * (d.n + d.m + 1) * L ^ d_mf := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
          dsimp only [C_mf_poly]; exact Nat.mul_le_mul_right _ (by omega)
  have hsubT_le : subT ≤ C_sub_poly * (d.n + d.m + 1) * L ^ d_tape := by
    dsimp only [subT, subTapeFor]
    calc C_tape * subSizeBound d.n d.m * (Nat.clog 2 (subRBound d.n d.m d.U) + 1) ^ d_tape
        ≤ C_tape_eff * (50 * (d.n + d.m + 1)) * (30 * L) ^ d_tape :=
          Nat.mul_le_mul (Nat.mul_le_mul (le_max_left _ _) hsubSize_le)
            (Nat.pow_le_pow_left hclog_subR d_tape)
      _ = (50 * C_tape_eff * 30 ^ d_tape) * (d.n + d.m + 1) * L ^ d_tape := by rw [mul_pow]; ring
      _ ≤ C_sub_poly * (d.n + d.m + 1) * L ^ d_tape := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
          dsimp only [C_sub_poly]; exact Nat.mul_le_mul_right _ (by omega)
  have htotT_loop : N ≤ C_tot_tape * (d.n + d.m + 1) * L ^ d_loop := by
    have h1 : mfT ≤ C_mf_poly * (d.n + d.m + 1) * L ^ d_loop :=
      hmfT_le.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right hL1 (by dsimp only [d_loop]; omega)))
    have h2 : d.boostRounds * subT ≤ (12 * C_sub_poly) * (d.n + d.m + 1) * L ^ d_loop := by
      calc d.boostRounds * subT
          ≤ (12 * L) * (C_sub_poly * (d.n + d.m + 1) * L ^ d_tape) :=
            Nat.mul_le_mul hboost hsubT_le
        _ = (12 * C_sub_poly) * (d.n + d.m + 1) * L ^ (d_tape + 1) := by rw [pow_succ]; ring
        _ ≤ (12 * C_sub_poly) * (d.n + d.m + 1) * L ^ d_loop :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by dsimp only [d_loop]; omega))
    have hsum : mfT + d.boostRounds * subT ≤
        (C_mf_poly + 12 * C_sub_poly) * (d.n + d.m + 1) * L ^ d_loop := by
      have : (C_mf_poly + 12 * C_sub_poly) * (d.n + d.m + 1) * L ^ d_loop =
          C_mf_poly * (d.n + d.m + 1) * L ^ d_loop +
          (12 * C_sub_poly) * (d.n + d.m + 1) * L ^ d_loop := by ring
      omega
    exact hsum.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C_tot_tape]; omega)))
  have hN_le : N ≤ C_tot_tape * (d.n + d.m + 1) * L ^ d_cost :=
    htotT_loop.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by dsimp only [d_cost]; omega)))
  have hmf_cost_le :
      s.region.plan.cost (buildFeasGraph x, sliceList (tape, 0, edMfTapeLen x)) ≤
        C_mf_poly * (d.n + d.m + 1) * L ^ d_cost := by
    have hmfSlice : sliceList (tape, 0, edMfTapeLen x) = (bs.take mfT).map Fin.val := by
      rw [hmfT_eq]
      apply List.ext_getElem (by simp [sliceList, tape, hbs, hN_ge])
      intro i hi1 _
      have hi : i < mfT := by simpa [sliceList] using hi1
      simp only [sliceList, List.getElem_map, List.getElem_range, Nat.zero_add,
        List.getElem_take, tape]
      rw [List.getD_eq_getElem _ _ (by simp [hbs]; omega), List.getElem_map]
    rw [buildFeasGraph_eq d mfT subT, hmfSlice]
    have htot := (hmf_bnd (instanceOf d.feasNetwork)).2 (bs.take mfT)
      (by simp [hbs, hN_ge]; rfl)
    have hle_tot : s.region.plan.cost (raw (instanceOf d.feasNetwork) (bs.take mfT)) ≤
        1 * total s.region.plan.cost (raw (instanceOf d.feasNetwork) (bs.take mfT)) := by
      unfold total; omega
    have hm1 : (instanceOf d.feasNetwork).m + 1 ≤ 3 * (d.n + d.m + 1) := by
      dsimp only [instanceOf, ExactMCData.feasNetwork]; omega
    calc s.region.plan.cost (raw (instanceOf d.feasNetwork) (bs.take mfT))
        ≤ ((instanceOf d.feasNetwork).m + 1) *
            (C_mf * (BlockFlow.MaxFlow.Pack.labelBits (instanceOf d.feasNetwork) + 1) ^ d_mf) :=
          hle_tot.trans htot
      _ ≤ (3 * (d.n + d.m + 1)) * (C_mf * (12 * L) ^ d_mf) :=
          Nat.mul_le_mul hm1 (Nat.mul_le_mul_left C_mf (Nat.pow_le_pow_left hlab d_mf))
      _ = (3 * C_mf * 12 ^ d_mf) * (d.n + d.m + 1) * L ^ d_mf := by rw [mul_pow]; ring
      _ ≤ C_mf_poly * (d.n + d.m + 1) * L ^ d_cost :=
          Nat.mul_le_mul
            (Nat.mul_le_mul_right _ (by dsimp only [C_mf_poly]; exact Nat.mul_le_mul_right _ (by omega)))
            (hL_pow d_mf (by dsimp only [d_cost, d_loop]; omega))
  dsimp only [exactMinCostRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.branch_cost, VerifiedRegion.action_cost]
  have hds_cost := demScanKeepRegion_cost x
  rw [hn] at hds_cost
  have h1Lc_all : 1 ≤ L ^ d_cost := Nat.one_le_pow _ _ hL1
  have hnm_le_M : d.n + d.m + 1 ≤ (d.n + d.m + 1) * L ^ d_cost :=
    Nat.le_mul_of_pos_right _ h1Lc_all
  by_cases htriv : (demScan x).1.1 ≠ (demScan x).1.2 ∨ edN x = 0 ∨ edM x = 0
  · rw [if_pos htriv, emptyListOutReg_cost, VerifiedRegion.action_cost]
    have h20 : 20 ≤ C_cost := by dsimp only [C_cost]; omega
    have h1 : 20 * (d.n + d.m + 1) ≤ C_cost * (d.n + d.m + 1) * L ^ d_cost := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul h20 hnm_le_M
    omega
  · rw [if_neg htriv]
    push Not at htriv
    obtain ⟨hbal_eq, _, _⟩ := htriv
    have hsum0 : ∑ v : Fin d.n, d.dem v = 0 := by omega
    have hst1_c := stage1KeepRegion_cost s (x, tape, (demScan x).2.1)
    dsimp only at hst1_c
    have hx_edges_len : (edEdges x).length = d.m := by
      unfold x exactDataOf edEdges; simp
    have hx_dems_len : (edDems x).length = d.n := by
      unfold x exactDataOf edDems; simp
    have hcx_le : ClonePlan.work x ≤ 7 * d.m + 7 * d.n + 30 := by
      have := (clone_rawMetric_bounds x (buildStaticStar x) tape 1 mfT
        (List.replicate d.mStar 0) (List.replicate d.nStar (0, 0))
        (by simp [hmS]) (by simp [hnS]) (by rw [hm]; exact hx_edges_len)
        (by rw [hn]; exact hx_dems_len) (by unfold buildStaticStar; simp [hmS])
        (by unfold buildStaticStar; simp [hnS])).1
      rw [hn, hm] at this; exact this
    have hst1_bound : (stage1KeepRegion s).plan.cost (x, tape, (demScan x).2.1) ≤
        (5 * C_tot_tape + C_mf_poly + 100) * (d.n + d.m + 1) * L ^ d_cost := by
      set M := (d.n + d.m + 1) * L ^ d_cost
      have hmf_le_M : edMfTapeLen x ≤ C_tot_tape * M := by
        rw [hmfT_eq]; exact (hN_ge.trans hN_le).trans (by rw [Nat.mul_assoc])
      have hmfc_le_M : s.region.plan.cost (buildFeasGraph x, sliceList (tape, 0, edMfTapeLen x)) ≤
          C_mf_poly * M := hmf_cost_le.trans (by rw [Nat.mul_assoc])
      have hnmS : 3 * edMStar x + 5 + 3 * edMStar x + 3 * edNStar x + 20 ≤
          30 * (d.n + d.m + 1) := by
        rw [hmS, hnS]; unfold ExactMCData.mStar ExactMCData.nStar; omega
      have hsmall : 30 * (d.n + d.m + 1) + (7 * d.m + 7 * d.n + 30) + 4 ≤ 100 * M := by
        have : 30 * (d.n + d.m + 1) + (7 * d.m + 7 * d.n + 30) + 4 ≤ 100 * (d.n + d.m + 1) := by omega
        exact this.trans (Nat.mul_le_mul_left 100 hnm_le_M)
      have hrhs : (5 * C_tot_tape + C_mf_poly + 100) * (d.n + d.m + 1) * L ^ d_cost =
          5 * (C_tot_tape * M) + C_mf_poly * M + 100 * M := by dsimp only [M]; ring
      rw [hrhs]; omega
    by_cases hs0 : (stage1Fn s (x, tape, (demScan x).2.1)).1 = 0
    · rw [if_pos hs0, emptyListOutReg_cost, VerifiedRegion.action_cost]
      set M := (d.n + d.m + 1) * L ^ d_cost
      have hC : 5 * C_tot_tape + C_mf_poly + 120 ≤ C_cost := by dsimp only [C_cost]; omega
      have hmul := Nat.mul_le_mul_right M hC
      have h1 : (5 * C_tot_tape + C_mf_poly + 100) * (d.n + d.m + 1) * L ^ d_cost =
          (5 * C_tot_tape + C_mf_poly + 100) * M := by rw [Nat.mul_assoc]
      have h2 : C_cost * (d.n + d.m + 1) * L ^ d_cost = C_cost * M := by rw [Nat.mul_assoc]
      have h3 : (5 * C_tot_tape + C_mf_poly + 120) * M =
          (5 * C_tot_tape + C_mf_poly + 100) * M + 20 * M := by ring
      rw [h1] at hst1_bound; rw [h2]; omega
    · rw [if_neg hs0]
      by_cases hs1 : (stage1Fn s (x, tape, (demScan x).2.1)).1 = 1
      · rw [if_pos hs1, emptyListOutReg_cost, VerifiedRegion.action_cost]
        set M := (d.n + d.m + 1) * L ^ d_cost
        have hC : 5 * C_tot_tape + C_mf_poly + 120 ≤ C_cost := by dsimp only [C_cost]; omega
        have hmul := Nat.mul_le_mul_right M hC
        have h1 : (5 * C_tot_tape + C_mf_poly + 100) * (d.n + d.m + 1) * L ^ d_cost =
            (5 * C_tot_tape + C_mf_poly + 100) * M := by rw [Nat.mul_assoc]
        have h2 : C_cost * (d.n + d.m + 1) * L ^ d_cost = C_cost * M := by rw [Nat.mul_assoc]
        have h3 : (5 * C_tot_tape + C_mf_poly + 120) * M =
            (5 * C_tot_tape + C_mf_poly + 100) * M + 20 * M := by ring
        rw [h1] at hst1_bound; rw [h2]; omega
      rw [if_neg hs1]
      set st1 := stage1Fn s (x, tape, (demScan x).2.1)
      have hmfSlice : sliceList (tape, 0, edMfTapeLen x) = (bs.take mfT).map Fin.val := by
        rw [hmfT_eq]
        apply List.ext_getElem (by simp [sliceList, tape, hbs, hN_ge])
        intro i hi1 _
        have hi : i < mfT := by simpa [sliceList] using hi1
        simp only [sliceList, List.getElem_map, List.getElem_range, Nat.zero_add,
          List.getElem_take, tape]
        rw [List.getD_eq_getElem _ _ (by simp [hbs]; omega), List.getElem_map]
      have hst1_mf : s.run (buildFeasGraph x, sliceList (tape, 0, edMfTapeLen x)) =
          s.run (raw (instanceOf d.feasNetwork) (bs.take mfT)) := by
        rw [buildFeasGraph_eq d mfT subT, hmfSlice]; rfl
      have hbtake_len : (bs.take mfT).length = mfT := by simp [hbs, hN_ge]
      let tr : Formalgo.Algorithms.MaxFlow.Trial (Setup.digits A b) :=
        ⟨d.feasNetwork, fun i => (bs.take mfT)[i.val]'(by rw [hbtake_len]; exact i.isLt)⟩
      have htr_bits : List.ofFn tr.bits = bs.take mfT := by
        apply List.ext_getElem (by simp [hbtake_len]; rfl)
        intro i hi1 _; simp [tr]
      have htr_data : tr.data = raw (instanceOf d.feasNetwork) (bs.take mfT) := by
        rw [BlockFlow.MaxFlow.Public.code, htr_bits]
      have hcorr := s.correct A b hCov tr
      rw [htr_data] at hcorr
      have hmf_ok : d.feasNetwork.optimal
          (s.run (raw (instanceOf d.feasNetwork) (bs.take mfT))).2.1
          (s.run (raw (instanceOf d.feasNetwork) (bs.take mfT))).2.2.1
          (s.run (raw (instanceOf d.feasNetwork) (bs.take mfT))).2.2.2 ∧
          d.posDemSum ≤ (s.run (raw (instanceOf d.feasNetwork) (bs.take mfT))).2.1 := by
        have hst1_def : st1.1 =
            if (s.run (raw (instanceOf d.feasNetwork) (bs.take mfT))).1 = 0 then 0
            else if (s.run (raw (instanceOf d.feasNetwork) (bs.take mfT))).2.1 < d.posDemSum then 1
            else 2 := by
          change (if (s.run (buildFeasGraph x, sliceList (tape, 0, edMfTapeLen x))).1 = 0 then 0
            else if (s.run (buildFeasGraph x, sliceList (tape, 0, edMfTapeLen x))).2.1 < (demScan x).2.1
            then 1 else 2) = _
          rw [hst1_mf, hds_pos]
        have hmf1 : (s.run (raw (instanceOf d.feasNetwork) (bs.take mfT))).1 ≠ 0 := by
          intro h0; rw [h0] at hst1_def; simp at hst1_def; exact hs0 hst1_def
        have hmf_ge : d.posDemSum ≤ (s.run (raw (instanceOf d.feasNetwork) (bs.take mfT))).2.1 := by
          by_contra hlt; push Not at hlt
          rw [if_neg hmf1, if_pos hlt] at hst1_def
          exact hs1 hst1_def
        rcases hcorr with ⟨_, hopt⟩ | ⟨hfl0, _⟩
        · exact ⟨hopt, hmf_ge⟩
        · exact absurd hfl0 hmf1
      have hf0_orig_feas : d.Feasible (fun e => st1.2.1.getD e.val 0) := by
        have hge_mf : (d.posDemSum : ℤ) ≤
            d.feasNetwork.netIn (fun e =>
              (s.run (raw (instanceOf d.feasNetwork) (bs.take mfT))).2.2.1.getD e.val 0)
              d.feasNetwork.sink := by
          rw [hmf_ok.1.2.2.1]; exact_mod_cast hmf_ok.2
        have hf := d.feasible_of_feasNetwork_eq hsum0 hmf_ok.1.2.1.1 hge_mf
        convert hf using 1
        funext e
        change ((List.range (edMStar x)).map (fun i =>
          if i < edM x then (s.run (buildFeasGraph x, sliceList (tape, 0, edMfTapeLen x))).2.2.1.getD i 0
          else 0)).getD e.val 0 = _
        rw [List.getD_eq_getElem _ _ (by simp [hmS]; exact (d.eOrig e).isLt),
          List.getElem_map, List.getElem_range, hm, if_pos e.isLt, hst1_mf]
      have hf0_ext : ∀ e : Fin d.mStar, (st1.2.1.getD e.val 0 : ℤ) =
          d.extendFlow (fun e => st1.2.1.getD e.val 0) e := by
        intro e; unfold ExactMCData.extendFlow
        change (((List.range (edMStar x)).map (fun i =>
          if i < edM x then (s.run (buildFeasGraph x, sliceList (tape, 0, edMfTapeLen x))).2.2.1.getD i 0
          else 0)).getD e.val 0 : ℤ) = _
        rw [List.getD_eq_getElem _ _ (by simp [hmS, e.isLt]), List.getElem_map, List.getElem_range, hm]
        split_ifs with h1
        · change ((s.run (buildFeasGraph x, sliceList (tape, 0, edMfTapeLen x))).2.2.1.getD e.val 0 : ℤ) =
            ((((List.range (edMStar x)).map (fun i =>
              if i < edM x then (s.run (buildFeasGraph x, sliceList (tape, 0, edMfTapeLen x))).2.2.1.getD i 0
              else 0)).getD e.val 0 : ℕ) : ℤ)
          conv_rhs =>
            rw [List.getD_eq_getElem _ _ (by simp [hmS, e.isLt]),
              List.getElem_map, List.getElem_range, hm, if_pos h1]
        · rfl
      have hf0_feas : d.FeasibleStarZ (fun e => (st1.2.1.getD e.val 0 : ℤ)) := by
        have heq : (fun e : Fin d.mStar => (st1.2.1.getD e.val 0 : ℤ)) =
            d.extendFlow (fun e => st1.2.1.getD e.val 0) := funext hf0_ext
        rw [heq]; exact (d.extendFlow_feasible hf0_orig_feas).1
      have hf0_cost_le : d.costStarInt (fun e => (st1.2.1.getD e.val 0 : ℤ)) ≤ (d.m * d.U ^ 2 : ℤ) := by
        have heq : (fun e : Fin d.mStar => (st1.2.1.getD e.val 0 : ℤ)) =
            d.extendFlow (fun e => st1.2.1.getD e.val 0) := funext hf0_ext
        rw [heq, (d.extendFlow_feasible hf0_orig_feas).2.1]
        exact (d.flowCost_abs_le hf0_orig_feas.1).2
      have hP0_bnd : ∀ v : Fin d.nStar, (sVal (st1.2.2.getD v.val (0, 0))).natAbs ≤ d.Mbig * d.Qp := by
        intro v
        have hz : sVal (st1.2.2.getD v.val (0, 0)) = 0 := by
          change sVal (((List.range (edNStar x)).map (fun _ => (0, 0))).getD v.val (0, 0)) = 0
          rw [List.getD_eq_getElem _ _ (by simp [hnS, v.isLt]), List.getElem_map]; rfl
        rw [hz]; simp
      let stepBudget : ℕ := (12 * C_tot_tape + C_step_mc + 150000) * (d.n + d.m + 1) * L ^ d_loop
      have hbody_step : ∀ (fr : GuardedCountdown.Frame BoostState),
          fr.2.1 = x →
          fr.2.2.1 = buildStaticStar x →
          fr.2.2.2.1 = tape →
          fr.2.2.2.2.2.2.1.length = d.mStar →
          fr.2.2.2.2.2.2.2.length = d.nStar →
          GuardedCountdown.flag boostFlag fr = 0 →
          (d.FeasibleStarZ (fun e => (fr.2.2.2.2.2.2.1.getD e.val 0 : ℤ)) ∧
           d.costStarInt (fun e => (fr.2.2.2.2.2.2.1.getD e.val 0 : ℤ)) ≤ (d.m * d.U ^ 2 : ℤ) ∧
           ∀ v : Fin d.nStar, (sVal (fr.2.2.2.2.2.2.2.getD v.val (0, 0))).natAbs ≤ d.Mbig * d.Qp) →
          (GuardedCountdown.verifiedBody (boostStep mcRun) (boostStepRegion mcReg)
            boostCopyRegion boostMeasureRegion boostChooseRegion).plan.cost fr ≤ stepBudget ∧
          let fr' := GuardedCountdown.next (boostStep mcRun) fr
          fr'.2.1 = x ∧
          fr'.2.2.1 = buildStaticStar x ∧
          fr'.2.2.2.1 = tape ∧
          fr'.2.2.2.2.2.2.1.length = d.mStar ∧
          fr'.2.2.2.2.2.2.2.length = d.nStar ∧
          (GuardedCountdown.flag boostFlag fr' = 0 →
            d.FeasibleStarZ (fun e => (fr'.2.2.2.2.2.2.1.getD e.val 0 : ℤ)) ∧
            d.costStarInt (fun e => (fr'.2.2.2.2.2.2.1.getD e.val 0 : ℤ)) ≤ (d.m * d.U ^ 2 : ℤ) ∧
            ∀ v : Fin d.nStar, (sVal (fr'.2.2.2.2.2.2.2.getD v.val (0, 0))).natAbs ≤ d.Mbig * d.Qp) := by
        intro fr hfx hfenv hftp hflen hPlen hfl0 ⟨hffeas, hfcost, hfPbnd⟩
        set fCur := fr.2.2.2.2.2.2.1
        set PCur := fr.2.2.2.2.2.2.2
        set rawSub := buildSubRaw (x, fCur, PCur)
        set subTape := sliceList (tape, fr.2.2.2.2.2.1, edSubTapeLen x)
        let B_in : MinCostInput :=
          ⟨d.boostMinCostData (fun e => (fCur.getD e.val 0 : ℤ))
              (fun v => sVal (PCur.getD v.val (0, 0))),
            d.boostMinCostData_valid hffeas
              (d.restrict_of_costStarInt_le hffeas hfcost).1 hfPbnd⟩
        have hraw_eq : rawSub = Code.encode (Value := ℕ) (PublicInput.encode B_in) :=
          buildSubRaw_eq d mfT subT fCur PCur _ _ (fun _ => rfl)
            (orig_bounds_of_cost_le d hffeas hfcost) (fun _ => rfl)
        have hmc_c : mcReg.plan.cost (rawSub, subTape) ≤
            C_step_mc * (d.n + d.m + 1) * L ^ (d_tape + d_mc) := by
          rw [hraw_eq]
          have hc := hmc_cost B_in subTape
          have hsz : PublicInput.size B_in ≤ 50 * (d.n + d.m + 1) :=
            (boostMinCostData_size_le d _ _ _).trans hsubSize_le
          have hsl : subTape.length ≤ C_sub_poly * (d.n + d.m + 1) * L ^ d_tape := by
            have : subTape.length = subT := by
              dsimp only [subTape, sliceList]; rw [hsubT_eq]; simp
            rw [this]; exact hsubT_le
          have hlogB : logScale B_in ≤ 30 * L := by
            unfold logScale
            change Nat.clog 2 (d.boostMinCostData _ _).R + 1 ≤ 30 * L
            rw [boostMinCostData_R_eq]; exact hclog_subR
          have h1L : 1 ≤ L ^ d_tape := Nat.one_le_pow _ _ hL1
          have hsum_sz : PublicInput.size B_in + subTape.length + 1 ≤
              (100 + C_sub_poly) * (d.n + d.m + 1) * L ^ d_tape := by
            set Mt := (d.n + d.m + 1) * L ^ d_tape
            have hnm_Mt : d.n + d.m + 1 ≤ Mt := Nat.le_mul_of_pos_right _ h1L
            have h1 : PublicInput.size B_in + 1 ≤ 100 * Mt := by
              have : PublicInput.size B_in + 1 ≤ 100 * (d.n + d.m + 1) := by omega
              exact this.trans (Nat.mul_le_mul_left 100 hnm_Mt)
            have h2 : subTape.length ≤ C_sub_poly * Mt := hsl.trans (by rw [Nat.mul_assoc])
            have hrhs : (100 + C_sub_poly) * (d.n + d.m + 1) * L ^ d_tape =
                100 * Mt + C_sub_poly * Mt := by dsimp only [Mt]; ring
            rw [hrhs]; omega
          calc mcReg.plan.cost (Code.encode (Value := ℕ) (PublicInput.encode B_in), subTape)
              ≤ C_mc * (PublicInput.size B_in + subTape.length + 1) * (logScale B_in) ^ d_mc := hc
            _ ≤ (C_mc + 1) * ((100 + C_sub_poly) * (d.n + d.m + 1) * L ^ d_tape) * (30 * L) ^ d_mc :=
                Nat.mul_le_mul (Nat.mul_le_mul (by omega) hsum_sz) (Nat.pow_le_pow_left hlogB d_mc)
            _ = ((C_mc + 1) * (100 + C_sub_poly) * 30 ^ d_mc) * (d.n + d.m + 1) * L ^ (d_tape + d_mc) := by
                rw [mul_pow, pow_add]; ring
        set stNext := boostStep mcRun fr.2
        have hstNext_x : stNext.1 = x := by unfold stNext boostStep; exact hfx
        have hstNext_env : stNext.2.1 = buildStaticStar x := by unfold stNext boostStep; exact hfenv
        have hstNext_tp : stNext.2.2.1 = tape := by unfold stNext boostStep; exact hftp
        have hstNext_flen : stNext.2.2.2.2.2.1.length = d.mStar := by
          unfold stNext boostStep updateBoostOut; dsimp only; rw [hfx]; simp [hmS]
        have hstNext_Plen : stNext.2.2.2.2.2.2.length = d.nStar := by
          unfold stNext boostStep updateBoostOut; dsimp only; rw [hfx]; simp [hnS]
        have hcr1 := clone_rawMetric_bounds x (buildStaticStar x) tape
          fr.2.2.2.2.1 fr.2.2.2.2.2.1 fCur PCur
          (by rw [hmS]; exact hflen) (by rw [hnS]; exact hPlen)
          (by rw [hm]; exact hx_edges_len) (by rw [hn]; exact hx_dems_len)
          (by unfold buildStaticStar; simp [hmS]) (by unfold buildStaticStar; simp [hnS])
        have hcr2 := clone_rawMetric_bounds x (buildStaticStar x) tape
          stNext.2.2.2.1 stNext.2.2.2.2.1 stNext.2.2.2.2.2.1 stNext.2.2.2.2.2.2
          (by rw [hmS]; exact hstNext_flen) (by rw [hnS]; exact hstNext_Plen)
          (by rw [hm]; exact hx_edges_len) (by rw [hn]; exact hx_dems_len)
          (by unfold buildStaticStar; simp [hmS]) (by unfold buildStaticStar; simp [hnS])
        have hstep_c := boostStepRegion_cost mcReg fr.2
        dsimp only at hstep_c
        rw [hfx, hfenv, hftp] at hstep_c
        change (boostStepRegion mcReg).plan.cost fr.2 ≤
          ClonePlan.work (x, fCur, PCur) + 2 * ClonePlan.work x +
          ClonePlan.work (buildStaticStar x) +
          (11 * edMStar x + 111 * edM x + 144 * edN x + 3 * edNStar x + 3 * edSubTapeLen x + 230) +
          mcReg.plan.cost (rawSub, subTape) +
          Integral.work ((edRoundBits x, edMStar x), (buildStaticStar x).1, (buildStaticStar x).2,
            dyadicSnapOut (x, if 0 < (mcRun (rawSub, subTape)).2.1 then (mcRun (rawSub, subTape)).2.1 else 1,
              (mcRun (rawSub, subTape)).2.2.1)) at hstep_c
        have hint_c := integral_work_le d mfT subT
          (dyadicSnapOut (x, if 0 < (mcRun (rawSub, subTape)).2.1 then (mcRun (rawSub, subTape)).2.1 else 1,
            (mcRun (rawSub, subTape)).2.2.1))
          (by unfold dyadicSnapOut; simp [hmS])
        constructor
        · dsimp only [GuardedCountdown.verifiedBody, boostCopyRegion, boostMeasureRegion, boostChooseRegion]
          simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
            VerifiedRegion.action_cost]
          change ((boostCopyFee fr + (boostStepRegion mcReg).plan.cost fr.2) +
            RawMetricPlan.work stNext) + 1 ≤ stepBudget
          unfold boostCopyFee
          have hfr2_eq : fr.2 = (x, buildStaticStar x, tape,
              (fr.2.2.2.2.1, fr.2.2.2.2.2.1, fCur, PCur)) := by
            rcases fr with ⟨_, ⟨a1, a2, a3, ⟨b1, b2, b3, b4⟩⟩⟩
            dsimp only [fCur, PCur] at *; subst hfx; subst hfenv; subst hftp; rfl
          have hstN_eq : stNext = (x, buildStaticStar x, tape,
              (stNext.2.2.2.1, stNext.2.2.2.2.1, stNext.2.2.2.2.2.1, stNext.2.2.2.2.2.2)) := by
            refine Prod.ext hstNext_x (Prod.ext hstNext_env (Prod.ext hstNext_tp rfl))
          have hcw_fr : ClonePlan.work fr.2 ≤
              7 * d.m + 7 * d.n + 21 * d.mStar + 7 * d.nStar + 7 * N + 100 := by
            rw [hfr2_eq]; have := hcr1.2.2.2.1
            rw [hn, hm, hmS, hnS, htape_len] at this; exact this
          have hrw_stN : RawMetricPlan.work stNext ≤
              d.m + d.n + 3 * d.mStar + d.nStar + N + 60 := by
            rw [hstN_eq]; have := hcr2.2.2.2.2
            rw [hn, hm, hmS, hnS, htape_len] at this; exact this
          have hsubT_b : edSubTapeLen x ≤ C_sub_poly * (d.n + d.m + 1) * L ^ d_loop := by
            rw [hsubT_eq]
            exact hsubT_le.trans (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right hL1 (by dsimp only [d_loop]; omega)))
          have h1L2 : L ^ 2 ≤ L ^ d_loop := Nat.pow_le_pow_right hL1 (by dsimp only [d_loop]; omega)
          have h1Ltm : L ^ (d_tape + d_mc) ≤ L ^ d_loop :=
            Nat.pow_le_pow_right hL1 (by dsimp only [d_loop]; omega)
          have h1L0 : 1 ≤ L ^ d_loop := Nat.one_le_pow _ _ hL1
          have hN_b : N ≤ C_tot_tape * (d.n + d.m + 1) * L ^ d_loop := htotT_loop
          have hCsub_le_tot : C_sub_poly ≤ C_tot_tape := by dsimp only [C_tot_tape]; omega
          have hmc_b : mcReg.plan.cost (rawSub, subTape) ≤
              C_step_mc * (d.n + d.m + 1) * L ^ d_loop :=
            hmc_c.trans (Nat.mul_le_mul_left _ h1Ltm)
          have hint_b : Integral.work ((edRoundBits x, edMStar x), (buildStaticStar x).1,
              (buildStaticStar x).2,
              dyadicSnapOut (x, if 0 < (mcRun (rawSub, subTape)).2.1 then (mcRun (rawSub, subTape)).2.1 else 1,
                (mcRun (rawSub, subTape)).2.2.1)) ≤
              100000 * (d.n + d.m + 1) * L ^ d_loop :=
            hint_c.trans (Nat.mul_le_mul_left _ h1L2)
          have hlin :
              ClonePlan.work (x, fCur, PCur) + 2 * ClonePlan.work x +
              ClonePlan.work (buildStaticStar x) +
              (11 * edMStar x + 111 * edM x + 144 * edN x + 3 * edNStar x + 230) +
              (7 * d.m + 7 * d.n + 21 * d.mStar + 7 * d.nStar + 100) +
              (d.m + d.n + 3 * d.mStar + d.nStar + 60) + 10 ≤
              2000 * (d.n + d.m + 1) := by
            have hc1 := hcr1.1; have hc2 := hcr1.2.1; have hc3 := hcr1.2.2.1
            simp only [hn, hm, hmS, hnS] at hc1 hc2 hc3 ⊢
            unfold ExactMCData.mStar ExactMCData.nStar at *; omega
          have hlin_L : 2000 * (d.n + d.m + 1) ≤ 2000 * (d.n + d.m + 1) * L ^ d_loop :=
            Nat.le_mul_of_pos_right _ h1L0
          have hsub_tot : 3 * edSubTapeLen x ≤ 3 * C_tot_tape * (d.n + d.m + 1) * L ^ d_loop := by
            calc 3 * edSubTapeLen x ≤ 3 * (C_sub_poly * (d.n + d.m + 1) * L ^ d_loop) :=
                  Nat.mul_le_mul_left 3 hsubT_b
              _ = (3 * C_sub_poly) * (d.n + d.m + 1) * L ^ d_loop := by ring
              _ ≤ (3 * C_tot_tape) * (d.n + d.m + 1) * L ^ d_loop := by
                  apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega
              _ = 3 * C_tot_tape * (d.n + d.m + 1) * L ^ d_loop := by ring
          have h8N : 8 * N ≤ 8 * C_tot_tape * (d.n + d.m + 1) * L ^ d_loop := by
            have := Nat.mul_le_mul_left 8 hN_b; linarith
          dsimp only [stepBudget]
          have hstep_sum : (12 * C_tot_tape + C_step_mc + 150000) * (d.n + d.m + 1) * L ^ d_loop =
              8 * C_tot_tape * (d.n + d.m + 1) * L ^ d_loop +
              3 * C_tot_tape * (d.n + d.m + 1) * L ^ d_loop +
              C_tot_tape * (d.n + d.m + 1) * L ^ d_loop +
              C_step_mc * (d.n + d.m + 1) * L ^ d_loop +
              100000 * (d.n + d.m + 1) * L ^ d_loop +
              50000 * (d.n + d.m + 1) * L ^ d_loop := by ring
          have hlin_L2 : 2000 * (d.n + d.m + 1) * L ^ d_loop ≤
              50000 * (d.n + d.m + 1) * L ^ d_loop :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
          omega
        · unfold GuardedCountdown.next
          split_ifs with hacc_cap
          · refine ⟨hstNext_x, hstNext_env, hstNext_tp, hstNext_flen, hstNext_Plen, fun hfl' => ?_⟩
            have hst_ok : stNext.2.2.2.1 =
                if fr.2.2.2.2.1 = 1 ∧ (mcRun (rawSub, subTape)).1 = 1 ∧
                    0 < (mcRun (rawSub, subTape)).2.1 then 1 else 0 := by
              unfold stNext boostStep; dsimp only; rw [hfx, hftp]
            have hok' : stNext.2.2.2.1 = 1 := by
              unfold GuardedCountdown.flag GuardedCountdown.aborted boostFlag at hfl'
              have hab0 : fr.1.2.2 = 0 := by
                unfold GuardedCountdown.flag GuardedCountdown.aborted at hfl0
                by_contra hne; rw [if_neg hne] at hfl0; omega
              change (if fr.1.2.2 = 0 then (if stNext.2.2.2.1 = 0 then 1 else 0) else 1) = 0 at hfl'
              rw [hab0, if_pos rfl] at hfl'
              split_ifs at hfl' hst_ok <;> omega
            have hmc1 : (mcRun (rawSub, subTape)).1 = 1 := by
              split_ifs at hst_ok <;> omega
            have hacc := hmc_sound B_in subTape (by rwa [← hraw_eq])
            rw [← hraw_eq] at hacc
            have hg := boost_one_step_good d mfT subT hsum0 mcRun fCur PCur _ _
              (fun _ => rfl) hffeas hfcost (fun _ => rfl) hfPbnd subTape hacc
            have hfeq : stNext.2.2.2.2.2.1 =
                (updateBoostOut (x, (fCur, PCur),
                  (if 0 < (mcRun (rawSub, subTape)).2.1 then (mcRun (rawSub, subTape)).2.1 else 1,
                   (mcRun (rawSub, subTape)).2.2.2,
                   Integral.output ((edRoundBits x, edMStar x), (buildStaticStar x).1, (buildStaticStar x).2,
                     dyadicSnapOut (x, if 0 < (mcRun (rawSub, subTape)).2.1 then (mcRun (rawSub, subTape)).2.1 else 1,
                       (mcRun (rawSub, subTape)).2.2.1))))).1 := by
              unfold stNext boostStep; dsimp only; rw [hfx, hfenv, hftp]
            have hPeq : stNext.2.2.2.2.2.2 =
                (updateBoostOut (x, (fCur, PCur),
                  (if 0 < (mcRun (rawSub, subTape)).2.1 then (mcRun (rawSub, subTape)).2.1 else 1,
                   (mcRun (rawSub, subTape)).2.2.2,
                   Integral.output ((edRoundBits x, edMStar x), (buildStaticStar x).1, (buildStaticStar x).2,
                     dyadicSnapOut (x, if 0 < (mcRun (rawSub, subTape)).2.1 then (mcRun (rawSub, subTape)).2.1 else 1,
                       (mcRun (rawSub, subTape)).2.2.1))))).2 := by
              unfold stNext boostStep; dsimp only; rw [hfx, hfenv, hftp]
            rw [hfeq, hPeq]
            exact ⟨hg.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.1.trans hfcost, hg.2.2.2.2.2.1⟩
          · exact ⟨hfx, hfenv, hftp, hflen, hPlen, fun _ => ⟨hffeas, hfcost, hfPbnd⟩⟩
      have hcharge_le : ∀ (k : ℕ) (fr : GuardedCountdown.Frame BoostState),
          fr.2.1 = x →
          fr.2.2.1 = buildStaticStar x →
          fr.2.2.2.1 = tape →
          fr.2.2.2.2.2.2.1.length = d.mStar →
          fr.2.2.2.2.2.2.2.length = d.nStar →
          (GuardedCountdown.flag boostFlag fr = 0 →
            d.FeasibleStarZ (fun e => (fr.2.2.2.2.2.2.1.getD e.val 0 : ℤ)) ∧
            d.costStarInt (fun e => (fr.2.2.2.2.2.2.1.getD e.val 0 : ℤ)) ≤ (d.m * d.U ^ 2 : ℤ) ∧
            ∀ v : Fin d.nStar, (sVal (fr.2.2.2.2.2.2.2.getD v.val (0, 0))).natAbs ≤ d.Mbig * d.Qp) →
          Countdown.charge (GuardedCountdown.flag boostFlag)
            (GuardedCountdown.next (boostStep mcRun))
            (GuardedCountdown.verifiedBody (boostStep mcRun) (boostStepRegion mcReg)
              boostCopyRegion boostMeasureRegion boostChooseRegion).plan.cost k fr ≤
            k * (stepBudget + 2) + 1 := by
        intro k
        induction k with
        | zero => intro _ _ _ _ _ _ _; simp [Countdown.charge]
        | succ k ih =>
          intro fr hfx hfenv hftp hflen hPlen hff
          rw [Countdown.charge]
          split_ifs with hfl0
          · obtain ⟨hc, hx', henv', htp', hfl', hPl', hff'⟩ :=
              hbody_step fr hfx hfenv hftp hflen hPlen hfl0 (hff hfl0)
            have hih := ih _ hx' henv' htp' hfl' hPl' hff'
            have hmul : (k + 1) * (stepBudget + 2) = (stepBudget + 2) + k * (stepBudget + 2) := by ring
            omega
          · omega
      have hpres_x : ∀ (k : ℕ) (fr : GuardedCountdown.Frame BoostState),
          fr.2.1 = x →
          (Countdown.run (GuardedCountdown.flag boostFlag)
            (GuardedCountdown.next (boostStep mcRun)) k fr).2.1 = x := by
        intro k
        induction k with
        | zero => intro fr hfr; exact hfr
        | succ k ih =>
          intro fr hfr
          rw [Countdown.run]
          split_ifs
          · exact ih _ (by unfold GuardedCountdown.next; split_ifs <;> exact hfr)
          · exact hfr
      have hs23_c := stage23Region_cost mcReg (x, tape, st1.2.1, st1.2.2)
      dsimp only at hs23_c
      set st0 : BoostState := (x, buildStaticStar x, tape, (1, edMfTapeLen x, st1.2.1, st1.2.2))
      set cap0 := max (RawMetricPlan.measure st0).1 (RawMetricPlan.measure st0).2 + boostExtraCap x tape
      have hst1_flen : st1.2.1.length = d.mStar := by unfold st1 stage1Fn; simp [hmS]
      have hst1_Plen : st1.2.2.length = d.nStar := by unfold st1 stage1Fn; simp [hnS]
      have hloop_c :
          Countdown.metered (GuardedCountdown.remaining (A := BoostState))
            (GuardedCountdown.flag boostFlag)
            (GuardedCountdown.next (boostStep mcRun))
            (GuardedCountdown.verifiedBody (boostStep mcRun) (boostStepRegion mcReg)
              boostCopyRegion boostMeasureRegion boostChooseRegion).plan.cost
            ((edBoostT x, cap0, 0), st0) ≤ d.boostRounds * (stepBudget + 2) + 1 := by
        unfold Countdown.metered GuardedCountdown.remaining
        dsimp only
        rw [hbt]
        exact hcharge_le d.boostRounds ((d.boostRounds, cap0, 0), st0) rfl rfl rfl
          hst1_flen hst1_Plen (fun _ => ⟨hf0_feas, hf0_cost_le, hP0_bnd⟩)
      have hcr0 := clone_rawMetric_bounds x (buildStaticStar x) tape 1 (edMfTapeLen x) st1.2.1 st1.2.2
        (by rw [hmS]; exact hst1_flen) (by rw [hnS]; exact hst1_Plen)
        (by rw [hm]; exact hx_edges_len) (by rw [hn]; exact hx_dems_len)
        (by unfold buildStaticStar; simp [hmS]) (by unfold buildStaticStar; simp [hnS])
      have hrw0 : RawMetricPlan.work st0 ≤ d.m + d.n + 3 * d.mStar + d.nStar + N + 60 := by
        have := hcr0.2.2.2.2; rw [hn, hm, hmS, hnS, htape_len] at this; exact this
      have hres_x : (GuardedCountdown.output (boostStep mcRun) boostFlag ((edBoostT x, cap0, 0), st0)).2.1 = x :=
        hpres_x _ _ rfl
      have hver_c := verifyExactRegion_cost
        ((GuardedCountdown.output (boostStep mcRun) boostFlag ((edBoostT x, cap0, 0), st0)).2.1,
         (GuardedCountdown.output (boostStep mcRun) boostFlag ((edBoostT x, cap0, 0), st0)).2.2.2.2.2.2.1,
         (GuardedCountdown.output (boostStep mcRun) boostFlag ((edBoostT x, cap0, 0), st0)).2.2.2.2.2.2.2)
      dsimp only at hver_c
      rw [hres_x, hm, hn] at hver_c
      have hloop_bound : d.boostRounds * (stepBudget + 2) + 1 ≤
          15 * (12 * C_tot_tape + C_step_mc + 150000) * (d.n + d.m + 1) * L ^ d_cost := by
        have h1L : 1 ≤ L ^ d_loop := Nat.one_le_pow _ _ hL1
        have hsb2 : stepBudget + 2 ≤
            (12 * C_tot_tape + C_step_mc + 150002) * (d.n + d.m + 1) * L ^ d_loop := by
          set Ml := (d.n + d.m + 1) * L ^ d_loop
          have hMl1 : 1 ≤ Ml := Nat.mul_pos (Nat.succ_pos _) h1L
          have h1 : stepBudget = (12 * C_tot_tape + C_step_mc + 150000) * Ml := by
            dsimp only [stepBudget, Ml]; ring
          have h2 : (12 * C_tot_tape + C_step_mc + 150002) * (d.n + d.m + 1) * L ^ d_loop =
              (12 * C_tot_tape + C_step_mc + 150000) * Ml + 2 * Ml := by dsimp only [Ml]; ring
          rw [h1, h2]; omega
        have hmul := Nat.mul_le_mul hboost hsb2
        have hpow_eq : L * L ^ d_loop = L ^ d_cost := by
          dsimp only [d_cost]; rw [pow_succ']
        have h1 : d.boostRounds * (stepBudget + 2) ≤
            12 * (12 * C_tot_tape + C_step_mc + 150002) * (d.n + d.m + 1) * L ^ d_cost := by
          calc d.boostRounds * (stepBudget + 2)
              ≤ (12 * L) * ((12 * C_tot_tape + C_step_mc + 150002) * (d.n + d.m + 1) * L ^ d_loop) := hmul
            _ = 12 * (12 * C_tot_tape + C_step_mc + 150002) * (d.n + d.m + 1) * (L * L ^ d_loop) := by ring
            _ = 12 * (12 * C_tot_tape + C_step_mc + 150002) * (d.n + d.m + 1) * L ^ d_cost := by rw [hpow_eq]
        set Mc := (d.n + d.m + 1) * L ^ d_cost
        have hMc1 : 1 ≤ Mc := Nat.mul_pos (Nat.succ_pos _) h1Lc_all
        have h1' : d.boostRounds * (stepBudget + 2) ≤
            (12 * (12 * C_tot_tape + C_step_mc + 150002)) * Mc := h1.trans (by dsimp only [Mc]; ring_nf; exact le_rfl)
        have hC_le : 12 * (12 * C_tot_tape + C_step_mc + 150002) + 1 ≤
            15 * (12 * C_tot_tape + C_step_mc + 150000) := by omega
        have h2 : (12 * (12 * C_tot_tape + C_step_mc + 150002)) * Mc + 1 ≤
            (15 * (12 * C_tot_tape + C_step_mc + 150000)) * Mc := by
          have := Nat.mul_le_mul_right Mc hC_le
          have hsp : (12 * (12 * C_tot_tape + C_step_mc + 150002) + 1) * Mc =
              12 * (12 * C_tot_tape + C_step_mc + 150002) * Mc + Mc := by ring
          omega
        exact (Nat.add_le_add_right h1' 1).trans (h2.trans (by dsimp only [Mc]; ring_nf; exact le_rfl))
      have hsmall :
          4 * d.n + 4 + (1 + (1 + (1 + (1 + (1 + (ClonePlan.work x + (6 * edMStar x + 9) +
          RawMetricPlan.work st0 + (20 * d.n + 27 * d.m + 65) + 20)))))) ≤
          (2 * C_tot_tape + 200) * (d.n + d.m + 1) * L ^ d_cost := by
        rw [hmS]
        set Mc := (d.n + d.m + 1) * L ^ d_cost
        have hN_c : N ≤ C_tot_tape * Mc := hN_le.trans (by rw [Nat.mul_assoc])
        have hlin : 4 * d.n + 4 + (1 + (1 + (1 + (1 + (1 + ((7 * d.m + 7 * d.n + 30) +
            (6 * d.mStar + 9) + (d.m + d.n + 3 * d.mStar + d.nStar + 60) +
            (20 * d.n + 27 * d.m + 65) + 20)))))) ≤ 200 * (d.n + d.m + 1) := by
          unfold ExactMCData.mStar ExactMCData.nStar; omega
        have hlin_M : 200 * (d.n + d.m + 1) ≤ 200 * Mc := Nat.mul_le_mul_left 200 hnm_le_M
        have hrhs : (2 * C_tot_tape + 200) * (d.n + d.m + 1) * L ^ d_cost =
            2 * (C_tot_tape * Mc) + 200 * Mc := by dsimp only [Mc]; ring
        rw [hrhs]
        linarith only [hcx_le, hrw0, hN_c, hlin, hlin_M]
      have hC_big :
          (5 * C_tot_tape + C_mf_poly + 100) +
          (2 * C_tot_tape + 200) +
          15 * (12 * C_tot_tape + C_step_mc + 150000) ≤ C_cost := by
        dsimp only [C_cost]
        generalize C_tot_tape = c1; generalize C_mf_poly = c2; generalize C_step_mc = c3; omega
      have htot_sum :
          (5 * C_tot_tape + C_mf_poly + 100) * (d.n + d.m + 1) * L ^ d_cost +
          (2 * C_tot_tape + 200) * (d.n + d.m + 1) * L ^ d_cost +
          15 * (12 * C_tot_tape + C_step_mc + 150000) * (d.n + d.m + 1) * L ^ d_cost ≤
          C_cost * (d.n + d.m + 1) * L ^ d_cost := by
        have h1 := Nat.mul_le_mul_right ((d.n + d.m + 1) * L ^ d_cost) hC_big
        have hL :
            (5 * C_tot_tape + C_mf_poly + 100) * (d.n + d.m + 1) * L ^ d_cost +
            (2 * C_tot_tape + 200) * (d.n + d.m + 1) * L ^ d_cost +
            15 * (12 * C_tot_tape + C_step_mc + 150000) * (d.n + d.m + 1) * L ^ d_cost =
            ((5 * C_tot_tape + C_mf_poly + 100) +
             (2 * C_tot_tape + 200) +
             15 * (12 * C_tot_tape + C_step_mc + 150000)) * ((d.n + d.m + 1) * L ^ d_cost) := by ring
        have hR : C_cost * (d.n + d.m + 1) * L ^ d_cost =
            C_cost * ((d.n + d.m + 1) * L ^ d_cost) := by ring
        rw [hL, hR]; exact h1
      rw [hres_x] at hs23_c
      linarith only [hds_cost, hst1_bound, hs23_c, hloop_c, hver_c, hloop_bound, hsmall, htot_sum]

/-- **Top-level compiled exact integral min-cost flow `VerifiedRegion` solver (`exactMinCostSolver`):** -/
theorem exactMinCostSolver (a : ℕ) :
    ∃ (run : ExactData × List ℕ → ExactOut)
      (R_reg : VerifiedRegion run)
      (A b C_tape d_tape C_cost d_cost : ℕ),
      1 ≤ C_tape ∧
      (∀ d : ExactMCData,
        totalTapeFor A b C_tape d_tape d ≤
          C_cost * (d.n + d.m + 1) * (Nat.log 2 (d.n + d.m + d.U + 2) + 1) ^ d_cost) ∧
      (∀ d : ExactMCData,
        let mfT := mfTapeFor A b d
        let subT := subTapeFor C_tape d_tape d.n d.m d.U
        let N := totalTapeFor A b C_tape d_tape d
        let x := exactDataOf d mfT subT
        -- 1. Unconditional zero-error soundness
        (∀ bs : List (Fin 2), bs.length = N →
          let out := run (x, bs.map Fin.val)
          (out.1 = 0 ∨ out.1 = 1) ∧
          (out.1 = 1 → out.2.1 = 0 → ¬ ∃ f, d.Feasible f) ∧
          (out.1 = 1 → out.2.1 ≠ 0 →
            out.2.2.length = d.m ∧
            let fG : Fin d.m → ℕ := fun e => out.2.2.getD e.val 0
            d.Feasible fG ∧ ∀ g, d.Feasible g →
              d.flowCost (fun e => (fG e : ℤ)) ≤ d.flowCost (fun e => (g e : ℤ)))) ∧
        -- 2. Failure probability ≤ 1 / (n + m + 2)^a
        (∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / ((d.n + d.m + 2 : ℝ)) ^ a ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            (run (x, bs.map (fun b => if b then 1 else 0))).1 = 1) ∧
        -- 3. Near-linear cost on every length-N binary tape
        (∀ bs : List (Fin 2), bs.length = N →
          R_reg.plan.cost (x, bs.map Fin.val) ≤
            C_cost * (d.n + d.m + 1) * (Nat.log 2 (d.n + d.m + d.U + 2) + 1) ^ d_cost)) := by
  obtain ⟨s, A, b, hsa, hCov⟩ := Setup.allocation (a + 3)
  obtain ⟨mcRun, mcReg, C_tape, d_tape, C_mc, d_mc, _, _, hmc⟩ :=
    minCostDualSolverRegion (a + 3)
  obtain ⟨C_mf, d_mf, hmf_bnd⟩ := s.bound_full A b hCov 1
  let d_loop := max (max d_mf (d_tape + 2)) (d_tape + d_mc + 2)
  let d_cost := d_loop + 1
  let C_tape_eff := max C_tape 1
  let C_sub_poly := 100 * C_tape_eff * 30 ^ d_tape
  let C_mf_poly := 4 * C_mf * 12 ^ d_mf
  let C_tot_tape := C_mf_poly + 12 * C_sub_poly + 100
  let C_step_mc := (C_mc + 1) * (100 + C_sub_poly) * 30 ^ d_mc
  let C_cost := 200 * (C_tot_tape + C_step_mc + C_mf_poly + 200000)
  have hsubSize_le : ∀ n m, subSizeBound n m ≤ 50 * (n + m + 1) := fun n m => by
    unfold subSizeBound solverSize
    have hsq : Nat.sqrt (5 / 1) ≤ 2 :=
      Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide : 5 / 1 < 3 * 3))
    nlinarith
  have htotT_le : ∀ d : ExactMCData,
      totalTapeFor A b C_tape_eff d_tape d ≤
        C_cost * (d.n + d.m + 1) * (Nat.log 2 (d.n + d.m + d.U + 2) + 1) ^ d_cost := by
    intro d
    set L := Nat.log 2 (d.n + d.m + d.U + 2) + 1
    obtain ⟨hL2, hclog, hlab, hboost, _⟩ := log_bounds_of_exactMCData d
    have hL1 : 1 ≤ L := by omega
    have hmfT_le : mfTapeFor A b d ≤ C_mf_poly * (d.n + d.m + 1) * L ^ d_loop := by
      have hb1 := (hmf_bnd (instanceOf d.feasNetwork)).1
      unfold mfTapeFor
      have hm1 : (instanceOf d.feasNetwork).m + 1 ≤ 3 * (d.n + d.m + 1) := by
        dsimp only [instanceOf, ExactMCData.feasNetwork]; omega
      calc Setup.length A b (instanceOf d.feasNetwork)
          ≤ ((instanceOf d.feasNetwork).m + 1) *
              (C_mf * (BlockFlow.MaxFlow.Pack.labelBits (instanceOf d.feasNetwork) + 1) ^ d_mf) := hb1
        _ ≤ (3 * (d.n + d.m + 1)) * (C_mf * (12 * L) ^ d_mf) :=
            Nat.mul_le_mul hm1 (Nat.mul_le_mul_left C_mf (Nat.pow_le_pow_left hlab d_mf))
        _ = (3 * C_mf * 12 ^ d_mf) * (d.n + d.m + 1) * L ^ d_mf := by rw [mul_pow]; ring
        _ ≤ C_mf_poly * (d.n + d.m + 1) * L ^ d_loop :=
            Nat.mul_le_mul
              (Nat.mul_le_mul_right _ (by dsimp only [C_mf_poly]; exact Nat.mul_le_mul_right _ (by omega)))
              (Nat.pow_le_pow_right hL1 (by dsimp only [d_loop]; omega))
    have hsubT_le : subTapeFor C_tape_eff d_tape d.n d.m d.U ≤ C_sub_poly * (d.n + d.m + 1) * L ^ d_tape := by
      unfold subTapeFor
      calc C_tape_eff * subSizeBound d.n d.m * (Nat.clog 2 (subRBound d.n d.m d.U) + 1) ^ d_tape
          ≤ C_tape_eff * (50 * (d.n + d.m + 1)) * (30 * L) ^ d_tape :=
            Nat.mul_le_mul (Nat.mul_le_mul le_rfl (hsubSize_le d.n d.m))
              (Nat.pow_le_pow_left hclog d_tape)
        _ = (50 * C_tape_eff * 30 ^ d_tape) * (d.n + d.m + 1) * L ^ d_tape := by rw [mul_pow]; ring
        _ ≤ C_sub_poly * (d.n + d.m + 1) * L ^ d_tape := by
            apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
            dsimp only [C_sub_poly]; exact Nat.mul_le_mul_right _ (by omega)
    have h2 : d.boostRounds * subTapeFor C_tape_eff d_tape d.n d.m d.U ≤
        (12 * C_sub_poly) * (d.n + d.m + 1) * L ^ d_loop := by
      calc d.boostRounds * subTapeFor C_tape_eff d_tape d.n d.m d.U
          ≤ (12 * L) * (C_sub_poly * (d.n + d.m + 1) * L ^ d_tape) :=
            Nat.mul_le_mul hboost hsubT_le
        _ = (12 * C_sub_poly) * (d.n + d.m + 1) * L ^ (d_tape + 1) := by rw [pow_succ]; ring
        _ ≤ (12 * C_sub_poly) * (d.n + d.m + 1) * L ^ d_loop :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by dsimp only [d_loop]; omega))
    unfold totalTapeFor
    have hsum : mfTapeFor A b d + d.boostRounds * subTapeFor C_tape_eff d_tape d.n d.m d.U ≤
        C_cost * (d.n + d.m + 1) * L ^ d_loop := by
      have hC : C_mf_poly + 12 * C_sub_poly ≤ C_cost := by
        dsimp only [C_cost, C_tot_tape]; omega
      have hmul := Nat.mul_le_mul_right ((d.n + d.m + 1) * L ^ d_loop) hC
      have hsplit : (C_mf_poly + 12 * C_sub_poly) * ((d.n + d.m + 1) * L ^ d_loop) =
          C_mf_poly * (d.n + d.m + 1) * L ^ d_loop +
          (12 * C_sub_poly) * (d.n + d.m + 1) * L ^ d_loop := by ring
      have hrhs : C_cost * ((d.n + d.m + 1) * L ^ d_loop) =
          C_cost * (d.n + d.m + 1) * L ^ d_loop := by ring
      omega
    exact hsum.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by dsimp only [d_cost]; omega)))
  refine ⟨exactMinCostFn s mcRun, exactMinCostRegion s mcReg, A, b, C_tape_eff, d_tape, C_cost, d_cost,
    le_max_right C_tape 1, htotT_le, fun d => ⟨?_, ?_, ?_⟩⟩
  · intro bs hbs
    exact exactMinCost_sound s A b hCov mcRun d (subTapeFor C_tape_eff d_tape d.n d.m d.U) bs
      (hbs ▸ Nat.le_add_right _ _)
  · exact exactMinCost_prob_bound a s A b hsa hCov mcRun C_tape_eff d_tape
      (fun x => (hmc x).1)
      (fun x N hN => (hmc x).2.2.2.2 N
        (le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left C_tape 1))) hN)) d
  · intro bs hbs
    have hcost := exactMinCost_cost_bound s A b hCov mcRun mcReg C_tape_eff d_tape C_mc d_mc C_mf d_mf
      (fun x => (hmc x).1) (fun x => (hmc x).2.2.1) hmf_bnd d bs hbs
    have hmax : max C_tape_eff 1 = C_tape_eff := Nat.max_eq_left (le_max_right C_tape 1)
    simpa only [hmax] using hcost

end Formalgo.Algorithms.Flow.LLMUnchecked.ExactMinCost
