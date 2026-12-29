import BlockFlow.MaxFlow.GridExactDataPlan
import BlockFlow.MaxFlow.HierarchyDecision
import BlockFlow.MaxFlow.SearchRisk

/-!
# L7: exact reduced data magnitudes at the common scale

The original capacities, cap sum, chosen threshold, reduced
upper capacities and graph dimensions fit B=2^ℓ. The exact
integer grid denominator is B¹⁰⁰; demand numerators fit B¹⁰¹;
costs are zero or one. These bounds hold uniformly over every
threshold in the search.
-/

namespace BlockFlow.MaxFlow.Input

open Engine BlockFlow.Gen BlockFlow.Gen.BinaryRounding BlockFlow.Ipm.Driver

variable (P : Input)

/-- Magnitude assumptions for the exact retained integer data.
They include the dimensions and common denominator. -/
structure ExactGridData.Range (data : P.ExactGridData) (B : ℤ) : Prop where
  two_le : 2 ≤ B
  vertices : (P.n : ℤ) ≤ B
  edges : (P.redEdges : ℤ) ≤ B
  denom : (data.denom : ℤ) ≤ B ^ 100
  demand : ∀ v, |vectorFn data.demand v| ≤ B ^ 101
  lower : ∀ e, vectorFn data.lower e = 0
  upper : ∀ e, |vectorFn data.upper e| ≤ B
  cost : ∀ e, |vectorFn data.cost e| ≤ 1

/-- Absolute size of a reduced demand is at most its threshold. -/
-- Sketch: Its entries are F, −F, or zero.
theorem demandInt_abs_le (F : ℕ) (v : Fin P.n) :
    |P.demandInt F v| ≤ (F : ℤ) := by
  unfold demandInt
  split
  · simp
  · split <;> simp

/-- Absolute size of an integral reduced cost is at most one. -/
-- Sketch: Original edges have cost zero, auxiliary edges cost one.
theorem redCostInt_abs_le (e : Fin P.redEdges) :
    |P.redCostInt e| ≤ 1 := by
  refine Fin.addCases ?_ ?_ e <;> intro i <;> simp [redCostInt]

/-- Every retained exact grid-data entry fits the stated common
integer scale at the actual threshold. -/
-- Sketch: Convert the existing uniform real graph and capacity
-- bounds to integers, then multiply the signed threshold by B¹⁰⁰.
theorem ExactGridData.Rep.range {F : ℕ} {data : P.ExactGridData}
    (hcap : ∀ e, 0 < P.cap e) (hF : F ≤ P.capSum)
    (h : ExactGridData.Rep P F (100 * scaleBits P.decisionScale) data) :
    ExactGridData.Range P data ((2 : ℤ) ^ scaleBits P.decisionScale) := by
  let B : ℤ := 2 ^ scaleBits P.decisionScale
  let d := P.thresholdProblem F hF hcap
  have hcast : (B : ℝ) = dyadicScale P.decisionScale := by
    simp [B, dyadicScale]
  have hBR : P.decisionScale ≤ (B : ℝ) := (le_dyadicScale _).trans_eq hcast.symm
  have hB : 2 ≤ B := by
    exact_mod_cast P.decisionScale_two_le.trans hBR
  have hsize := (P.reduced_graphSize_le F hF hcap).trans hBR
  change (P.n : ℝ) + P.redEdges ≤ (B : ℝ) at hsize
  have hNr : (P.n : ℝ) ≤ (B : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) P.redEdges]
  have hMr : (P.redEdges : ℝ) ≤ (B : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) P.n]
  have hden : (data.denom : ℤ) = B ^ 100 := by
    rw [h.denom, Nat.cast_pow]
    simp only [B, Nat.cast_ofNat, ← pow_mul]
    rw [Nat.mul_comm]
  have hFr : (F : ℝ) ≤ (B : ℝ) := by
    have hF' : (F : ℝ) ≤ P.capSum := by exact_mod_cast hF
    linarith [P.capSum_succ_le_scale]
  have hFi : (F : ℤ) ≤ B := by exact_mod_cast hFr
  have hNi : (P.n : ℤ) ≤ B := by exact_mod_cast hNr
  have hMi : (P.redEdges : ℤ) ≤ B := by exact_mod_cast hMr
  change ExactGridData.Range P data B
  refine ⟨hB, hNi, hMi, hden.le, ?_, ?_, ?_, ?_⟩
  · intro v
    have hp : (2 : ℤ) ^ (100 * scaleBits P.decisionScale) = B ^ 100 := by
      dsimp only [B]
      rw [← pow_mul, Nat.mul_comm]
    rw [h.demand, hp, abs_mul,
      abs_of_nonneg (pow_nonneg (by omega : 0 ≤ B) _)]
    calc
      _ ≤ B ^ 100 * B := mul_le_mul_of_nonneg_left
        ((P.demandInt_abs_le F v).trans hFi) (pow_nonneg (by omega) _)
      _ = _ := (pow_succ B 100).symm
  · intro e
    rw [h.lower]
  · intro e
    rw [h.upper]
    have hh : ((P.redHi F e : ℤ) : ℝ) = (P.reduced F hcap).cap e := by
      rw [← P.reduced_upper_int F hcap]
      change _ = _ - 0
      rw [sub_zero]
    have h0 : (0 : ℝ) ≤ (P.reduced F hcap).cap e := by
      unfold BlockInstance.cap
      linarith [(P.reduced F hcap).lower_lt_upper e]
    have hcr := (d.data.cap_le e).trans hBR
    have hcapR : |((P.redHi F e : ℤ) : ℝ)| ≤ (B : ℝ) := by
      rw [hh, abs_of_nonneg h0]
      exact hcr
    exact_mod_cast hcapR
  · intro e
    rw [h.cost]
    exact P.redCostInt_abs_le e

end BlockFlow.MaxFlow.Input
