import BlockFlow.MaxFlow.SearchLaw
import BlockFlow.MaxFlow.ReductionSize

/-!
# L7: uniform logarithmic search budget and failure exponent

All queried instances share decisionScale R, with Σu+1≤R.
The logarithmic search budget is at most scaleBits R. Giving
each query risk R⁻⁽ᶜ⁺¹⁾ keeps the whole adaptive search within
the requested failure probability R⁻ᶜ.
-/

namespace BlockFlow.MaxFlow.Input

open BlockFlow.Gen Engine
open scoped ENNReal

variable (P : Input)

/-- The uniform decision scale bounds the initial number of candidate values. -/
-- Sketch: Σu≤m·capMax and the uniform scale dominates that product plus one.
theorem capSum_succ_le_scale : (P.capSum : ℝ) + 1 ≤ P.decisionScale := by
  let T : ℝ := (P.n : ℝ) + P.m + 2
  let U : ℝ := (P.capMax : ℝ) + 2
  have hC : (P.capSum : ℝ) ≤ P.m * (P.capMax : ℝ) := by
    exact_mod_cast P.capSum_le_mul_capMax
  have hT : 2 ≤ T := by
    unfold T
    linarith [Nat.cast_nonneg (α := ℝ) P.n, Nat.cast_nonneg (α := ℝ) P.m]
  have hU : 0 ≤ U := by unfold U; positivity
  have hTU : (P.capSum : ℝ) + 1 ≤ T * U := by
    unfold T U
    nlinarith [Nat.cast_nonneg (α := ℝ) P.m, Nat.cast_nonneg (α := ℝ) P.n,
      Nat.cast_nonneg (α := ℝ) P.capMax,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) P.n) (Nat.cast_nonneg (α := ℝ) P.capMax)]
  calc
    _ ≤ T * U := hTU
    _ ≤ 16 * T ^ 3 * U := by
      apply mul_le_mul_of_nonneg_right _ hU
      have hT2 : 1 ≤ T ^ 2 := by nlinarith
      have hh := mul_le_mul_of_nonneg_left hT2 (show 0 ≤ T by linarith)
      nlinarith only [hh, hT]
    _ = P.decisionScale := rfl

/-- The search's query budget fits the dyadic logarithm of the
uniform data scale. -/
-- Sketch: Apply monotonicity of Nat.clog to capSum+1≤ceil R.
theorem searchBudget_le_bits : P.searchBudget ≤ scaleBits P.decisionScale := by
  unfold searchBudget scaleBits
  apply Nat.clog_mono_right
  have hcast : ((P.capSum + 1 : ℕ) : ℝ) ≤ P.decisionScale := by
    push_cast
    exact P.capSum_succ_le_scale
  exact_mod_cast hcast.trans (Nat.le_ceil _)

/-- The number of threshold queries is logarithmic in input size and capacity. -/
-- Sketch: Combine the dyadic query bound with decisionScale_bits.
theorem searchBudget_log :
    (P.searchBudget : ℝ) ≤
      5 + 3 * Real.logb 2 ((P.n : ℝ) + P.m + 2) + Real.logb 2 ((P.capMax : ℝ) + 2) := by
  exact (show (P.searchBudget : ℝ) ≤ scaleBits P.decisionScale by
    exact_mod_cast P.searchBudget_le_bits).trans P.decisionScale_bits

/-- For failure accounting the query budget is also at most R. -/
-- Sketch: A ceiling binary logarithm is bounded by its integer argument.
theorem searchBudget_le_scale : (P.searchBudget : ℝ) ≤ P.decisionScale := by
  have h : P.searchBudget ≤ P.capSum + 1 := by
    unfold searchBudget
    exact Nat.clog_le_of_le_pow (Nat.le_of_lt (Nat.lt_two_pow_self (n := P.capSum + 1)))
  exact (by exact_mod_cast h : (P.searchBudget : ℝ) ≤ (P.capSum : ℝ) + 1).trans
    P.capSum_succ_le_scale

/-- The sum of all query risks is at most the target risk at exponent c. -/
-- Sketch: Since the query budget ≤R, cancel one power of R.
theorem searchBudget_risk (c : ℕ) :
    (P.searchBudget : ℝ≥0∞) * ENNReal.ofReal (1 / P.decisionScale ^ (c + 1)) ≤
      ENNReal.ofReal (1 / P.decisionScale ^ c) := by
  have hR : 0 < P.decisionScale := by linarith [P.decisionScale_two_le]
  rw [← ENNReal.ofReal_natCast P.searchBudget, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ P.decisionScale * (1 / P.decisionScale ^ (c + 1)) :=
      mul_le_mul_of_nonneg_right P.searchBudget_le_scale (by positivity)
    _ = _ := by rw [pow_succ]; field_simp

/-- Binary search at the strengthened conditional risk has the
requested whole-run polynomial failure bound. -/
-- Sketch: Apply searchLaw_almost and searchBudget_risk.
theorem DecisionOracle.searchLaw_target (c : ℕ)
    (oracle : P.DecisionOracle (ENNReal.ofReal (1 / P.decisionScale ^ (c + 1)))) :
    Almost oracle.searchLaw (fun out => ∃ sol, out = some sol ∧ P.FlowSolved sol)
      (ENNReal.ofReal (1 / P.decisionScale ^ c)) :=
  oracle.searchLaw_almost.trans (P.searchBudget_risk c)

end BlockFlow.MaxFlow.Input
