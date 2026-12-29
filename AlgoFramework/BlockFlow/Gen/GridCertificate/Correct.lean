import BlockFlow.Gen.GridCertificate.IntegerPlan

/-!
# Real interpretation of the exact grid certificate

The stored integer gradient numerator is μ times the real
reduced gradient, its gap numerator is μ² times the real
gap term, and its objective numerator is μ times the real
objective. Thus the exact integer comparisons implement
the real stopping and positive decision inequalities.
-/

namespace BlockFlow.Gen.GridCertificate

open Engine Engine.Library BlockFlow.Gen.BinaryRounding Finset

variable {n m : ℕ}

/-- The real flow represented by the common-grid numerator. -/
noncomputable def Input.realFlow (a : Input n m) (e : Fin m) : ℝ :=
  ((vectorFn a.flow e : ℤ) : ℝ) / a.denom

/-- The real price represented on that same grid. -/
noncomputable def Input.realPrice (a : Input n m) (v : Fin n) : ℝ :=
  ((vectorFn a.price v : ℤ) : ℝ) / a.denom

/-- The actual reduced gradient for the integral linear cost. -/
noncomputable def Input.realGradient (a : Input n m) (e : Fin m) : ℝ :=
  ((vectorFn a.cost e : ℤ) : ℝ) - (storedGraph a.graph).grad a.realPrice e

/-- The real edge gap term in the zero-lower integral box. -/
noncomputable def Input.realGap (a : Input n m) (e : Fin m) : ℝ :=
  max (a.realGradient e * a.realFlow e)
    (-(a.realGradient e * (((vectorFn a.upper e : ℤ) : ℝ) - a.realFlow e)))

/-- The real linear objective. -/
noncomputable def Input.realObjective (a : Input n m) : ℝ :=
  ∑ e, ((vectorFn a.cost e : ℤ) : ℝ) * a.realFlow e

/-- The stopping test's real excess when ε=1. -/
noncomputable def Input.realExcess (a : Input n m) : ℝ :=
  2 * (∑ e, a.realGap e) - a.realObjective

/-- The gradient numerator has exactly one denominator factor. -/
-- Sketch: Clear the two endpoint price denominators.
theorem Input.gradientNum_cast (a : Input n m) (hμ : 0 < a.denom) (e : Fin m) :
    (a.gradientNum e : ℝ) = (a.denom : ℝ) * a.realGradient e := by
  have hμ' : (0 : ℝ) < a.denom := by exact_mod_cast hμ
  simp [Input.gradientNum, Input.realGradient, Digraph.grad, storedGraph, Input.realPrice]
  field_simp

/-- The represented flow numerator equals μ times the real flow. -/
-- Sketch: Clear its denominator.
theorem Input.flowNum_cast (a : Input n m) (hμ : 0 < a.denom) (e : Fin m) :
    ((vectorFn a.flow e : ℤ) : ℝ) = (a.denom : ℝ) * a.realFlow e := by
  have hμ' : (0 : ℝ) < a.denom := by exact_mod_cast hμ
  unfold Input.realFlow
  field_simp

/-- The integral slack numerator equals μ times the real slack. -/
-- Sketch: Apply flowNum_cast and distribute the common denominator.
theorem Input.slackNum_cast (a : Input n m) (hμ : 0 < a.denom) (e : Fin m) :
    (((a.denom : ℤ) * vectorFn a.upper e - vectorFn a.flow e : ℤ) : ℝ) =
      (a.denom : ℝ) * (((vectorFn a.upper e : ℤ) : ℝ) - a.realFlow e) := by
  push_cast
  rw [a.flowNum_cast hμ e]
  ring

/-- The gap maximum numerator is exactly μ² times its real
counterpart, including either sign of the reduced gradient. -/
-- Sketch: Clear the gradient and flow/slack denominators,
-- then factor the nonnegative common multiplier out of max.
theorem Input.gapNum_cast (a : Input n m) (hμ : 0 < a.denom) (e : Fin m) :
    (a.gapNum e : ℝ) = (a.denom : ℝ) ^ 2 * a.realGap e := by
  unfold Input.gapNum Input.realGap
  rw [Int.cast_max, Int.cast_mul, Int.cast_neg, Int.cast_mul,
    a.gradientNum_cast hμ e, a.flowNum_cast hμ e, a.slackNum_cast hμ e]
  rw [mul_max_of_nonneg _ _ (sq_nonneg (a.denom : ℝ))]
  congr 1 <;> ring

/-- The objective numerator on an edge has denominator μ. -/
-- Sketch: Use the flow numerator equality in the linear product.
theorem Input.objectiveNum_cast (a : Input n m) (hμ : 0 < a.denom) (e : Fin m) :
    (a.objectiveNum e : ℝ) =
      (a.denom : ℝ) * ((vectorFn a.cost e : ℤ) : ℝ) * a.realFlow e := by
  unfold Input.objectiveNum
  push_cast
  rw [a.flowNum_cast hμ e]
  ring

/-- Actual accumulated gap numerator equals μ² times the
mathematical gap sum. -/
-- Sketch: Sum gapNum_cast over the finite edge set.
theorem testPlan_gap_cast (a : Input n m) (hμ : 0 < a.denom) :
    ((testPlan a).value.gap : ℝ) = (a.denom : ℝ) ^ 2 * ∑ e, a.realGap e := by
  rw [testPlan_value]
  simp only [finish]
  rw [Int.cast_sum, mul_sum]
  exact sum_congr rfl fun e _ => a.gapNum_cast hμ e

/-- Actual objective numerator equals μ times the mathematical
linear objective. -/
-- Sketch: Sum objectiveNum_cast.
theorem testPlan_objective_cast (a : Input n m) (hμ : 0 < a.denom) :
    ((testPlan a).value.objective : ℝ) = (a.denom : ℝ) * a.realObjective := by
  rw [testPlan_value]
  simp only [finish, Input.realObjective]
  rw [Int.cast_sum, mul_sum]
  apply sum_congr rfl
  intro e _
  rw [a.objectiveNum_cast hμ e, mul_assoc]

/-- Actual certificate excess is represented exactly over μ². -/
-- Sketch: Combine the accumulated objective and gap scaling.
theorem testPlan_excess_cast (a : Input n m) (hμ : 0 < a.denom) :
    ((testPlan a).value.excess : ℝ) = (a.denom : ℝ) ^ 2 * a.realExcess := by
  have he : (testPlan a).value.excess =
      2 * (testPlan a).value.gap - (a.denom : ℤ) * (testPlan a).value.objective := by
    rw [testPlan_value]
    rfl
  rw [he]
  push_cast
  rw [testPlan_gap_cast a hμ, testPlan_objective_cast a hμ]
  unfold Input.realExcess
  ring

/-- The actual accepted flag is exactly the real stopping
criterion at additive accuracy 1/4. -/
-- Sketch: Cast the integer comparison, then cancel the positive
-- common denominator factor.
theorem testPlan_passes_iff (a : Input n m) (hμ : 0 < a.denom) :
    (testPlan a).value.passes = true ↔ a.realExcess ≤ 1 / 4 := by
  have hc : (testPlan a).value.passes = true ↔
      4 * (testPlan a).value.excess ≤ (a.denom : ℤ) ^ 2 := by
    rw [testPlan_value]
    simp [finish, pow_two]
  rw [hc]
  have hμ' : (0 : ℝ) < a.denom := by exact_mod_cast hμ
  constructor
  · intro h
    have hr : (4 : ℝ) * ((testPlan a).value.excess : ℝ) ≤ (a.denom : ℝ) ^ 2 :=
      by exact_mod_cast h
    rw [testPlan_excess_cast a hμ] at hr
    have hp := (mul_le_mul_iff_right₀ (pow_pos hμ' 2)).mp
      (show (a.denom : ℝ) ^ 2 * (4 * a.realExcess) ≤ (a.denom : ℝ) ^ 2 * 1 by
        nlinarith only [hr])
    linarith
  · intro h
    have hr : (4 : ℝ) * ((testPlan a).value.excess : ℝ) ≤ (a.denom : ℝ) ^ 2 := by
      rw [testPlan_excess_cast a hμ]
      have hp := mul_le_mul_of_nonneg_left (show 4 * a.realExcess ≤ 1 by linarith)
        (sq_nonneg (a.denom : ℝ))
      nlinarith only [hp]
    exact_mod_cast hr

/-- The actual positive flag is exactly the real objective
threshold test. -/
-- Sketch: Cast the integer comparison and cancel μ>0.
theorem testPlan_positive_iff (a : Input n m) (hμ : 0 < a.denom) :
    (testPlan a).value.positive = true ↔ a.realObjective < 1 / 2 := by
  have hc : (testPlan a).value.positive = true ↔
      2 * (testPlan a).value.objective < (a.denom : ℤ) := by
    rw [testPlan_value]
    simp [finish]
  rw [hc]
  have hμ' : (0 : ℝ) < a.denom := by exact_mod_cast hμ
  constructor
  · intro h
    have hr : (2 : ℝ) * ((testPlan a).value.objective : ℝ) < (a.denom : ℝ) :=
      by exact_mod_cast h
    rw [testPlan_objective_cast a hμ] at hr
    have hp := (mul_lt_mul_iff_right₀ hμ').mp
      (show (a.denom : ℝ) * (2 * a.realObjective) < (a.denom : ℝ) * 1 by
        nlinarith only [hr])
    linarith
  · intro h
    have hr : (2 : ℝ) * ((testPlan a).value.objective : ℝ) < (a.denom : ℝ) := by
      rw [testPlan_objective_cast a hμ]
      have hp := mul_lt_mul_of_pos_left (show 2 * a.realObjective < 1 by linarith) hμ'
      nlinarith only [hp]
    exact_mod_cast hr

end BlockFlow.Gen.GridCertificate
