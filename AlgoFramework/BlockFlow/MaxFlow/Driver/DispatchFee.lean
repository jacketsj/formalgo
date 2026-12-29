import BlockFlow.MaxFlow.Driver.Numerical
import BlockFlow.MaxFlow.RefineSearchWork
import BlockFlow.Ipm.Driver.Capped

/-!
# A dispatch allowance computed from the public input

The refinement estimate bounds the product of the number of actions
and the allowance. Divide by a quadratic lower bound on that count
to keep the same exponent after charging every step up front.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open BlockFlow.Impl.Runtime

/-- Uniform scalar allowance per dispatch. The constant is shared by
all graphs at a given failure exponent and scalar price. -/
def dispatchFee (k ell : ℕ) := k * (P.n + P.m + 2) * ell ^ 27

-- Sketch: The stage limits are linear in the scale bit length.
-- The number of possible actions includes their product.
theorem dispatchFee_leeway (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    {a hCost k : ℕ} (hk : refineFactor a hCost ≤ (k : ℝ)) :
    (P.thresholdProblem F hF hcap).refinementAllowance a hCost ≤
      (P.dispatchFee k (scaleBits P.decisionScale) : ℝ) := by
  let d := P.thresholdProblem F hF hcap
  let b := scaleBits P.decisionScale
  have hc : b ^ 2 ≤ actionLimit d.schedule := by
    change b ^ 2 ≤ (8 * b + 12 * b + 2) * (169 * b + 1)
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hb : 0 < b := scaleBits_pos P.decisionScale_two_le
  have hc' : (b : ℝ) ^ 2 ≤ actionLimit d.schedule := by exact_mod_cast hc
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (by positivity) hc')
  refine (P.queryAllowance_le F hF hcap a hCost).trans ?_
  change refineFactor a hCost * _ * (b : ℝ) ^ 29 ≤ _ * (P.dispatchFee k b : ℝ)
  calc
    _ ≤ (k : ℝ) * ((P.n : ℝ) + P.m + 2) * (b : ℝ) ^ 29 := by gcongr
    _ = (b : ℝ) ^ 2 * (P.dispatchFee k b : ℝ) := by
      unfold dispatchFee
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc' (by positivity)

end BlockFlow.MaxFlow.Input
