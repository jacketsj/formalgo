import BlockFlow.Impl.GridExit.Floor
import BlockFlow.Approx.CMGRoundedGrid

/-!
# Charged rounded projection oracle

For a publicly bounded scaled projection coordinate, the exact
fixed-grid floor is implemented by a finite comparison search and
one rational constant request. The search cost is independent of
the replies. Its equality premise is a magnitude bound on the
scaled coordinate, so it can be checked using the projection's
range estimates.
-/
namespace BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
open Engine BlockFlow.Spec BlockFlow.Impl.GridExit BlockFlow.Approx

/-- Floor `D*x` within a public symmetric bracket and divide by D.
The bracket permits absolute scaled values up to `2^b`. -/
def roundM {V : Type} (b D : ℕ) (x : V) : Method (OpRet V) V := do
  let z ← floorBracketM D x (b+2) (-(2:ℤ)^(b+1)) ((2:ℤ)^(b+1))
  Method.ask (R := OpRet V) (.const ((z:ℚ)/(D:ℚ)))

/-- Number of scalar requests on every comparison path. -/
def roundFee (b : ℕ) := 2*(b+2)+1

-- Sketch: The bracket has fixed depth, and its result is returned by
-- one constant request irrespective of the comparisons.
theorem roundM_within {V : Type} (b D : ℕ) (x : V) (hCost : ℕ) :
    (roundM b D x).Within (opFee hCost) (roundFee b) := by
  unfold roundM roundFee
  apply (floorBracketM_within D x (b+2) _ _ hCost).bind
  intro z
  exact Method.within_ask (R := OpRet V) (.const ((z:ℚ)/(D:ℚ))) (opFee hCost)

-- Sketch: The scaled value lies strictly below the upper endpoint
-- and above the lower endpoint. The bracket exactness theorem then
-- identifies the integer returned by the search.
theorem roundM_eval (b D : ℕ) (x : ℝ) (hD : 0 < D)
    (hx : |(D:ℝ)*x| ≤ (2:ℝ)^b) :
    evalExact (roundM b D x) = gridFloorReal D x := by
  have hp : 0 < (2:ℝ)^b := by positivity
  have h := abs_le.mp hx
  have hlo : ((-(2:ℤ)^(b+1):ℤ):ℝ) ≤ (D:ℝ)*x := by
    push_cast
    rw [pow_succ]
    linarith
  have hhi : (D:ℝ)*x < (((2:ℤ)^(b+1):ℤ):ℝ) := by
    push_cast
    rw [pow_succ]
    linarith
  have hwidth : (2:ℤ)^(b+1) - (-(2:ℤ)^(b+1)) = (2:ℤ)^(b+2) := by
    rw [show b+2 = (b+1)+1 by omega, pow_succ]
    ring
  unfold roundM
  simp only [evalExact_bind]
  rw [floorBracketM_eval D x (b+2) _ _ hD hlo hhi hwidth]
  change ((((⌊(D:ℝ)*x⌋:ℤ):ℚ) / (D:ℚ) : ℚ) : ℝ) = _
  push_cast
  rw [mul_comm (D:ℝ) x]
  rfl

end BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
