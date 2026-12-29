import BlockFlow.Applications.Scaling.SmoothClip.Arithmetic.Chain
import BlockFlow.Applications.Power.Arithmetic.Rows

/-! # Scalar-service regressions for exponentiation and clipping

Odd exponents, the constant-power case, and each clipping regime
are evaluated under the exact scalar provider.
-/
namespace BlockFlow.Applications.Scaling.SmoothClip.Arithmetic

open BlockFlow.Spec BlockFlow.Applications.Power.Arithmetic

example : evalExact (powM (1 : ℝ) 3 5) = 243 := by
  rw [powM_exact]
  norm_num

example : evalExact (valueGradM 0 (0 : ℝ)) = (1,0) := by
  rw [valueGradM_exact]
  norm_num

example : evalExact (clipValueGradM 3 (1/2 : ℝ)) = (1/8,3/4) := by
  rw [clipValueGradM_exact]
  norm_num [clip,first,splice]

example : evalExact (clipValueGradM 3 (1 : ℝ)) = (1,3) := by
  rw [clipValueGradM_exact]
  norm_num [clip,first,splice]

example : evalExact (clipValueGradM 3 (2 : ℝ)) = (7,9) := by
  rw [clipValueGradM_exact]
  norm_num [clip,first,splice,coef,top]

end BlockFlow.Applications.Scaling.SmoothClip.Arithmetic
