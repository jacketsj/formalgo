import BlockFlow.Applications.Scaling.Piecewise.ArithmeticChain

/-! # Tangent clipping regressions

The exact scalar provider checks both branches and the matching
slope at the junction. The upper branch has constant slope.
-/
namespace BlockFlow.Applications.Scaling.Piecewise.Arithmetic

open BlockFlow.Spec

example : evalExact (clipValueGradM 3 (1 / 2 : ℝ)) = (1 / 8, 3 / 4) := by
  rw [clipValueGradM_exact]
  norm_num [clipped, slope, SmoothClip.splice]

example : evalExact (clipValueGradM 3 (1 : ℝ)) = (1, 3) := by
  rw [clipValueGradM_exact]
  norm_num [clipped, slope, SmoothClip.splice]

example : evalExact (clipValueGradM 3 (2 : ℝ)) = (4, 3) := by
  rw [clipValueGradM_exact]
  norm_num [clipped, slope, SmoothClip.splice]

example : evalExact (clipValueGradM 0 (0 : ℝ)) = (1, 0) := by
  rw [clipValueGradM_exact]
  norm_num [clipped, slope, SmoothClip.splice]

end BlockFlow.Applications.Scaling.Piecewise.Arithmetic
