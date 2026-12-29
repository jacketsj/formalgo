import Engine.FixedGridRatioWord

/-! Ratio conversion executes the same truncation as the mathematical
fixed-grid encoder, including mixed-sign inputs and zero branches. -/

namespace FixedGridRatioTest
open Engine.FixedGrid

#machine_check ofRatioCompiled

example : ofRatio 8 (2, 0) 3 = (5, 0) := rfl
example : ofRatio 8 (0, 2) 3 = (0, 5) := rfl
example : ofRatio 8 (7, 5) 3 = (5, 0) := rfl
example : ofRatio 8 (5, 7) 3 = (0, 5) := rfl
example : ofRatio 8 (5, 5) 3 = (0, 0) := rfl
example : ofRatio 0 (3, 0) 3 = (0, 0) := rfl
example : ofRatio 8 (3, 0) 0 = (0, 0) := rfl

example : ofRatio 8 (3, 8) 7 = truncateReal 8 (raw (3, 8) / 7) :=
  ofRatio_eq_truncateReal _ _ _

example : ofRatioWork (64, ((29, 7), 5)) ≤ 4 * (6 + 6) + 8 := by
  exact ofRatio_work_le_bits (s := 6) (n := 6) (by decide) (by decide)

end FixedGridRatioTest
