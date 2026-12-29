import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Probability measures on the two end collars of a band

After rescaling the physical long coordinate of a
`1/4 + 1 + 1/4 = 3/2` rectangle to `[0,1]`, the two collar intervals have
length `1/6`.  Multiplying their restricted Lebesgue measures by `6` gives
the exact probability measures used to define the two collar averages.
-/

open scoped unitInterval ENNReal

namespace SdpBounds
namespace BandEndMeasures

open MeasureTheory

/-- The point `1/6` in the unit interval. -/
noncomputable def oneSixth : unitInterval :=
  ⟨1 / 6, by norm_num, by norm_num⟩

/-- The point `5/6` in the unit interval. -/
noncomputable def fiveSixths : unitInterval :=
  ⟨5 / 6, by norm_num, by norm_num⟩

/-- Normalized measure on the first sixth of the long coordinate. -/
noncomputable def leftEndMeasure : Measure unitInterval :=
  (6 : ℝ≥0∞) •
    (volume : Measure unitInterval).restrict (Set.Ico 0 oneSixth)

/-- Normalized measure on the last sixth of the long coordinate. -/
noncomputable def rightEndMeasure : Measure unitInterval :=
  (6 : ℝ≥0∞) •
    (volume : Measure unitInterval).restrict (Set.Ico fiveSixths 1)

noncomputable instance leftEndMeasure_isProbability :
    IsProbabilityMeasure leftEndMeasure := by
  constructor
  simp [leftEndMeasure, oneSixth]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

noncomputable instance rightEndMeasure_isProbability :
    IsProbabilityMeasure rightEndMeasure := by
  constructor
  simp [rightEndMeasure, fiveSixths]
  rw [show (1 - 5 / 6 : ℝ) = 1 / 6 by norm_num]
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 6)]
  norm_num
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

theorem measurableSet_leftEnd : MeasurableSet (Set.Ico 0 oneSixth) :=
  measurableSet_Ico

theorem measurableSet_rightEnd : MeasurableSet (Set.Ico fiveSixths 1) :=
  measurableSet_Ico

end BandEndMeasures
end SdpBounds
