import BlockFlow.Impl.Settings.Words.Machine
import BlockFlow.Impl.Settings.Words.Law
import BlockFlow.Impl.Settings.HierarchyWidth

/-! Exact public operation bound of the compiled shape settings.
All variable loops are powers and binary logarithms; their
actual loop counts appear in the returned trial record. -/
namespace BlockFlow.Impl.Settings.Words.Execution
open Engine Engine.Library BlockFlow.Impl.Sampling

-- Sketch: Read the five counted logarithms from the actual
-- settings output. All remaining power and scalar charges
-- are the initial public step and conditioning computation.
theorem fee_counts (x : Input) : fee x=
    let t := (settings x).2.2
    2*exponent x+2*clog (1+1300*m x+dim (m x) (count x))+
      4*t.2.1+6*t.2.2.1+2*t.2.2.2.2.2+2*t.1+2*t.2.2.2.1+106 := by
  rw [fee_eq]
  unfold work paramWork rangeWork iterationWork finishWork settings finish iteration
  dsimp only
  rw [show up (precisionInput x).2.2=up (range (geometryInput x)) from rfl,
    show down (precisionInput x).2.2=down (range (geometryInput x)) from rfl,
    show halves (iterations (precisionInput x) (log (halfRatio (precisionInput x))))=log (halfRatio (precisionInput x)) from rfl]
  omega


end BlockFlow.Impl.Settings.Words.Execution
