import BlockFlow.Impl.Fair.WeightDivisor
import BlockFlow.Impl.Fair.WeightSolveCode
import BlockFlow.Impl.Fair.WeightSolveCost

/-! One initialized controller from the signed layouts to the cut or mean flow. -/

namespace BlockFlow.Impl.Fair.WeightLoop.Solve
open Engine MachineKit.Control

set_option synthInstance.maxSize 32768 in
set_option synthInstance.maxHeartbeats 3000000 in
-- The cached countdown preserves the entry divisor through every round.
noncomputable def tree : InvariantProgram program.kernel :=
  .thenDo (.thenDo (.cached initCode initTree) (.cached savedCode savedTree))
    (.cached finishCode finishTree)

set_option synthInstance.maxSize 32768 in
set_option maxHeartbeats 5000000 in
-- Compose three checked regions with the same saved scalar.
noncomputable def code := compile_invariant_region(tree)

set_option synthInstance.maxSize 32768 in
set_option maxHeartbeats 5000000 in
-- Install the initialized solver and the final division together.
build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.WeightLoop.Solve
