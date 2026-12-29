import BlockFlow.Impl.Fair.RoutingPrefix
import BlockFlow.Impl.Fair.WeightSolveWord

/-! Compose the physical initializer and initialized weight solver. -/

namespace BlockFlow.Impl.Fair.RoutingWords
open Engine MachineKit.Control WeightLoop

set_option synthInstance.maxSize 32768 in
noncomputable def tree : InvariantProgram program.kernel :=
  .thenDo (.cached prefixCode prefixTree) (.cached Solve.code Solve.tree)

set_option maxHeartbeats 5000000 in
-- Reuse the completed programs at a common layout limit.
set_option synthInstance.maxSize 32768 in
noncomputable def code := compile_invariant_region(tree)

set_option maxHeartbeats 5000000 in
-- Package the single compound program on the word machine.
set_option synthInstance.maxSize 32768 in
build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.RoutingWords
