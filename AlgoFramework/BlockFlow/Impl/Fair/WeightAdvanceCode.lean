import BlockFlow.Impl.Fair.WeightTransfer
import BlockFlow.Impl.Fair.WeightArithmetic

/-! Assemble the three cached phases of the weight update under one frame. -/

namespace BlockFlow.Impl.Fair.WeightLoop

open Engine Engine.RationalWords MachineKit.Control

set_option synthInstance.maxSize 32768 in
set_option synthInstance.maxHeartbeats 5000000 in
-- The caches cover the same carry under distinct internal layouts.
noncomputable def advanceTree : InvariantProgram advancePlan.kernel :=
  .thenDo
    (.expand (.ofEq (Kernel.first_thenDo _ _ Carry))
      (.thenDo (.expand (.ofEq (Kernel.first_thenDo _ _ Carry))
        (.thenDo (.cached gatherCode gatherTree) (.cached transferCode transferTree)))
        (.cached rowCode rowTree)))
    (.infer _)

set_option synthInstance.maxSize 32768 in
set_option synthInstance.maxHeartbeats 5000000 in
-- Resolve the product layouts of the saved graph and action.
set_option maxHeartbeats 5000000 in
-- Reuse all arithmetic code and lower only the final projection.
noncomputable def advanceCode := compile_invariant_region(advanceTree)

end BlockFlow.Impl.Fair.WeightLoop
