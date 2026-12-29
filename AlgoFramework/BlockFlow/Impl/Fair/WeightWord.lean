import BlockFlow.Impl.Fair.WeightController
import BlockFlow.Impl.Fair.WeightAdvanceCode
import BlockFlow.Impl.Fair.WeightCombineCode
import BlockFlow.Impl.Fair.WeightRequestCode
import BlockFlow.Impl.Fair.WeightReplyCode

/-! Install four retained regions behind one countdown guard. -/

namespace BlockFlow.Impl.Fair.WeightLoop

open Engine MachineKit.Control

set_option synthInstance.maxSize 32768 in
set_option synthInstance.maxHeartbeats 5000000 in
-- Check the common state layout of the four cached regions.
noncomputable def stepTree : InvariantProgram stepPlan.kernel :=
  .thenDo (.thenDo (.thenDo (.cached requestCode requestTree) (.cached replyCode replyTree))
    (.cached combineCode combineTree)) (.cached advanceCode advanceTree)

set_option synthInstance.maxSize 32768 in
noncomputable def tree : InvariantProgram controller :=
  .loop (Countdown.more remaining flag) bound (.expand (Countdown.expand stepPlan step_cost) stepTree)

set_option synthInstance.maxSize 32768 in
set_option synthInstance.maxHeartbeats 5000000 in
-- Layout inference spans two copies of the immutable graph.
set_option maxHeartbeats 15000000 in
-- The iteration bound and guard enclose the entire response and update.
noncomputable def code := compile_invariant_region(tree)

set_option synthInstance.maxSize 32768 in
set_option maxHeartbeats 5000000 in
-- Install the full retained loop at the word boundary.
build_word compiled from (Mobile.certificate code loop_solves)

end BlockFlow.Impl.Fair.WeightLoop
