import BlockFlow.Impl.Fair.WeightStep
import Engine.RationalZipFold
import MachineKit.Retain

/-! The running sum takes ownership of the left side of an aligned addition. -/

namespace BlockFlow.Impl.Fair.WeightLoop
open Engine Engine.RationalWords MachineKit.Control

noncomputable def combineTree : InvariantProgram combinePlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain ZipFold.code ZipFold.tree Saved)) (.infer _)

set_option maxHeartbeats 8000000 in
-- Compose the retained zip-fold region with the surrounding projections.
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 32768 in
noncomputable def combineCode := compile_invariant_region(combineTree)

end BlockFlow.Impl.Fair.WeightLoop
