import BlockFlow.Impl.Fair.ProgressPlan
import Engine.Library.SegmentTranspose
import MachineKit.Retain

/-! Compile the transpose with the immutable caller tables still live. -/

namespace BlockFlow.Impl.Fair.ProgressWords
open Engine Engine.Library MachineKit.Control

noncomputable def tree : InvariantProgram program.kernel :=
  .thenDo (.cached prepCode prepTree)
    (InvariantProgram.retain SegmentTranspose.code SegmentTranspose.tree Saved)

set_option maxHeartbeats 4000000 in
-- Compose the cached preparation and retained transpose regions.
set_option synthInstance.maxSize 32768 in
set_option synthInstance.maxHeartbeats 2000000 in
noncomputable def code := compile_invariant_region(tree)

end BlockFlow.Impl.Fair.ProgressWords
