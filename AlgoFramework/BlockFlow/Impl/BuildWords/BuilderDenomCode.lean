import BlockFlow.Impl.BuildWords.BuilderCoefficientLive
import MachineKit.Retain

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords MachineKit.Control

-- The retained raw frame has a wide concrete layout.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable def retainedDenomTree : InvariantProgram denomPlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain Guard.code Guard.tree Input)) (.infer _)
set_option maxHeartbeats 12000000 in
-- Isolate the single guarded denominator before composing all row fields.
noncomputable def denomStageCode := compile_invariant_region(retainedDenomTree)


end BlockFlow.Impl.BuildWords.BuilderFrame
