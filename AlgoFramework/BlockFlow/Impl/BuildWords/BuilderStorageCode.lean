import BlockFlow.Impl.BuildWords.BuilderStorage

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine MachineKit.Control

-- The storage and prefix tables are lifted whole through each cached call.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000 in
noncomputable def finishCode := compile_invariant_region(finishTree)
noncomputable def finishCached : InvariantProgram finishPlan.kernel := .cached finishCode finishTree

end BlockFlow.Impl.BuildWords.BuilderFrame
