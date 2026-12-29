import BlockFlow.Impl.BuildWords.BuilderColumns

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine MachineKit.Control

-- The retained frame and sparse record outputs have nested layouts.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000 in
noncomputable def columnCode := compile_invariant_region(columnTree)
noncomputable def columnCached : InvariantProgram columnPlan.kernel := .cached columnCode columnTree

set_option maxHeartbeats 20000000 in
noncomputable def recordCode := compile_invariant_region(recordTree)
noncomputable def recordCached : InvariantProgram recordPlan.kernel := .cached recordCode recordTree

end BlockFlow.Impl.BuildWords.BuilderFrame
