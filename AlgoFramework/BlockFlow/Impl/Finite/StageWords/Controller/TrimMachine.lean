import BlockFlow.Impl.Finite.StageWords.Controller.Trim

/-! Compiled complete physical singleton trim. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Trim
open Engine MachineKit.Control

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
build_word compiled from solves

end BlockFlow.Impl.Finite.Outer.StageWords.Trim
