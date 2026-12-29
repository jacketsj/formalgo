import Engine.FixedGridBegin
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-! Sparse column loading and trial initialization as one word program. -/

namespace Engine.FixedGrid.Storage.Begin

set_option maxHeartbeats 26000000 in
-- The generated proof covers every allocation and nested point update.
set_option synthInstance.maxHeartbeats 2000000 in
build_word compiled from solves

end Engine.FixedGrid.Storage.Begin
