import Engine.FixedGridPrepare
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-! Word program for the charged shared heap roots, column arrays and block offsets. -/

namespace Engine.FixedGrid.Storage.Prepare

set_option maxHeartbeats 9000000 in
-- The compiler certifies the prefix carry, the indexed fill and the
-- list layouts of all three returned tables in one proof.
set_option synthInstance.maxHeartbeats 1000000 in
build_word compiled from solves

end Engine.FixedGrid.Storage.Prepare
