import Engine.FixedGridAssemble
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-! Word program for the charged sparse prefix scan and block header fill. -/

namespace Engine.FixedGrid.Storage.Assemble

set_option maxHeartbeats 5000000 in
-- The compiler certifies the prefix carry, the indexed fill and the
-- list layouts of all three returned tables in one proof.
set_option synthInstance.maxHeartbeats 1000000 in
build_word compiled from solves

end Engine.FixedGrid.Storage.Assemble
