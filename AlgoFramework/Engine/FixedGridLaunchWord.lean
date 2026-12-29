import Engine.FixedGridLaunch
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-! Word program for the charged complete sparse setup and zero-state initialization. -/

namespace Engine.FixedGrid.Storage.Launch

set_option maxHeartbeats 18000000 in
-- The compiler certifies the prefix carry, the indexed fill and the
-- list layouts of all three returned tables in one proof.
set_option synthInstance.maxHeartbeats 1000000 in
build_word compiled from solves

end Engine.FixedGrid.Storage.Launch
