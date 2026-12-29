import Engine.FixedGridPackForest
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-! Word program for the charged two prefix scans and compact heap descriptors. -/

namespace Engine.FixedGrid.Storage.PackForest

set_option maxHeartbeats 5000000 in
-- The compiler certifies the prefix carry, the indexed fill and the
-- list layouts of all three returned tables in one proof.
set_option synthInstance.maxHeartbeats 1000000 in
build_word compiled from solves

end Engine.FixedGrid.Storage.PackForest
