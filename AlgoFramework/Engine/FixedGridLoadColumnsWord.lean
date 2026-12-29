import Engine.FixedGridLoadColumns
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-! Charged sizing and batch loading as one word program. -/

namespace Engine.FixedGrid.Storage.LoadColumns

set_option maxHeartbeats 12000000 in
-- The generated proof covers every allocation and nested point update.
set_option synthInstance.maxHeartbeats 1000000 in
build_word compiled from solves

end Engine.FixedGrid.Storage.LoadColumns
