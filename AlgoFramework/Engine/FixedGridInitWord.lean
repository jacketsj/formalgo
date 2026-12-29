import Engine.FixedGridInit
import MachineKit.WordDispatch

/-! The zero-state construction allocates the retained primal and
column arrays, then builds the initial sampler heap by charged writes. -/

namespace Engine.FixedGrid.Storage

set_option maxHeartbeats 3000000 in
-- Elaborate the two vector allocations and nested heap loading.
build_word initializeCompiled from initializeSolves

end Engine.FixedGrid.Storage
