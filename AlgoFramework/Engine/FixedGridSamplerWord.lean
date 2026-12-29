import Engine.FixedGridSampler
import MachineKit.WordDispatch

/-! The two-level sample program calls the shared top and offset-tree
descents, retaining the static block-key array for the second reply. -/

namespace Engine.FixedGrid.Storage

set_option maxHeartbeats 3000000 in
-- Elaborate both indexed heap descents and the compact-column branch.
build_word sampleCompiled from sampleSolves

end Engine.FixedGrid.Storage
