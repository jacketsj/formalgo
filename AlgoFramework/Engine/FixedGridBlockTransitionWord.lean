import Engine.FixedGridBlockTransition

/-! The selected block arithmetic transition is compiled as one word
program, so the intermediate root and rate flow to the price writes
without supplying a separate arithmetic result at the boundary. -/

namespace Engine.FixedGrid.BlockTransition

set_option maxHeartbeats 10000000 in
set_option synthInstance.maxHeartbeats 1000000 in
-- Elaborate the nested root and correction traversals together.
build_word compiled from solves

end Engine.FixedGrid.BlockTransition
