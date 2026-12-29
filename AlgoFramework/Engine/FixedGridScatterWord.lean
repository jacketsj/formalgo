import Engine.FixedGridScatter
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-! The sparse mutable-state writes and retained stopping norm compile
using the ordinary indexed record representation. -/

namespace Engine.FixedGrid.Storage

set_option maxHeartbeats 3000000 in
-- Elaborate the fixed-width signed row replacements and norm arithmetic.
build_word scatterCompiled from scatterSolves

end Engine.FixedGrid.Storage
