import BlockFlow.MaxFlow.Pack.Spec
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-!
# Normalization on word RAM

The compiler checks the logarithm, both digit scans, rank assignment
and edge rewriting. The input contains only the public edge table
and its graph dimensions and terminals.
-/

namespace BlockFlow.MaxFlow.Pack

set_option maxHeartbeats 5500000 in
-- The digit loop encloses two traversals and an indexed allocation.
set_option maxRecDepth 8192 in
build_word compiled from solves

end BlockFlow.MaxFlow.Pack
