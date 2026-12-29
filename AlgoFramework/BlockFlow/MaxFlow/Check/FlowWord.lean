import BlockFlow.MaxFlow.Check.FlowValid
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-!
# Verify flow and recover the source side on word RAM

The program takes only the graph, candidate value and edge flows.
Both traversals and the final independent check are compiled here.
-/

namespace BlockFlow.MaxFlow.Check

set_option maxHeartbeats 4200000 in
-- The generated proof composes six table allocations with the
-- residual traversal, two scans and the final predicate.
set_option maxRecDepth 8192 in
build_word flowCompiled from verify_solves

end BlockFlow.MaxFlow.Check
