import BlockFlow.MaxFlow.Return.Spec
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-!
# One word program from original graph and compact proposal to answer

This includes sorting, packing, residual traversal, checking and
recovery. The proposal itself is an input to this program.
-/

namespace BlockFlow.MaxFlow.Return

set_option maxHeartbeats 9000000 in
-- The compiler expands nested digit passes and two distinct graph scans.
set_option maxRecDepth 8192 in
build_word compiled from solves

end BlockFlow.MaxFlow.Return
