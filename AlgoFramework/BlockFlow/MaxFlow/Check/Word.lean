import BlockFlow.MaxFlow.Check.Verify
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-!
# Integral max-flow certificate checker on word RAM

D27. Compile the checked plan with its independent graph-level
postcondition. The machine price adds input encoding to the two
allocations and two indexed scans.
-/

namespace BlockFlow.MaxFlow.Check

set_option maxHeartbeats 2500000 in
-- The generated proof contains both traversals and an eight-part test.
set_option maxRecDepth 8192 in
build_word compiled from solves

end BlockFlow.MaxFlow.Check
