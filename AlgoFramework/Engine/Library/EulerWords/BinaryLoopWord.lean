import Engine.Library.EulerWords.BinaryLoopBound

/-! Complete checked physical binary rounding loop, using its
explicit live bound to compose the actual repeated bit regions. -/

namespace Engine.Library.EulerWords.BinaryLoop
open MachineKit.Control

set_option maxHeartbeats 20000000 in
set_option synthInstance.maxHeartbeats 3000000 in
set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 4096 in
build_word compiled from (compile_invariant_loop(solves,expansion,loopBound))

end Engine.Library.EulerWords.BinaryLoop
