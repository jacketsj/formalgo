import Engine.Library.EulerWords.BinaryLoopBound
import MachineKit.QuoteInvariantProgram

/-! Reusable invariant-guided program tree for the complete
binary rounding loop, available as a component of a larger
integer grid-exit region. -/

namespace Engine.Library.EulerWords.BinaryLoop
open Engine MachineKit.Control

def kernel := invariantController id active body answer

def tree : InvariantProgram kernel :=
  .thenDo (.thenDo (.infer (Kernel.act id))
    (.loop active loopBound (.expand expansion (.infer iterationPlan.kernel))))
    (.infer (Kernel.act answer))

def algorithm : Algorithm output := ⟨kernel,work,solves⟩

end Engine.Library.EulerWords.BinaryLoop
