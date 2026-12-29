import Engine.FlagRetryInvariant
import Engine.FlagRetryOwned
import MachineKit.QuoteInvariantProgram

/-!
# Compiling sliced retries around an arbitrary callback

The original header and bit tape remain in a separate frame while
the callback owns a copy and a slice. The retry invariant depends
only on the size bound for a single invocation.
-/

namespace Engine.FlagRetry

open MachineKit.Control Engine.SlicedRetry

variable {P A : Type} [Layout P] [Layout A]
variable (copy : Algorithm (fun x : P => (x, x)))
variable {f : P × List Nat → A × Nat} (a : Algorithm f)
variable (tree : InvariantProgram a.kernel)

def ownedNextTree : InvariantProgram (ownedNextPlan copy f a).kernel :=
  let call := InvariantProgram.thenDo (.infer (fetch copy (A := A)).kernel)
    (tree.first (Saved P))
  .branch (fun z : State P A => z.1.2.2 = 1) (.infer (Kernel.act preserve))
    (.thenDo call (.infer (Kernel.act advance)))

variable [Inhabited A]

def ownedProgram (b : OutputBound f) : InvariantProgram (ownedPlan copy f a).kernel :=
  let init := Kernel.act (fun x : Input P => (start (A := A) x, 0))
  let active := fun z : State P A => z.2 < z.1.1.2.1
  let loop := InvariantProgram.loop active (iterationBound b (ownedNextPlan copy f a).cost)
    (.expand (ownedExpansion copy f a) (ownedNextTree copy a tree))
  .thenDo (.thenDo (.infer init) loop) (.infer (Kernel.act (fun z : State P A => z.1.2)))

end Engine.FlagRetry
