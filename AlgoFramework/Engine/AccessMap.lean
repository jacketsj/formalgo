import Engine.AccessCompiler
import Engine.AccessView

namespace Engine.Access.View
open Formalgo

theorem linear (t : Tree) :
    ∃ C : ℕ, (tdWordRAM (operations (driver (t.emit 0)))).SolvableWithin (spec (request t))
      (fun p => C * MachineKit.length p) := by
  machine_transfer t.linear
  exact refines t

@[machine_frontend Engine.Access.View.spec]
def compile : MachineKit.Frontend := fun s => do
  let t ← quoteWith ``read ``write ``request s.appArg!
  return Lean.mkApp (Lean.mkConst ``linear) t

end Engine.Access.View
