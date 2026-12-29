import Engine.AccessEmit
import Engine.AccessDriver
import Engine.Normalize

namespace Engine.Access
open Formalgo

theorem Tree.linear (t : Tree) :
    ∃ C : ℕ, (tdWordRAM (operations (driver (t.emit 0)))).SolvableWithin (spec t.request)
      (fun p => C * MachineKit.length p) := Access.linear t.implements

theorem Tree.linearAs (f : Request) (t : Tree) (h : t.request = f) :
    ∃ C : ℕ, (tdWordRAM (operations (driver (t.emit 0)))).SolvableWithin (spec f)
      (fun p => C * MachineKit.length p) := by
  subst f
  exact t.linear

@[machine_frontend Engine.Access.spec]
def compile : MachineKit.Frontend := fun s => do
  let (t, h) ← reflectRequest s.appArg!
  return Lean.mkApp3 (Lean.mkConst ``Tree.linearAs) s.appArg! t h

end Engine.Access
