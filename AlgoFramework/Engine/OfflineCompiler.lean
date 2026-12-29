import Engine.Offline
import Engine.Image
import Engine.Normalize
import Engine.TraversalCode

namespace Engine.Access.Offline
open Formalgo

theorem compiled (f : Request) (b t e : Tree) (hb : b.request = beginRequest)
    (ht : t.request = f) (he : e.request = endRequest) :
    ∃ C : ℕ, (tdWordRAM (operations (driver (Traversal.code b t e)))).SolvableWithin
      (spec f) (fun q => C * MachineKit.length q) := by
  subst f
  have ok : Traversal.algorithm b t e = program t.request := by
    simp only [Traversal.algorithm, program, hb, he]
  machine_transfer (Traversal.compileLinear _ b t e ok (linear t))
  exact correct t.request

@[machine_frontend Engine.Access.Offline.spec]
def compile : MachineKit.Frontend := fun s => do
  let f := s.appArg!
  let (b, hb) ← reflectRequest (Lean.mkConst ``beginRequest)
  let (t, ht) ← reflectRequest f
  let (e, he) ← reflectRequest (Lean.mkConst ``endRequest)
  return Lean.mkApp7 (Lean.mkConst ``compiled) f b t e hb ht he

end Engine.Access.Offline
