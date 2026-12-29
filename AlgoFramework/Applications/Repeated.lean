import Engine.Operation
import Mathlib.Algebra.Group.Nat.Defs

namespace Applications.Repeated
open Engine

def update (x : Nat × Nat) := (x.1 + x.2, x.1 + x.2)

theorem totals : (Protocol.action 0 update).Refines
    (Protocol.history (fun xs y => y = xs.sum)) :=
  Protocol.summarizes List.sum rfl (by intros; simp [update, Nat.add_comm])

end Applications.Repeated
