import Engine.AccessMap
import Applications.Indirect

namespace Applications.Functional
open Engine.Access

def update : View.Request := fun n i x => do
  let j ← View.read n i
  View.write n j x
  View.read n i

-- The same contract as the hand-written refinement.
theorem same : View.spec update = model Indirect.start Indirect.step := rfl

derive_machine fast for View.spec update

example : outputs (fun n i x => (update n i x).run) 3 (fun _ => 0)
    [(0,1),(0,2),(1,2),(5,2),(0,0)] = [1,1,2,0,2] := by decide

end Applications.Functional
