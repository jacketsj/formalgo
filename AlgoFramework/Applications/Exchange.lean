import Engine.AccessMap

namespace Applications.Exchange

open Engine.Access

def impl : View.Request := fun n i x => do
  let j ← View.read n i
  let v ← View.read n j
  if j < n then
    View.write n j x
    View.write n i v
    View.read n j
  else
    pure 37

derive_machine fast for View.spec impl

example : Engine.Access.outputs (fun n i x => (impl n i x).run)
    0 (fun _ => 0) [(0, 5)] = [37] := by decide

example : Engine.Access.outputs (fun n i x => (impl n i x).run)
    2 (fun _ => 0) [(0, 1), (1, 1), (3, 8), (0, 9)] = [0, 1, 8, 37] := by decide

end Applications.Exchange
