import Engine.AccessMap

namespace Applications.Relocate

open Engine.Access

def impl : View.Request := fun n i x => do
  let j ← View.read n i
  let old ← View.read n j
  if j < n then
    View.write n j x
    View.write n i old
    View.read n j
  else
    pure 0

derive_machine fast for View.spec impl

example : outputs (fun n i x => (impl n i x).run) 3 (fun k => if k < 2 then 1 else 0)
    [(1, 8), (0, 2), (2, 7), (0, 9)] = [1, 2, 7, 0] := by decide

example : outputs (fun n i x => (impl n i x).run) 3 (fun _ => 0)
    [(0, 1), (0, 2), (1, 7)] = [0, 0, 7] := by decide

end Applications.Relocate
