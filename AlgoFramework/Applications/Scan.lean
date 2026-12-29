import Engine.Image

namespace Applications.Scan
open Engine.Access

/-! Vertex u has a list head at u, an answer at u−1 and a queue link at u−2.
Edge e stores its endpoint at e and its successor at e−1. Zero ends a list. -/

/-- Store the root as its own parent before starting. -/
def depth : Request := fun _ u _ => do
  let e ← read u
  if e = 0 then
    let parent ← read (u-1)
    return if parent = u then 0 else parent
  else
    let v ← read e
    let next ← read (e-1)
    write u next
    let parent ← read (v-1)
    if parent = 0 then
      write (v-1) u
      return v
    else return u

/-- Initially the root has distance label one and cell one holds the root.
The cursor is the queue head. Each label stores one plus the distance. -/
def breadth : Request := fun n u _ => do
  let e ← read u
  if e = 0 then read (u-1-1)
  else
    let v ← read e
    let next ← read (e-1)
    write u next
    let seen ← read (v-1)
    if seen = 0 then
      let d ← read (u-1)
      write (v-1) (advance n d)
      let tail ← read 1
      write (tail-1-1) v
      write 1 v
      return u
    else return u

end Applications.Scan
