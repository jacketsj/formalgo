import Engine.Iterate

/-!
# Retaining a read-only environment across an indexed fold

A later traversal can reuse the same input arrays alongside the
completed accumulator. The fold carries a single copy of each array.
-/

namespace Engine.Algorithm

/-- Traverse a runtime range and return the original environment as well. -/
def rangeFoldKeeping {P S : Type} (step : P → S → Nat → S) :
    Algorithm (fun x : Nat × P × S => (x.2.1, (List.range x.1).foldl (step x.2.1) x.2.2)) :=
  (rangeFold (fun z : P × S => fun i => (z.1, step z.1 z.2 i))).congr
    (fun x => Kernel.foldl_captured step (List.range x.1) x.2.1 x.2.2)

end Engine.Algorithm
