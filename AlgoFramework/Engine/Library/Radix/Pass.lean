import Engine.PlanAllocation
import Engine.RetainedFold

/-!
# One stable binary partition of an index table

Keep keys in their original storage. Scan the order array twice,
first copying indices with a zero digit, then those with a one.
The destination cursor continues across scans, so neither a count
table nor storage proportional to the key universe is needed.
-/

namespace Engine.Library.Radix

/-- Digit place and index permutation. -/
abbrev State := Nat × List Nat

/-- Next output position and destination array. -/
abbrev Cursor := Nat × List Nat

variable {X : Type} (len bound : X → Nat) (key : X → Nat → Nat)

/-- A single conditional write for the requested digit. -/
def emit (d : Nat) (z : X × State) (t : Cursor) (i : Nat) : Cursor :=
  let j := z.2.2.getD i 0
  if key z.1 j / z.2.1 % 2 = d then (t.1 + 1, t.2.set t.1 j) else t

/-- Charge scans by the public row count regardless of contents.
The place is capped for bounded arithmetic even on arbitrary states. -/
def pass (x : X) (s : State) : State :=
  let is := List.range (len x)
  let a := is.foldl (emit key 0 (x,s)) (0, List.replicate (len x) 0)
  let b := is.foldl (emit key 1 (x,s)) a
  (min (bound x + 1) (2 * s.1), b.2)

/-- Allocate one destination, then retain the old source for both scans. -/
def passPlan : Algorithm (fun z : X × State => pass len bound key z.1 z.2) :=
  let alloc := Algorithm.appendRowsNat (fun z : X × State => len z.1) (fun _ => 0)
  let first := (Algorithm.rangeFoldKeeping (emit key 0)).prepare
    (fun z : (X × State) × List Nat => (len z.1.1, z.1, 0, z.2))
  let second := (Algorithm.rangeFoldKeeping (emit key 1)).prepare
    (fun z : (X × State) × Cursor => (len z.1.1, z.1, z.2))
  ((alloc.thenDo first).thenDo second).map fun z =>
    (min (bound z.1.1 + 1) (2 * z.1.2.1), z.2.2)

-- Sketch: Add the allocation, two complete range scans and projection.
theorem passPlan_cost (z : X × State) :
    (passPlan len bound key).cost z = 5 * len z.1 + 12 := by
  change len z.1 + 1 + (1 + (2 * len z.1 + 3 + 1)) +
    (1 + (2 * len z.1 + 3 + 1)) + 1 = _
  omega

end Engine.Library.Radix
