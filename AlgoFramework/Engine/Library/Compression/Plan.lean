import Engine.Library.Radix.Plan

/-!
# Sparse coordinate compression

After the radix passes, scan the sorted indices once. At a new key
store its inverse label and advance the count. Record the resulting
rank at the original index, even when the current key is repeated.
-/

namespace Engine.Library.Compression

open Radix

/-- Number of distinct keys and their padded table, followed by one
rank for each occurrence in the original index order. -/
abbrev Table := Cursor × List Nat

def empty (n : Nat) : Table :=
  ((0, List.replicate n 0), List.replicate n 0)

def add (k : Nat) (c : Cursor) : Cursor :=
  if c.1 = 0 ∨ c.2.getD (c.1 - 1) 0 ≠ k then (c.1 + 1, c.2.set c.1 k) else c

def record (f : Nat → Nat) (t : Table) (i : Nat) : Table :=
  let c := add (f i) t.1
  (c, t.2.set i (c.1 - 1))

variable {X : Type} (len bound : X → Nat) (key : X → Nat → Nat)

def step (z : X × List Nat) (t : Table) (i : Nat) : Table :=
  record (key z.1) t (z.2.getD i 0)

def compress (x : X) : Table :=
  (List.range (len x)).foldl (step key (x, order len bound key x)) (empty (len x))

/-- Two allocations and one pass. Preserve the caller's original data. -/
def renumber : Algorithm (fun z : X × List Nat =>
    (z.1, (List.range (len z.1)).foldl (step key z) (empty (len z.1)))) :=
  let alloc := (Algorithm.appendRowsNat (fun z : X × List Nat => len z.1)
    (fun _ => 0)).thenDo (Algorithm.appendRowsNat
      (fun z : (X × List Nat) × List Nat => len z.1.1) (fun _ => 0))
  let loop := (Algorithm.rangeFoldKeeping (step key)).prepare
    (fun z : ((X × List Nat) × List Nat) × List Nat =>
      (len z.1.1.1, z.1.1, (0, z.1.2), z.2))
  (alloc.thenDo loop).map fun z => (z.1.1, z.2)

/-- Compression retains the input so a caller can repack other fields. -/
def plan : Algorithm (fun x => (x, compress len bound key x)) :=
  (Radix.plan len bound key).thenDo (renumber len key)

def work (x : X) := Radix.work len bound x + (4 * len x + 8)

-- Sketch: Add the two initialized tables, one range scan and projections.
theorem plan_cost (x : X) : (plan len bound key).cost x = work len bound x := by
  change (Radix.plan len bound key).cost x + (len x + 1 + (len x + 1) +
    (1 + (2 * len x + 3 + 1)) + 1) = _
  rw [Radix.plan_cost, work]
  omega

end Engine.Library.Compression
