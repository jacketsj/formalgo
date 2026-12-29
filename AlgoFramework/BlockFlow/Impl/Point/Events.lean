import BlockFlow.Impl.BuildData
import Engine.Library.BucketTranspose
import Engine.Library.RowMarks

/-!
# Sparse split-graph events for the price update

D20. Visit only the halves at vertices listed in the cut, test both
endpoints against one scratch table, and transpose twice to recover
the prescribed order. Preserve the behavior on malformed incidence
lists too, so the refinement needs no representation hypothesis.
-/

namespace BlockFlow.Impl.Point

open Engine

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

/-- Original endpoint of a split half-edge. -/
def original (e : Fin (m + m)) : Fin (n + m) :=
  if h : e.val < m then Fin.castAdd m (x.tail ⟨e.val, h⟩)
  else Fin.castAdd m (x.head ⟨e.val - m, by omega⟩)

/-- Shared endpoint of the two halves. -/
def midpoint (e : Fin (m + m)) : Fin (n + m) :=
  Fin.natAdd n (if h : e.val < m then ⟨e.val, h⟩ else ⟨e.val - m, by omega⟩ : Fin m)

/-- Split half-edges generated at one listed vertex. -/
def incident (u : Fin (n + m)) : List (Fin (m + m)) :=
  if h : u.val < n then
    let v : Fin n := ⟨u.val, h⟩
    (x.inc v).flatMap fun e =>
      (if x.tail e = v then [Fin.castAdd m e] else []) ++
      (if x.head e = v then [Fin.natAdd m e] else [])
  else
    let e : Fin m := ⟨u.val - n, by omega⟩
    [Fin.castAdd m e, Fin.natAdd m e]

/-- One indexed query for each endpoint. -/
def crosses (mark : Fin (n + m) → Bool) (e : Fin (m + m)) : Bool :=
  mark (original x e) != mark (midpoint e)

/-- Scan the lists supplied by the input. -/
def scan (k : Fin L) (mark : Fin (n + m) → Bool) : List (Fin (m + m)) :=
  ((x.cuts k).flatMap (incident x)).filter (crosses x mark)

/-- Share a scratch membership vector over cuts. -/
def raw : Vector (List (Fin (m + m))) L := RowMarks.tabulate x.cuts (scan x) []

/-- Sorted distinct events for every cut. -/
def events : Vector (List (Fin (m + m))) L := Buckets.ordered (Buckets.row (raw x))

/-- The specification used by the original price computation. -/
def reference (k : Fin L) : List (Fin (m + m)) :=
  (List.finRange (m + m)).filter fun e =>
    crosses x (fun u => decide (u ∈ x.cuts k)) e &&
      decide (e ∈ (x.cuts k).flatMap (incident x))

-- Sketch: The transpose removes exactly the repetitions. A retained
-- occurrence witnesses membership in the candidate list and a crossing.
theorem row_events (k : Fin L) :
    Buckets.row (events x) k = reference x k := by
  rw [events, Buckets.row_ordered]
  have hr : Buckets.row (raw x) k = scan x k (fun u => decide (u ∈ x.cuts k)) :=
    RowMarks.get_tabulate _ _ _ _
  rw [hr, reference]
  congr 1
  funext e
  simp [scan, Bool.and_comm]

/-- Aggregate input volume, including the work at isolated vertices. -/
def volume : ℕ :=
  ∑ k, ((x.cuts k).map fun u => (vinc x u).length + 2).sum

-- Sketch: Each listed original edge can emit two halves in the loop case.
-- Midpoints emit two entries regardless of the endpoints.
theorem length_incident_le (u : Fin (n + m)) :
    (incident x u).length ≤ 2 * ((vinc x u).length + 2) := by
  refine Fin.addCases ?_ ?_ u
  · intro v
    simp only [incident, Fin.val_castAdd, dif_pos v.isLt, Fin.eta, vinc,
      Fin.addCases_left]
    induction x.inc v with
    | nil => simp
    | cons e l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_append, List.length_cons]
      split <;> split <;> simp only [List.length_cons, List.length_nil] <;> omega
  · intro e
    have h : ¬n + e.val < n := by omega
    simp [incident, h, vinc]

-- Sketch: Sum the local bound over the supplied cut list.
theorem length_candidates_le (l : List (Fin (n + m))) :
    (l.flatMap (incident x)).length ≤
      2 * (l.map fun u => (vinc x u).length + 2).sum := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (length_incident_le x u) ih

-- Sketch: Filtering never increases the input volume.
theorem size_raw_le : Buckets.size (raw x) ≤ 2 * volume x := by
  rw [Buckets.size, volume, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [Buckets.row, raw, RowMarks.get_tabulate, scan]
  exact (List.length_filter_le ..).trans (length_candidates_le x _)

-- Sketch: Both transposes can only reduce the number of occurrences.
theorem size_events_le : Buckets.size (events x) ≤ 2 * volume x :=
  (Buckets.size_ordered_le _).trans (size_raw_le x)

end BlockFlow.Impl.Point
