import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange

/-!
# Stable indexed scatter

One vector of bucket heads, one record per occurrence. A right fold
inserts at the front, so repeated keys preserve input order. The
filter in the specification does not occur in the traversal.
-/

namespace Engine.Buckets

variable {n m : ℕ} {α β : Type}

/-- A single indexed read and replacement, with constant-size list insertion. -/
def put (p : Fin n × α) (a : Vector (List α) n) : Vector (List α) n :=
  a.set p.1.val (p.2 :: a[p.1.val])

/-- Group the records by key, keeping repetitions and order. -/
def build (xs : List (Fin n × α)) : Vector (List α) n :=
  xs.foldr put (Vector.replicate n [])

/-- Read an indexed row using the bound carried by its key. -/
def row (a : Vector (List α) n) (i : Fin n) : List α := a[i.val]

-- Sketch: Only the bucket selected by the key changes.
theorem row_put (p : Fin n × α) (a : Vector (List α) n) (i : Fin n) :
    row (put p a) i = if p.1 = i then p.2 :: row a i else row a i := by
  simp only [put, row, Vector.getElem_set, Fin.val_inj]
  split
  · next h => subst i; rfl
  · rfl

-- Sketch: The fold exposes the first record last. Its key controls
-- precisely the same branch as filterMap.
theorem row_build_map (xs : List (Fin n × α)) (f : α → β) (i : Fin n) :
    (row (build xs) i).map f =
      xs.filterMap (fun p => if p.1 = i then some (f p.2) else none) := by
  induction xs with
  | nil => simp [build, row]
  | cons p xs ih =>
    change (row (put p (build xs)) i).map f = _
    rw [row_put, List.filterMap_cons]
    split <;> simp [ih]

/-- Total number of list cells in an indexed table. -/
def size (a : Vector (List α) n) : ℕ := ∑ i : Fin n, (row a i).length

-- Sketch: Split the summand into the old length and a singleton indicator.
theorem size_put (p : Fin n × α) (a : Vector (List α) n) :
    size (put p a) = size a + 1 := by
  calc
    _ = ∑ i : Fin n, ((row a i).length + if p.1 = i then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [row_put]
      split <;> simp
    _ = _ := by simp [Finset.sum_add_distrib, size]

-- Sketch: One insertion per input record.
theorem size_build (xs : List (Fin n × α)) : size (build xs) = xs.length := by
  induction xs with
  | nil => simp [build, size, row]
  | cons p xs ih =>
    change size (put p (build xs)) = _
    rw [size_put, ih, List.length_cons]

/-- Enumerate rows once in index order, keeping the source row as payload. -/
def entries (r : Fin n → List (Fin m)) : List (Fin m × Fin n) :=
  (List.finRange n).flatMap fun i => (r i).map fun j => (j, i)

-- Sketch: Summing the per-row lengths counts exactly the emitted entries.
theorem sum_finRange (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  simp

-- Sketch: Mapping the keys to tagged keys preserves each row length.
theorem length_entries (r : Fin n → List (Fin m)) :
    (entries r).length = ∑ i : Fin n, (r i).length := by
  rw [entries, List.length_flatMap, sum_finRange]
  simp

end Engine.Buckets
