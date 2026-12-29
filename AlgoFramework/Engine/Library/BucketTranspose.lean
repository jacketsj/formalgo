import Engine.Library.Buckets

/-!
# Ordered sparse transpose

Reverse visiting rows makes all insertions of a given source key
consecutive at each destination. Testing only the head suppresses
repetitions. Transposing twice gives an increasing list of the
distinct keys in each row, even for arbitrary input lists.
-/

namespace Engine.Buckets

variable {n m : ℕ}

/-- Keep only the first occurrence of each contiguous label. -/
def fresh (p : Fin m × Fin n) (a : Vector (List (Fin n)) m) :
    Vector (List (Fin n)) m :=
  if (row a p.1).head? = some p.2 then a else put p a

/-- Group records by key while coalescing adjacent equal labels. -/
def collect (xs : List (Fin m × Fin n)) : Vector (List (Fin n)) m :=
  xs.foldr fresh (Vector.replicate m [])

/-- Transpose rows in order with duplicate suppression. -/
def transpose (r : Fin n → List (Fin m)) : Vector (List (Fin n)) m :=
  collect (entries r)

-- Sketch: Check the bucket key first, then the head of that single list.
theorem row_fresh (p : Fin m × Fin n) (a : Vector (List (Fin n)) m) (i : Fin m) :
    row (fresh p a) i =
      if p.1 = i ∧ (row a i).head? ≠ some p.2 then p.2 :: row a i else row a i := by
  by_cases hi : p.1 = i
  · subst i
    by_cases h : (row a p.1).head? = some p.2 <;> simp [fresh, h, row_put]
  · simp only [fresh, hi, false_and, ↓reduceIte]
    split <;> simp [row_put, hi]

-- Sketch: A full row has just one label. Once inserted, all further
-- occurrences at that key leave the new head in place.
private theorem row_chunk (l : List (Fin m)) (k : Fin n)
    (a : Vector (List (Fin n)) m) (i : Fin m) :
    row ((l.map fun j => (j, k)).foldr fresh a) i =
      if i ∈ l ∧ (row a i).head? ≠ some k then k :: row a i else row a i := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.foldr_cons, row_fresh, ih]
    by_cases he : j = i
    · subst j
      by_cases h : (row a i).head? = some k <;> by_cases h' : i ∈ l <;> simp [h, h']
    · simp [he, Ne.symm he]

-- Sketch: Distinct row indices mean that the untouched suffix cannot
-- already start with the new source label.
private theorem row_transpose_aux (r : Fin n → List (Fin m)) (l : List (Fin n))
    (hl : l.Nodup) (i : Fin m) :
    row (collect (l.flatMap fun k => (r k).map fun j => (j, k))) i =
      l.filter (fun k => decide (i ∈ r k)) := by
  induction l with
  | nil => simp [collect, row]
  | cons k l ih =>
    obtain ⟨hk, hl⟩ := List.nodup_cons.mp hl
    specialize ih hl
    unfold collect at ih
    simp only [List.flatMap_cons, collect, List.foldr_append, row_chunk,
      ih]
    have hn : (l.filter fun j => decide (i ∈ r j)).head? ≠ some k := by
      intro h
      exact hk (List.mem_filter.mp (List.mem_of_mem_head? h)).1
    simp only [List.filter_cons, decide_eq_true_eq]
    simp only [and_iff_left hn]

-- Sketch: Apply the row invariant to the enumeration of all labels.
theorem row_transpose (r : Fin n → List (Fin m)) (i : Fin m) :
    row (transpose r) i = (List.finRange n).filter (fun k => decide (i ∈ r k)) :=
  row_transpose_aux r _ (List.nodup_finRange n) i

-- Sketch: At most one insertion occurs per record.
theorem size_collect_le (xs : List (Fin m × Fin n)) : size (collect xs) ≤ xs.length := by
  induction xs with
  | nil => simp [collect, size, row]
  | cons p xs ih =>
    change size (fresh p (collect xs)) ≤ _
    rw [List.length_cons, fresh]
    split
    · exact Nat.le_succ_of_le ih
    · rw [size_put]; exact Nat.succ_le_succ ih

-- Sketch: Bound the emitted length by the input volume.
theorem size_transpose_le (r : Fin n → List (Fin m)) :
    size (transpose r) ≤ ∑ i, (r i).length :=
  (size_collect_le (entries r)).trans_eq (length_entries r)

/-- Two sparse transposes sort each row while removing duplicates. -/
def ordered (r : Fin n → List (Fin m)) : Vector (List (Fin m)) n :=
  let a := transpose r
  transpose (row a)

-- Sketch: The intermediate row contains k exactly when the original
-- row at k contains the destination. The second scan restores row keys.
theorem row_ordered (r : Fin n → List (Fin m)) (k : Fin n) :
    row (ordered r) k = (List.finRange m).filter (fun j => decide (j ∈ r k)) := by
  simp [ordered, row_transpose, List.mem_finRange]

-- Sketch: Both passes weakly decrease the total number of entries.
theorem size_ordered_le (r : Fin n → List (Fin m)) :
    size (ordered r) ≤ ∑ i, (r i).length :=
  (size_transpose_le (row (transpose r))).trans (size_transpose_le r)

end Engine.Buckets
