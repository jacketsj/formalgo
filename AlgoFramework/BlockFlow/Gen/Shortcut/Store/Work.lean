import BlockFlow.Gen.Shortcut.Store.Peek

/-!
# Amortized accounting for incidence stack entries

Each arc insertion contributes one incoming and one outgoing stack
entry, and an erasure leaves stale entries in place. Cleanup removes
exactly its skipped-handle count. The total length of all adjacency
stacks is therefore a nonnegative potential paying for all stale
lookups across an elimination, including records touched after they
are dead. This counts stack operations, not the cost of accessing
underlying indexed storage.
-/

namespace BlockFlow.Gen.Shortcut.ArcStore

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Ghost potential: total number of allocated adjacency-stack entries still present. -/
def adjSize (s : ArcStore V) : ℕ := ∑ dir : Bool, ∑ v, (s.adj dir v).length

-- Sketch: Replacing a single coordinate changes its list length while retaining
-- every other coordinate. Compare the two sums by removing that coordinate.
private theorem lengths_update (f : V → List ℕ) (v : V) (xs : List ℕ) :
    (∑ w, (Function.update f v xs w).length) + (f v).length = (∑ w, (f w).length) + xs.length := by
  have hfun : (fun w => (Function.update f v xs w).length) =
      Function.update (fun w => (f w).length) v xs.length := by
    funext w
    by_cases hv : w = v
    · subst w; simp
    · simp [Function.update_of_ne hv]
  rw [hfun, sum_update_of_mem (mem_univ v)]
  have h := sum_erase_add univ (fun w => (f w).length) (mem_univ v)
  simp only [erase_eq] at h
  omega

-- Sketch: The empty initial stacks contain no entries.
omit [DecidableEq V] in
theorem adjSize_empty : (empty (V := V)).adjSize = 0 := by simp [adjSize, empty]

-- Sketch: Insertion prepends exactly one entry in each of the two directions.
theorem adjSize_insert (s : ArcStore V) (a : Arc V) : (s.insert a).adjSize = s.adjSize + 2 := by
  have he (dir : Bool) : ∑ w, ((s.insert a).adj dir w).length = ∑ w, (s.adj dir w).length + 1 := by
    change ∑ w, (Function.update (s.adj dir) (a.endpoint dir)
      (s.slots.next :: s.adj dir (a.endpoint dir)) w).length = _
    have h := lengths_update (s.adj dir) (a.endpoint dir) (s.slots.next :: s.adj dir (a.endpoint dir))
    simp only [List.length_cons] at h
    omega
  unfold adjSize
  rw [Fintype.sum_bool, Fintype.sum_bool, he, he]
  omega

-- Sketch: Erasing only marks a record dead and changes live degrees, leaving
-- all stack entries unmodified.
theorem adjSize_erase (s : ArcStore V) (i : ℕ) (a : Arc V) : (s.erase i a).adjSize = s.adjSize := rfl

-- Sketch: Each inserted record contributes two stack entries.
theorem adjSize_insertAll (es : List (Arc V)) (s : ArcStore V) :
    (insertAll es s).adjSize = s.adjSize + 2 * es.length := by
  induction es with
  | nil => simp [insertAll]
  | cons a es ih =>
    change ((insertAll es s).insert a).adjSize = _
    rw [adjSize_insert, ih]
    simp only [List.length_cons]
    omega

-- Sketch: Only the requested direction/vertex stack is replaced. The old
-- total plus the new stack length equals the new total plus the old length.
theorem adjSize_replaceAdj (s : ArcStore V) (dir : Bool) (v : V) (xs : List ℕ) :
    (s.replaceAdj dir v xs).adjSize + (s.adj dir v).length = s.adjSize + xs.length := by
  have he := lengths_update (s.adj dir) v xs
  unfold adjSize
  rw [Fintype.sum_bool, Fintype.sum_bool]
  cases dir <;> simp [replaceAdj, Function.update_apply] at he ⊢ <;> omega

-- Sketch: The stack replacement decreases its length by the exact number
-- of skipped dead handles. Consequently the same amount is subtracted from
-- the global stack-entry potential.
theorem adjSize_trim (s : ArcStore V) (dir : Bool) (v : V) :
    (s.trimAdj dir v).adjSize + s.skipped dir v = s.adjSize := by
  have h := adjSize_replaceAdj s dir v (trimDead s.slots (s.adj dir v)).1
  have hk := (trimDead_spec s.slots (s.adj dir v)).length_eq
  unfold trimAdj skipped
  omega

end BlockFlow.Gen.Shortcut.ArcStore
