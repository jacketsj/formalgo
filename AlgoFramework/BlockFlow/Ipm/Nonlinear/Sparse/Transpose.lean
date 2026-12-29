import BlockFlow.Ipm.Nonlinear.Sparse.Neighbors
import Engine.Library.SparseScatterPlan

/-! # Sparse stable transpose with payloads

A single counting scatter preserves increasing source order. Projecting
the payloads recovers the same keys as the unweighted transpose because
every input row is already duplicate-free.
-/
namespace BlockFlow.Ipm.Nonlinear.Sparse

open Engine Buckets Cache Rbcd

variable {p q : ℕ} {V : Type}

def columns (r : Fin q → Entries V (Fin p)) (j : Fin p) : Entries V (Fin q) :=
  (row (byKey Prod.fst r) j).map fun x => (x.1, x.2.2)

-- Sketch: A row contributes either a single index or none to a column.
private theorem select (i : Fin q) (j : Fin p) (xs : Entries V (Fin p))
    (h : (xs.map Prod.fst).Nodup) :
    ((xs.map fun a => (a.1, i, a)).filterMap fun x =>
      if x.1 = j then some x.2.1 else none) =
      if j ∈ xs.map Prod.fst then [i] else [] := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rw [List.map_cons, List.filterMap_cons, ih h.2]
    by_cases hx : x.1 = j
    · subst j
      simp [h.1]
    · simp only [hx, ↓reduceIte, List.map_cons, List.mem_cons, Ne.symm hx, false_or]

theorem column_keys (r : Fin q → Entries V (Fin p))
    (hn : ∀ i, ((r i).map Prod.fst).Nodup) (j : Fin p) :
    (columns r j).map Prod.fst =
      (List.finRange q).filter (fun i => decide (j ∈ (r i).map Prod.fst)) := by
  unfold columns byKey tagged
  rw [List.map_map, row_build_map, List.filterMap_flatMap]
  change (List.finRange q).flatMap (fun i =>
    ((r i).map fun a => (a.1, i, a)).filterMap fun x =>
      if x.1 = j then some x.2.1 else none) = _
  simp_rw [fun i => select i j (r i) (hn i)]
  induction List.finRange q with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : j ∈ (r a).map Prod.fst <;> simp [ha, ih]

theorem columns_sorted (r : Fin q → Entries V (Fin p))
    (hn : ∀ i, ((r i).map Prod.fst).Nodup) (j : Fin p) :
    StrictMono fun k : Fin (columns r j).length => ((columns r j).get k).1 := by
  have h : ((columns r j).map Prod.fst).Pairwise (· < ·) := by
    rw [column_keys r hn]
    exact (List.pairwise_lt_finRange _).filter _
  exact fun _ _ hi => List.pairwise_iff_get.mp (List.pairwise_map.mp h) _ _ hi

-- Sketch: Bucket membership records both the original row and
-- its payload. The sorted order gives uniqueness of the keys.
theorem columns_rep {S : SaddleSystem} (r : Fin S.q → Entries ℝ (Fin S.p))
    (hr : ∀ i, EntriesRep (r i) (S.mBlock i)) (j : Fin S.p) :
    EntriesRep (columns r j) (fun i => S.mBlock i j) := by
  have hn := fun i => (hr i).nodup
  constructor
  · rw [column_keys r hn]
    exact (List.nodup_finRange _).filter _
  · intro i
    rw [column_keys r hn]
    simp [(hr i).keys]
  · intro e he
    unfold columns byKey at he
    rw [row_build_map, List.mem_filterMap] at he
    obtain ⟨x,hx,he⟩ := he
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hi
    split at he
    next hk =>
      cases Option.some.inj he
      exact ((hr i).value y hy).trans (congrArg (S.mBlock i) hk)
    next => contradiction

end BlockFlow.Ipm.Nonlinear.Sparse
