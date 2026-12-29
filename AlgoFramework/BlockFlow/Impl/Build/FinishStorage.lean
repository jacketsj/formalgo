import BlockFlow.Impl.Build.Size
import Engine.Library.SparseScatterPlan
import Engine.Library.RowArrayPlan

/-!
# Charged storage preparation for the sparse saddle builder

Close both bucket tables, stably sort the column records by their
block indices, and freeze the actual row and column arrays. Keep
the sorted lists for the subsequent numerical prefix sums. Every
traversal is sparse, including on arbitrary arithmetic replies.
-/

namespace BlockFlow.Impl.Build

open Engine Engine.Library BlockFlow.Spec

variable {V : Type} {m J L K : ℕ}

/-- Frozen row/column data and the sorted lists for prefix computation. -/
structure FinishStorage (V : Type) (m J L K : ℕ) where
  rows : IndexRows.Table (Fin (L + J) × V × V) (m + (m + J))
  sorted : Vector (List (Fin (m + (m + K)) × V)) (L + J)
  cols : IndexRows.Table (Fin (m + (m + K)) × V) (L + J)

/-- Execute all pure sparse storage preparation with its actual
row-wise and indexed charges. -/
def finishStoragePlan (s : State V m J L K) : Charged (FinishStorage V m J L K) :=
  let rows := Buckets.closePlan s.1.rows
  let cols := Buckets.closePlan s.1.cols
  let sorted := Buckets.sortRowsPlan Prod.fst (Method.readVector cols.value)
  let rowArray := IndexRows.packPlan (Method.readVector rows.value)
  let colArray := IndexRows.packPlan (Buckets.row sorted.value)
  ⟨⟨rowArray.value, sorted.value, colArray.value⟩,
    rows.cost + cols.cost + sorted.cost + rowArray.cost + colArray.cost + 1⟩

/-- The charged preparation produces exactly the original physical
rows, sorted column lists and indexed arrays. -/
-- Sketch: Substitute the checked close, sparse sort, and row packing values.
theorem finishStoragePlan_value (s : State V m J L K) :
    (finishStoragePlan s).value =
      ⟨IndexRows.pack (Method.readVector (Buckets.close s.1.rows)),
        Buckets.sortRows Prod.fst (Method.readVector (Buckets.close s.1.cols)),
        IndexRows.pack (Buckets.row (Buckets.sortRows Prod.fst
          (Method.readVector (Buckets.close s.1.cols))))⟩ := by
  simp only [finishStoragePlan, Buckets.closePlan_value, Buckets.sortRowsPlan_value,
    IndexRows.packPlan_value]

/-- The charged sorting and packing preparation is linear in the
sparse payload and the three stored solver dimensions. -/
-- Sketch: Closing and sorting preserve total column volume.
-- The two array-freezing passes charge exactly the actual row
-- and sorted column lengths, rather than a matrix product.
theorem finishStoragePlan_cost (s : State V m J L K) :
    (finishStoragePlan s).cost ≤
      10 * (m + (m + J)) + 14 * (L + J) + 4 * (m + (m + K)) +
        19 * payload s + 9 := by
  let N := m + (m + J)
  let p := L + J
  let q := m + (m + K)
  let rows := Buckets.closePlan s.1.rows
  let cols := Buckets.closePlan s.1.cols
  let sorted := Buckets.sortRowsPlan Prod.fst (Method.readVector cols.value)
  let R := Buckets.size s.1.rows
  let C := Buckets.size s.1.cols
  have hR : rows.cost = 4 * N + 2 + 2 * R := Buckets.closePlan_cost s.1.rows
  have hC : cols.cost = 4 * p + 2 + 2 * C := Buckets.closePlan_cost s.1.cols
  have hSort : sorted.cost ≤ 4 * (p + q) + 12 * C := by
    have h := Buckets.sortRowsPlan_cost Prod.fst (Method.readVector cols.value)
    change sorted.cost ≤ 4 * (p + q) + 12 * Buckets.size cols.value at h
    rwa [show cols.value = Buckets.close s.1.cols from Buckets.closePlan_value _,
      Buckets.size_close] at h
  have hRow : (IndexRows.packPlan (Method.readVector rows.value)).cost = 6 * N + 2 + 5 * R := by
    have h := IndexRows.packPlan_cost (Method.readVector rows.value)
    change _ = 6 * N + 2 + 5 * Buckets.size rows.value at h
    rw [show rows.value = Buckets.close s.1.rows from Buckets.closePlan_value _,
      Buckets.size_close] at h
    rw [show rows.value = Buckets.close s.1.rows from Buckets.closePlan_value _]
    exact h
  have hSorted : Buckets.size sorted.value = C := by
    have h := (sort_sizes s).2
    unfold sorted cols
    rw [Buckets.sortRowsPlan_value, Buckets.closePlan_value]
    exact h
  have hCol : (IndexRows.packPlan (Buckets.row sorted.value)).cost = 6 * p + 2 + 5 * C := by
    have h := IndexRows.packPlan_cost (Buckets.row sorted.value)
    change _ = 6 * p + 2 + 5 * Buckets.size sorted.value at h
    rwa [hSorted] at h
  change rows.cost + cols.cost + sorted.cost +
    (IndexRows.packPlan (Method.readVector rows.value)).cost +
    (IndexRows.packPlan (Buckets.row sorted.value)).cost + 1 ≤
      10 * N + 14 * p + 4 * q + 19 * (R+C) + 9
  omega

/-- The actual prepared sorted lists contain exactly the original
column records. This controls every subsequent prefix traversal. -/
-- Sketch: The exact preparation value uses size-preserving stable sort.
theorem finishStoragePlan_sorted_size (s : State V m J L K) :
    Buckets.size (finishStoragePlan s).value.sorted = Buckets.size s.1.cols := by
  rw [finishStoragePlan_value]
  exact (sort_sizes s).2

end BlockFlow.Impl.Build
