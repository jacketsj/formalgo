import BlockFlow.Approx.PackedCuts.Correct
import BlockFlow.Impl.Layout.Frame
import Engine.Library.BucketTranspose

/-!
# Represented input and output for local cut families

Preprocess a represented family once by sparse transpose, before
iterating over its parents. Each parent can then run the restriction
using only its active list and packed numbering. The result is ready
for indexed access by the sparse solver.
-/

namespace BlockFlow.Impl.PackedFamily

open BlockFlow.Approx.PackedCuts Engine

variable {n k u L : ℕ}

def index (rs : Vector (List (Fin n)) u) := Buckets.transpose (Buckets.row rs)

-- Sketch: Each transpose row filters unique cut positions. Lookup
-- through the represented original rows is exactly cut membership.
theorem indexed {cs : List (Finset (Fin n))} {rs : Vector (List (Fin n)) cs.length}
    (hr : Layout.Rows cs rs) : Indexed cs (Buckets.row (index rs)) := by
  constructor
  · intro v
    rw [index, Buckets.row_transpose]
    exact (List.nodup_finRange _).sublist List.filter_sublist
  · intro v i
    rw [index, Buckets.row_transpose, ← (hr i).1]
    simp

-- Sketch: The preprocessing table stores at most one cell for
-- each input incidence.
theorem index_size (rs : Vector (List (Fin n)) u) :
    Buckets.size (index rs) ≤ Buckets.size rs :=
  Buckets.size_transpose_le _

/-- Package rows into a vector without sorting or reconstructing any finset. -/
def table (x : Input n k u) : Vector (List (Fin (k + 3))) x.out.length :=
  ⟨x.rows.toArray, by simp [Input.out]⟩

-- Sketch: The same index selects a row and its semantic finset.
theorem represented {cs : List (Finset (Fin n))} {A : Finset (Fin n)}
    {localA : Finset (Fin k)} {x : Input n k cs.length} (h : Ready cs A localA L x) :
    Layout.Rows x.out (table x) := by
  intro i
  have hi : i.val < x.rows.length := by simpa [Input.out] using i.isLt
  have he : Buckets.row (table x) i = x.rows[i.val] := by
    simp [Buckets.row, table]
  rw [he]
  refine ⟨?_, h.rows_nodup _ (List.getElem_mem hi)⟩
  simp [Input.out]

end BlockFlow.Impl.PackedFamily
