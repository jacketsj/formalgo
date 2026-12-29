import BlockFlow.Gen.CompactColumns
import Engine.NaturalMassBatchSpec
import Engine.FixedGridLoadColumns

/-!
# Building compact column tables from four primitive fields

The height bound is shared. A single length vector indexes both
payloads, and all intermediate tables are computed by the loader.
-/

namespace BlockFlow.Gen.NaturalSampler.Columns

open Engine Engine.NaturalMassTree Engine.FixedGrid.Storage

variable {p : ℕ} (c : Columns p)

def rows := List.ofFn fun j => List.ofFn (c.weight j)

def words (H : ℕ) : LoadColumns.Input :=
  (H, List.ofFn c.len, c.keys.flatten, c.rows.flatten)

theorem lengths : c.rows.map List.length = List.ofFn c.len := by
  simp [rows, List.map_ofFn, Function.comp_def]

theorem table_eq {H : ℕ} (hh : ∀ j, height (c.len j) ≤ H) :
    TreeShape.table (LoadColumns.args (c.words H)) = c.dims := by
  rw [TreeShape.table_eq]
  simp only [LoadColumns.args, words, List.map_ofFn, dims]
  congr 1
  funext j
  rw [Function.comp_apply, TreeShape.shape_eq,
    Nat.min_eq_right (show Nat.clog 2 (c.len j) ≤ H from hh j)]
  rfl

theorem sizes_eq : TreeShape.sizes c.dims = c.heaps.map List.length := by
  simp [TreeShape.sizes, dims, heaps, List.map_ofFn, Function.comp_def, load_length, treeInput]

-- Sketch: Each padded capacity fits twice its original length
-- plus one, and each heap stores twice its capacity.
theorem fit (H : ℕ) :
    (TreeShape.sizes c.dims).sum ≤ LoadColumns.bound (c.words H) := by
  have aux (xs : List ℕ) :
      (xs.map (fun n => 2 * paddedCount n)).sum ≤ 4 * xs.sum + 2 * xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have h := padded_le x
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  simp only [LoadColumns.bound, words, List.length_flatten, lengths]
  simpa [TreeShape.sizes, dims, List.map_ofFn, Function.comp_def] using aux (List.ofFn c.len)

theorem batch_eq {H : ℕ} (hh : ∀ j, height (c.len j) ≤ H) :
    LoadColumns.batch (c.words H) (TreeShape.layout (LoadColumns.args (c.words H))) =
      BatchLoad.batch (fun j => List.ofFn (c.weight j))
        (fun j => (height (c.len j), paddedCount (c.len j))) H := by
  simp only [TreeShape.layout, c.table_eq hh, LoadColumns.batch, Nat.min_eq_right (c.fit H)]
  change ((List.ofFn c.len, c.rows.flatten), c.dims, H, (TreeShape.sizes c.dims).sum) =
    (Segments.countEncode c.rows, c.dims, H, (TreeShape.sizes c.dims).sum)
  rw [← c.lengths]
  rfl

-- Sketch: The size cap never clips the heap buffer. Apply the
-- batch specification to each original row in support order.
theorem load_words {H : ℕ} (hh : ∀ j, height (c.len j) ≤ H) :
    LoadColumns.build (c.words H) = c.input := by
  unfold LoadColumns.build
  dsimp only
  rw [c.batch_eq hh, BatchLoad.build_batch _ _ _ hh (by
    intro j
    simpa using padded_le (c.len j))]
  simp only [TreeShape.layout, c.table_eq hh, c.sizes_eq]
  have hk : c.keys.map List.length = List.ofFn c.len := by
    simp [keys, List.map_ofFn, Function.comp_def]
  rw [input, PackForest.raw, Segments.countEncode, hk]
  rfl

end BlockFlow.Gen.NaturalSampler.Columns
