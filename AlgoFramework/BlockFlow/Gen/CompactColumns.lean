import BlockFlow.Gen.LoadedColumn
import Engine.FixedGridPackForestSpec

/-!
# Representing a family of compact weighted columns

The constructor uses the length-prefixed key and heap tables of
the word packer. Each column uses its own minimal-height loader.
Both layouts preserve the original order, even for zero weights.
-/

namespace BlockFlow.Gen.NaturalSampler

open Engine Engine.FixedGrid.Storage Engine.FixedGrid.Storage.PackForest
open Engine.NaturalMassTree

/-- Primitive column inputs in compact support order. -/
structure Columns (p : ℕ) where
  len : Fin p → ℕ
  key : ∀ j, Fin (len j) → ℕ
  weight : ∀ j, Fin (len j) → ℕ

namespace Columns

variable {p : ℕ} (c : Columns p)

def keys := List.ofFn fun j => List.ofFn (c.key j)

def heaps := List.ofFn fun j => load (treeInput (c.weight j))

def dims := List.ofFn fun j => (height (c.len j), paddedCount (c.len j))

def input := raw c.keys c.heaps c.dims

def tables := build c.input

def keyOffset (j : Fin p) := Segments.start (Segments.encode c.keys) j.val

def heapOffset (j : Fin p) := Segments.start (Segments.encode c.heaps) j.val

-- Sketch: The prefix scan emits one descriptor per column.
theorem length : c.tables.1.length = p := by
  rw [tables, input, build_raw]
  simp [keys]

-- Sketch: Both prefix ends are indexed by the same column.
theorem descriptor (j : Fin p) :
    columnSpan c.tables j.val =
      (c.keyOffset j, c.len j, c.heapOffset j, height (c.len j), paddedCount (c.len j)) := by
  rw [tables, input, span_raw _ _ _ (by simp [keys])]
  simp [keys, dims, Engine.FixedGrid.Storage.read, Coordinates.read, keyOffset, heapOffset]

-- Sketch: End offsets are bounded by the corresponding payload.
theorem keys_fit (j : Fin p) :
    c.keyOffset j + c.len j ≤ c.tables.2.1.length := by
  have hj : j.val < c.keys.length := by simp [keys]
  have h := Segments.stop_le_payload hj
  rw [Segments.stop_eq_start_add hj] at h
  rw [tables, input, build_raw]
  simpa only [keyOffset, keys, List.getElem_ofFn, List.length_ofFn] using h

-- Sketch: Every loaded heap has twice its padded leaf count in cells.
theorem heaps_fit (j : Fin p) :
    c.heapOffset j + 2 * paddedCount (c.len j) ≤ c.tables.2.2.length := by
  have hj : j.val < c.heaps.length := by simp [heaps]
  have h := Segments.stop_le_payload hj
  rw [Segments.stop_eq_start_add hj] at h
  rw [tables, input, build_raw]
  simpa only [heapOffset, heaps, List.getElem_ofFn, load_length, treeInput] using h

-- Sketch: Read the original key cell using its prefix offset.
theorem key_at (j : Fin p) (l : Fin (c.len j)) :
    FixedGrid.Storage.read c.tables.2.1 (c.keyOffset j + l.val) = c.key j l := by
  have hj : j.val < c.keys.length := by simp [keys]
  have hl : l.val < c.keys[j.val].length := by simp [keys]
  have h := key_raw c.keys c.heaps c.dims hj hl
  change FixedGrid.Storage.read c.tables.2.1 ((columnSpan c.tables j.val).1 + l.val) = _ at h
  rw [c.descriptor] at h
  simpa only [keys, List.getElem_ofFn] using h

/-- The slice is used only in specifications of offset reads. -/
def segment (j : Fin p) : Forest.Segment :=
  (c.tables.2.2, c.heapOffset j, 2 * paddedCount (c.len j))

-- Sketch: Lengths used to pack the heap segments are exactly the
-- lengths of the loaded integer trees, so no padding is lost.
theorem slice_eq (j : Fin p) :
    Forest.slice (c.segment j) = load (treeInput (c.weight j)) := by
  have hj : j.val < c.heaps.length := by simp [heaps]
  have h := heap_slice c.heaps hj
  rw [segment, tables, input, build_raw]
  simpa only [heapOffset, heaps, List.getElem_ofFn, load_length, treeInput] using h

-- Sketch: Root reads see the total mass through the logical slice.
theorem root (j : Fin p) :
    Forest.readAt (c.segment j) 1 = ∑ l, c.weight j l := by
  rw [← Forest.read_slice, c.slice_eq]
  exact loaded_root _

-- Sketch: The original load invariant applies to each segment.
theorem valid (j : Fin p) :
    Valid (Forest.slice (c.segment j)) (padded (c.weight j)) (height (c.len j)) 1 0 := by
  rw [c.slice_eq]
  exact loaded_valid _

end Columns

end BlockFlow.Gen.NaturalSampler
