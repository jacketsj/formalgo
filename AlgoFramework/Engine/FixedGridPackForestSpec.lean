import Engine.FixedGridPackForest

/-!
# Segment laws for loaded sampler columns

The two length scans yield the original key rows and the original
heap slices, including empty support lists. Pointwise reads use the
same base offsets as the compiled descent.
-/

namespace Engine.FixedGrid.Storage.PackForest

variable (keys heaps : List (List Nat)) (dims : List (Nat × Nat))

def raw : Raw := (Segments.countEncode keys, Segments.countEncode heaps, dims)

/-- Logical frame read by the descriptor fill after the prefix passes. -/
def view : Frame := ((Segments.encode keys).1, (Segments.encode heaps).1, dims)

-- Sketch: A scan of the lengths yields the canonical segment ends.
theorem build_raw :
    build (raw keys heaps dims) =
      (Coordinates.tabulate keys.length (span (view keys heaps dims)),
        (Segments.encode keys).2, (Segments.encode heaps).2) := by
  simp only [raw, build, pack, Segments.pack_countEncode, separate, view, Segments.encode_count]

-- Sketch: Successive key offsets recover the original row count.
theorem span_raw {i : ℕ} (hi : i < keys.length) :
    columnSpan (build (raw keys heaps dims)) i =
      (Segments.start (Segments.encode keys) i, keys[i].length,
       Segments.start (Segments.encode heaps) i, read dims i) := by
  rw [build_raw, columnSpan, List.getD_eq_getElem?_getD]
  change Coordinates.read (Coordinates.tabulate keys.length _) i = _
  rw [Coordinates.read_tabulate _ hi, ← Segments.size_encode hi]
  rfl

-- Sketch: Each stored key is a cell of its original segmented row.
theorem key_raw {i k : ℕ} (hi : i < keys.length) (hk : k < keys[i].length) :
    read (build (raw keys heaps dims)).2.1
      ((columnSpan (build (raw keys heaps dims)) i).1 + k) = keys[i][k] := by
  rw [span_raw keys heaps dims hi, build_raw]
  have h := Segments.get_encode hi hk
  rw [Segments.get, Segments.size_encode hi, if_pos hk] at h
  exact h

-- Sketch: The logical view of a packed heap reads the original
-- cells in order. The actual query never needs to materialize it.
theorem heap_slice {i : ℕ} (hi : i < heaps.length) :
    NaturalMassTree.Forest.slice ((Segments.encode heaps).2,
      Segments.start (Segments.encode heaps) i, heaps[i].length) = heaps[i] := by
  apply List.ext_getElem
  · exact NaturalMassTree.Forest.slice_length _
  intro j hj hk
  have h := Segments.get_encode hi hk
  rw [Segments.get, Segments.size_encode hi, if_pos hk] at h
  simp only [NaturalMassTree.Forest.slice, List.getElem_map, List.getElem_range,
    NaturalMassTree.read, List.getD_eq_getElem?_getD]
  exact h

end Engine.FixedGrid.Storage.PackForest
