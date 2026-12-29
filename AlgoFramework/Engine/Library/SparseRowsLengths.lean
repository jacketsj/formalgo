import Engine.Library.SparseRows
import Engine.SegmentPackingBounds

/-! The occupied-row table and its payload both have at
most the number of original cells, independently of key
validity. These size bounds price a downstream local pass. -/

namespace Engine.Library.SparseRows

open Engine Engine.Library

-- Sketch: The full-key dictionary coalesces duplicates. Its
-- size cannot exceed the number of original occurrences.
theorem sorted_size (x : Input) : cellCount (sorted x) ≤ cellCount x := by
  simpa [cellCount,sorted,cells,sortInput] using FlatRuns.output_length_le (sortInput x)

-- Sketch: The compressed rank count is bounded by the
-- enumerated cell count, and the offset/payload encoding
-- preserves that histogram's length and the payload length.
theorem ranked_size (x : Input) : (Segments.pack (counted (ranked x))).1.length ≤ cellCount x ∧
    (Segments.pack (counted (ranked x))).2.length ≤ cellCount x := by
  have hr := (Compression.compress_size cellCount bound label x).1
  constructor
  · simp only [Segments.pack,Segments.prefixEnds_length,counted,FlatRuns.counts_length,ranked]
    exact hr
  · simp only [Segments.pack,counted,ranked,List.length_map,cellCount,Nat.le_refl]

-- Sketch: Compose coalescing and dense-rank allocation bounds.
theorem output_size (x : Input) : (output x).1.length ≤ cellCount x ∧ (output x).2.length ≤ cellCount x := by
  have h := ranked_size (sorted x)
  exact ⟨h.1.trans (sorted_size x),h.2.trans (sorted_size x)⟩

end Engine.Library.SparseRows
