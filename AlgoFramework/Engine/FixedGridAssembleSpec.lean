import Engine.FixedGridAssemble

/-!
# Recovering rows from assembled static tables

The caller supplies a shared flattened payload with a row-length
table. Each header's offset points into that payload. The next
results are independent of the mathematical origin of its values.
-/

namespace Engine.FixedGrid.Storage.Assemble

variable (rows : List (List Entry)) (infoTable : List Meta) (cols : List Column)

/-- Raw data with a length for each represented sparse row. -/
def raw : Raw := (Segments.countEncode rows, infoTable, cols)

-- Sketch: The scan produces the exact table of cumulative ends.
theorem build_raw :
    build (raw rows infoTable cols) =
      (Coordinates.tabulate rows.length (header ((Segments.encode rows).1, infoTable)),
        (Segments.encode rows).2, cols) := by
  simp only [raw, build, Segments.pack_countEncode, separate, Segments.encode_count]

-- Sketch: The fill uses the difference between successive ends
-- and an implicit initial zero. This handles empty rows as well.
theorem block_raw {i : ℕ} (hi : i < rows.length) :
    blockAt (build (raw rows infoTable cols)) i =
      ((read infoTable i).1, Segments.start (Segments.encode rows) i, rows[i].length,
        (read infoTable i).2) := by
  rw [build_raw, blockAt]
  change Coordinates.read (Coordinates.tabulate rows.length _) i = _
  rw [Coordinates.read_tabulate _ hi, ← Segments.size_encode hi]
  rfl

-- Sketch: The end of each row lies in the allocated payload.
theorem fits_raw {i : ℕ} (hi : i < rows.length) :
    (blockAt (build (raw rows infoTable cols)) i).2.1 + rows[i].length ≤
      (build (raw rows infoTable cols)).2.1.length := by
  rw [block_raw rows infoTable cols hi, build_raw]
  exact (Segments.stop_eq_start_add hi).symm.le.trans (Segments.stop_le_payload hi)

-- Sketch: Inside the interval a direct indexed read agrees with
-- the segmented read, which is the corresponding original cell.
theorem entry_raw {i j : ℕ} (hi : i < rows.length) (hj : j < rows[i].length) :
    read (build (raw rows infoTable cols)).2.1
        ((blockAt (build (raw rows infoTable cols)) i).2.1 + j) = rows[i][j] := by
  rw [block_raw rows infoTable cols hi, build_raw]
  have h := Segments.get_encode hi hj
  rw [Segments.get, Segments.size_encode hi, if_pos hj] at h
  exact h

end Engine.FixedGrid.Storage.Assemble
