import BlockFlow.Impl.Finite.Serialization.Prepared
import Engine.FixedGridAssembleSpec

/-! A raw sparse-support guard needs only the supplied row lengths.
Even if the metadata and payload are inconsistent, the assembled
intervals cannot exceed those lengths. Consequently the guard
runs before any numerical trial or sparse allocation. -/

namespace Engine.FixedGrid.Storage
open Engine

/-- Uniform bound on the actual lengths declared in the raw header. -/
def rowLengthsOK (h : Retry.Header) (s : ℕ) : Bool :=
  h.1.1.2.1.1.all (fun n => decide (n ≤ s))

-- Sketch: The bounded segment packing theorem gives the header's
-- declared row size, and rowCount further clamps to the payload.
theorem assemble_rowCount_le (x : Assemble.Raw) (s : ℕ)
    (hs : ∀ n ∈ x.1.1, n ≤ s) (i : ℕ) : rowCount (Assemble.build x) i ≤ s := by
  by_cases hi : i<x.1.1.length
  · have hend : i<(Segments.prefixEnds 0 x.1.1).length := by simpa using hi
    have hb : (blockAt (Assemble.build x) i).2.2.1 = x.1.1[i] := by
      change (Coordinates.read (Coordinates.tabulate (Segments.prefixEnds 0 x.1.1).length
        (Assemble.header (Segments.prefixEnds 0 x.1.1,x.2.1))) i).2.2.1 = x.1.1[i]
      rw [Coordinates.read_tabulate _ hend]
      change Segments.size (Segments.pack x.1) i = x.1.1[i]
      exact Segments.pack_size x.1 hi
    unfold rowCount
    exact (Nat.min_le_left _ _).trans (hb ▸ hs _ (List.getElem_mem _))
  · have hz : blockAt (Assemble.build x) i = default := by
      simp only [blockAt,Assemble.build,Assemble.separate,Segments.pack,Segments.prefixEnds_length]
      unfold read Coordinates.read
      rw [List.getElem?_eq_none]
      · rfl
      · simp [Coordinates.tabulate]; omega
    rw [rowCount,hz]
    exact (Nat.min_le_left _ _).trans (Nat.zero_le _)

/-- A successful raw length check gives the actual static support
premise of every subsequent initialized finite numerical trial. -/
-- Sketch: Begin/Launch/Prepare preserve the raw row-length table.
-- Apply the general assembled interval bound to that same table.
theorem rowLengthsOK_support (h : Retry.Header) (s : ℕ) (hs : rowLengthsOK h s=true) :
    ∀ i, rowCount (Begin.build h.1).1.1 i ≤ s := by
  have ha : ∀ n ∈ h.1.1.2.1.1, n ≤ s := by simpa [rowLengthsOK,List.all_eq_true] using hs
  intro i
  change rowCount (Assemble.build (h.1.1.2.1,h.1.1.2.2,_)) i ≤ s
  exact assemble_rowCount_le _ s ha i

end Engine.FixedGrid.Storage
