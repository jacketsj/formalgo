import BlockFlow.Impl.Fair.UpdateCost
import BlockFlow.Impl.Fair.UpdateRowsExact
import BlockFlow.Impl.Fair.RowWords
import Engine.RationalSegmentCost

/-!
# Signed row updates from the actual vertex errors

The first region computes the row error on the shared grid.
The second consumes that exact column, the inverse scales and
the old weight pairs. The safety proof covers all intermediate
values before the updated signs are extracted.
-/

namespace BlockFlow.Impl.Fair.UpdateWords

open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec

variable {n m L d l w v k D W : ℕ} (rows : RowData n m L)
  (z : Fin L → ℚ × ℚ) (inv : Fin L → ℚ) (err : Fin n → ℚ) (rate : ℚ)

def members (i : Fin L) := Buckets.row rows.vertices i

def sums (i : Fin L) := ((members rows i).map err).sum

def signs (i : Fin L) : Signs :=
  (encode (inv i),encode (z i).1,encode (z i).2)

def pack (C : ℕ) : Input :=
  (SegmentSums.pack (members rows) err C,encode rate,List.ofFn (signs z inv))

-- Sketch: Read the computed error before reducing the six scalar calls.
theorem eval_eq :
    evalRat (updateM rows 0 1 rate inv err z) =
      some (UpdateRows.result z inv (sums rows err) rate) := by
  apply evalRat_gather
  intro j
  rw [updateRow,evalRat_bind,RowWords.sum_zero]
  rfl

variable (hf : Trace.Cells D w err) (hd : GridSize d D)
  (hl : ∀ i, (members rows i).length ≤ 2 ^ l)
  (hu : d + (l + w) + 1 ≤ W)
include hf hd hl hu

-- Sketch: The membership pass returns exact grid sums.
-- The record copy pairs each one with its own fields.
theorem column :
    let x := pack rows z inv err rate (2 ^ W)
    let b := (SegmentSums.build x.1,x.2)
    (List.range (length b)).map (cell b) =
      List.ofFn (UpdateRows.row z inv (sums rows err)) := by
  dsimp only
  apply List.ext_getElem
  · rw [List.length_map,List.length_range,List.length_ofFn]
    rfl
  · intro i _ h
    have hL : i < L := by simpa using h
    rw [List.getElem_map, List.getElem_range]
    simp only [cell,pack,SegmentSums.build_exact (RowWords.grid (members rows) hf hd hl hu)]
    simp [Coordinates.read,UpdateRows.row,sums,signs,hL]

theorem output_eq :
    output (pack rows z inv err rate (2 ^ W)) =
      UpdateRows.build (UpdateRows.pack z inv (sums rows err) rate (2 ^ W)) := by
  have he := column rows z inv err rate hf hd hl hu
  dsimp only at he
  unfold output
  dsimp only
  rw [he]
  rfl

-- Sketch: The fixed-depth bound applies to the two old weights,
-- the error sum, both scalar inputs and the constant one.
theorem exact_rows {b : ℕ} (hz : ∀ j, Trace.Pair b (z j))
    (hi : ∀ j, RatWidth b (inv j)) (hr : RatWidth b rate)
    (hb : d + (l + w) + 1 ≤ b) (hc : Registers.width b 6 ≤ W) :
    (output (pack rows z inv err rate (2 ^ W))).2.2 =
      List.ofFn (UpdateRows.answer z inv (sums rows err) rate) := by
  rw [output_eq rows z inv err rate hf hd hl hu]
  apply UpdateRows.exact_rows _ _ _ _ hz hi _ hr (by omega)
    (Nat.pow_le_pow_right (by decide) hc)
  intro j
  have h := Trace.common (members rows j) hf hd (hl j) hb
  exact ((h.post _ (RowWords.sum_zero _)).width hd).mono hb

end BlockFlow.Impl.Fair.UpdateWords
