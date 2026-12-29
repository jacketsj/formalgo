import BlockFlow.Impl.Fair.UpdateExact
import Engine.RationalSegmentMetric

/-! Work and word size of the complete signed row update. -/

namespace BlockFlow.Impl.Fair.UpdateWords

open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open Formalgo Formalgo.Lib.IR MachineKit.Control

variable {n m L : ℕ} (rows : RowData n m L)
  (z : Fin L → ℚ × ℚ) (inv : Fin L → ℚ) (err : Fin n → ℚ) (rate : ℚ)

theorem count_eq : SegmentSums.count (members rows) = rows.vertexSize := by
  simp [SegmentSums.count, List.sum_ofFn, RowData.vertexSize, members]

-- Sketch: Add the encoded rate and the table of nine-word sign records.
theorem code_length (C : Nat) :
    (Code.encode (Value := Nat) (pack rows z inv err rate C)).length =
      3 * n + rows.vertexSize + 11 * L + 9 := by
  change (Code.encode (Value := Nat) (SegmentSums.pack (members rows) err C) ++
      (Code.encode (Value := Nat) (encode rate) ++
        Code.encode (Value := Nat) (List.ofFn (signs z inv)))).length = _
  rw [List.length_append,List.length_append,SegmentSums.code_length,
    WordMetric.listLength _ (k := 9) (fun _ => rfl),List.length_ofFn,count_eq]
  have h : (Code.encode (Value := Nat) (encode rate)).length = 3 := rfl
  omega

-- Sketch: Combine both full passes and the transfer between them.
theorem total_eq (C : Nat) :
    let g := Guard.work (C,0,zero,zero)
    total work (pack rows z inv err rate C) =
      rows.vertexSize * (g + 5) + L * (7 * g + 71) + 3 * n + 53 := by
  let x := pack rows z inv err rate C
  change work x + (Code.encode (Value := Nat) x).length + 1 = _
  unfold x
  rw [code_length]
  simp only [work,pack,SegmentSums.work_eq,count_eq,UpdateRows.work,
    RegisterBatch.buildWork]
  simp only [SegmentSums.pack]
  ring

open BlockFlow.Impl.Finite.RationalService (width_fits)

-- Sketch: Treat the segmented input as a subrecord, then include
-- the new signs without increasing the asymptotic bit width.
theorem metric {b W : ℕ} (hz : ∀ i, Trace.Pair b (z i)) (hi : ∀ i, RatWidth b (inv i))
    (hr : RatWidth b rate) (hw : b ≤ W) (hn : n ≤ 2 ^ W) (hL : L ≤ 2 ^ W)
    (hm : rows.vertexSize ≤ 2 ^ W) (hs : SegmentSums.Safe (members rows) err (2 ^ W)) :
    inputMetric (pack rows z inv err rate (2 ^ W)) ≤ 2 ^ (W + 5) := by
  have ha : 2 ^ W ≤ 2 ^ (W + 5) := Nat.pow_le_pow_right (by decide) (by omega)
  have he := SegmentSums.metric hs hL hn (by rw [count_eq]; exact hm)
  apply WordMetric.metric_le
  · unfold pack
    refine WordMetric.prod ?_ (WordMetric.prod (WordMetric.ratio (width_fits (hr.mono hw)) ha)
      (WordMetric.ofFn (hL.trans ha) ?_))
    · intro x hx
      exact (le_inputMetric _ hx).trans (he.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    · intro i
      exact WordMetric.prod (WordMetric.ratio (width_fits ((hi i).mono hw)) ha)
        (WordMetric.prod (WordMetric.ratio (width_fits ((hz i).1.mono hw)) ha)
          (WordMetric.ratio (width_fits ((hz i).2.mono hw)) ha))
  · rw [code_length, pow_add]
    have := Nat.pow_pos (by decide : 0 < 2) (n := W)
    omega

end BlockFlow.Impl.Fair.UpdateWords
