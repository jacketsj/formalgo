import BlockFlow.Impl.Fair.UpdateWord
import BlockFlow.Impl.Fair.UpdateSize
import BlockFlow.Impl.Finite.RationalServiceBound

/-!
# Compiled signed weight update from sparse vertex errors

The complete region performs one sparse gather, one record transfer
and one fixed-depth arithmetic program per row. The resulting weight
pairs occupy the last table in the returned storage.
-/

namespace BlockFlow.Impl.Fair.UpdateWords

open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Impl.Finite.RationalService (Instruction)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
-- Sketch: The public grid and row sizes discharge the sparse guards.
-- Use the same register width for all six local operations.
theorem word_update :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC)
        (a : TDAlgorithm Instruction PC UpdateWords.Input UpdateRows.Output),
      ∀ {n m L d l w b D W : ℕ} (rows : RowData n m L) (z : Fin L → ℚ × ℚ)
        (inv : Fin L → ℚ) (err : Fin n → ℚ) (rate : ℚ),
        Trace.Cells D w err → GridSize d D →
        (∀ i, (members rows i).length ≤ 2 ^ l) →
        (∀ i, Trace.Pair b (z i)) → (∀ i, RatWidth b (inv i)) → RatWidth b rate →
        d + (l + w) + 1 ≤ b → Registers.width b 6 ≤ W →
        n ≤ 2 ^ W → L ≤ 2 ^ W → rows.vertexSize ≤ 2 ^ W →
        let x := pack rows z inv err rate (2 ^ W)
        let g := 24 * (W + 1) + 71
        (∃ t u p, evalRat (updateM rows 0 1 rate inv err z) = some p ∧
          Outputs a (tdWordRAM MachineKit.Portable.wordArithmetic) x
            (t,u,List.ofFn (fun j => (1,encode (p j).1,encode (p j).2)))) ∧
        HaltsWithin a (tdWordRAM MachineKit.Portable.wordArithmetic) x
          (C * (rows.vertexSize * (g + 5) + L * (7 * g + 71) + 3 * n + 53)) ∧
        a.wordSize x ≤ a.width + a.scale * (W + 5 + 1) := by
  obtain ⟨C,PC,i,a,h,t⟩ := compiled
  refine ⟨C,PC,i,a,?_⟩
  intro n m L d l w b D W rows z inv err rate hf hd hl hz hi hr hb hc hn hL hm
  have hw : b ≤ W := by
    have h0 := Registers.width_le b (show 0 ≤ 6 by decide)
    exact (by simpa [Registers.width] using h0.trans hc)
  have hu := hb.trans hw
  let x := pack rows z inv err rate (2 ^ W)
  have hs := RowWords.grid (members rows) hf hd hl hu
  refine ⟨⟨(output x).1,(output x).2.1,_,eval_eq rows z inv err rate,?_⟩,?_,
    WordMetric.wordSize_le a _ (metric rows z inv err rate hz hi hr hw hn hL hm hs)⟩
  · obtain ⟨y,hy,he⟩ := h x
    change y = output x at he
    rw [he] at hy
    have ho := exact_rows rows z inv err rate hf hd hl hu hz hi hr hb hc
    unfold UpdateRows.answer at ho
    rw [← ho]
    exact hy
  · have ht := t (pack rows z inv err rate (2 ^ W))
    have hg : Guard.cap (2 ^ W) = 2 ^ W := max_eq_right (Nat.pow_pos (by decide))
    simpa only [total_eq, Guard.work, hg, Nat.log2_two_pow] using ht

end BlockFlow.Impl.Fair.UpdateWords
