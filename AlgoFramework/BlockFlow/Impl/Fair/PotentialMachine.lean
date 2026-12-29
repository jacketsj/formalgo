import BlockFlow.Impl.Fair.PotentialWord
import BlockFlow.Impl.Fair.PotentialSize
import BlockFlow.Impl.Finite.RationalServiceBound

/-!
# Compiled vertex potentials from the current signed row weights

The single program is uniform in dimensions, precision and memberships.
Time is linear in the stored incidence volume at a fixed word width.
-/

namespace BlockFlow.Impl.Fair.PotentialWords

open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Impl.Finite.RationalService (Instruction)

-- Sketch: Use the same machine at every graph. Its second output
-- field identifies the source gather and its first retains the tables.
theorem word_potential :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC)
        (a : TDAlgorithm Instruction PC PotentialWords.Input SegmentSums.Input),
      ∀ {n m L w v W : ℕ} (rows : RowData n m L) (ms : Vector (List (Fin L)) n)
        (z : Fin L → ℚ × ℚ) (inv : Fin L → ℚ),
        (∀ i, Trace.Pair w (z i)) → (∀ i, RatWidth v (inv i)) →
        Registers.width (max w v) 2 ≤ W → w + w + 1 + v ≤ W →
        (∀ j, 1 + (memberships ms j).length * (w + w + 1 + v + 1) ≤ W) →
        n ≤ 2 ^ W → L ≤ 2 ^ W → Buckets.size ms ≤ 2 ^ W →
        let x := pack ms z inv (2 ^ W)
        let g := 24 * (W + 1) + 71
        (∃ t p, evalRat (potentialM rows ms 0 inv z) = some p ∧
          Outputs a (tdWordRAM MachineKit.Portable.wordArithmetic) x
            (t, List.ofFn (fun j => (1,encode (p j))))) ∧
        HaltsWithin a (tdWordRAM MachineKit.Portable.wordArithmetic) x
          (C * (L * (2*g + 38) + n * (g + 11) + Buckets.size ms * (g + 5) + 36)) ∧
        a.wordSize x ≤ a.width + a.scale * (W + 5 + 1) := by
  obtain ⟨C,PC,i,a,h,t⟩ := compiled
  refine ⟨C,PC,i,a,?_⟩
  intro n m L w v W rows ms z inv hz hi hc hb hs hn hl hm
  let x := pack ms z inv (2 ^ W)
  refine ⟨⟨(output x).1,_,eval_eq rows ms z inv,?_⟩,?_,
    WordMetric.wordSize_le a _ (metric ms z inv hz hi (by omega) (by omega) hn hl hm)⟩
  · obtain ⟨y,hy,he⟩ := h x
    change y = output x at he
    rw [he] at hy
    rw [← exact_rows ms z inv hz hi hc hb hs]
    exact hy
  · have ht := t (pack ms z inv (2 ^ W))
    have hg : Guard.cap (2 ^ W) = 2 ^ W := max_eq_right (Nat.pow_pos (by decide))
    simpa only [total_eq, Guard.work, hg, Nat.log2_two_pow] using ht

end BlockFlow.Impl.Fair.PotentialWords
