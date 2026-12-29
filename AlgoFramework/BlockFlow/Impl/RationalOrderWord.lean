import BlockFlow.Impl.RationalOrder
import BlockFlow.Impl.Finite.RationalServiceBound
import Engine.RationalRankSortWord
import Engine.WordMetricRows

/-!
# Word complexity of exact rational sorting for fair sweeps

All tied entries retain the original order. The key bound grows
cubically in the magnitude cap, so a linear number of radix passes
in the input bit width suffices.
-/

namespace BlockFlow.Impl.RationalOrder

open BlockFlow.Spec Engine Engine.RationalWords BlockFlow.Gen
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Impl.Finite.RationalService (Instruction width_fits)

variable {n w : ℕ} (p : Fin n → ℚ)

theorem code_length (w : ℕ) :
    (Code.encode (Value := Nat) (input p w)).length = n * 3 + 2 := by
  change (Code.encode (Value := Nat) (input p w).1 ++ [2 ^ w]).length = _
  rw [List.length_append, WordMetric.listLength _ (k := 3) (fun _ => rfl)]
  simp [input]

theorem metric (hn : n ≤ 2 ^ w) (hp : ∀ i, RatWidth w (p i)) :
    inputMetric (input p w) ≤ 2 ^ (w + 3) := by
  have hb : 2 ^ w ≤ 2 ^ (w + 3) := Nat.pow_le_pow_right (by decide) (by omega)
  apply WordMetric.metric_le
  · exact WordMetric.prod (WordMetric.ofFn (hn.trans hb)
      (fun i => WordMetric.ratio (width_fits (hp i)) hb)) (WordMetric.nat hb)
  · rw [code_length,pow_add]
    have := Nat.pow_pos (by decide : 0 < 2) (n := w)
    omega

-- Sketch: The ceiling is twice the cube of the cap. Count the
-- quotient iterations, radix passes and all encoded input words.
theorem total_le (w : ℕ) :
    total Rank.Sort.work (input p w) ≤ 54 * (n + 1) * (w + 1) := by
  have he : Rank.ceiling (2 ^ w) = 2 ^ (w+w+w+1) := by
    simp only [Rank.ceiling,pow_add]
    ring
  change Rank.Sort.work (input p w) + (Code.encode (Value := Nat) (input p w)).length + 1 ≤ _
  rw [code_length]
  simp only [Rank.Sort.work,input,List.length_ofFn,he,Nat.log2_two_pow]
  nlinarith

-- Sketch: Install the stable sort program once and specialize its
-- output, word and cost bounds to an arbitrary potential array.
theorem word_sort :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC)
        (a : TDAlgorithm Instruction PC Rank.Sort.Input (List Nat)) (scale : ℕ),
      (∀ x, a.wordBits x ≤ scale * TDMachine.logInputSize x) ∧
      ∀ {n w : ℕ} (p : Fin n → ℚ), n ≤ 2 ^ w → (∀ i, RatWidth w (p i)) →
        let x := input p w
        (∃ ys, evalRat (sortByM p (List.finRange n)) = some ys ∧
          Outputs a (tdWordRAM MachineKit.Portable.wordArithmetic) x (ys.map Fin.val)) ∧
        (∃ k ≤ C * (n + 1) * (w + 1),
          HaltsWithin a (tdWordRAM MachineKit.Portable.wordArithmetic) x k) ∧
        a.wordSize x ≤ a.width + scale * (w + 3 + 1) := by
  obtain ⟨C,PC,t,width,prog,scale,h,ht⟩ := Rank.Sort.compiled
  let a : TDAlgorithm Instruction PC Rank.Sort.Input (List Nat) :=
    ⟨width, prog, fun x => scale * TDMachine.logInputSize x⟩
  refine ⟨C * 54,PC,t,a,scale,fun _ => le_rfl,?_⟩
  intro n w f hn hp
  obtain ⟨ys,he,hy⟩ := exact_order f hp
  obtain ⟨y,ho,hr⟩ := h (input f w)
  change y = Rank.Sort.output _ at hr
  rw [hr,hy] at ho
  refine ⟨⟨ys,he,ho⟩,⟨_,?_,ht _⟩,WordMetric.wordSize_le a (fun _ => le_rfl) _ (metric f hn hp)⟩
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left C (total_le f w)

end BlockFlow.Impl.RationalOrder
