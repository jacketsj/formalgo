import BlockFlow.Impl.Fair.RowWords
import BlockFlow.Impl.Finite.RationalServiceBound
import Engine.RationalSegmentMetric
import Engine.RationalSegmentSumsWord

/-!
# One word machine for sparse fair-cut sums

Apply either the common denominator bound or the short row bound
before invoking the program. The time includes both tables,
every index, every row header and the output array allocation.
-/

namespace BlockFlow.Impl.Fair.RowWords

open Engine Engine.RationalWords Engine.RationalWords.SegmentSums BlockFlow.Spec
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Impl.Finite.RationalService (Instruction)

/-- Work in terms of incidence volume and the permitted bit width. -/
def charge {n m : ℕ} (r : Fin n → List (Fin m)) (w : ℕ) :=
  count r * (24 * (w + 1) + 76) + n * (24 * (w + 1) + 82) + 3 * m + 10

-- Sketch: Substitute the power-of-two cap into the exact sparse work equation.
theorem charge_eq {n m : ℕ} (r : Fin n → List (Fin m)) (f : Fin m → ℚ) (w : ℕ) :
    total work (pack r f (2^w)) = charge r w := by
  rw [total_eq]
  have h : Guard.cap (2^w) = 2^w := max_eq_right (Nat.pow_pos (by decide))
  simp only [Guard.work, h, Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2), charge]

-- Sketch: Replace the second output field by the canonical answers
-- while retaining the first field of shared arrays.
theorem word_sums :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC) (a : TDAlgorithm Instruction PC
      SegmentSums.Env SegmentSums.Input),
      ∀ {n m w : ℕ} (r : Fin n → List (Fin m)) (f : Fin m → ℚ),
        Safe r f (2^w) → n ≤ 2^w → m ≤ 2^w → count r ≤ 2^w →
        let x := pack r f (2^w)
        (∃ z, evalRat (Method.gather (fun j => sumListM 0 f (r j))) = some z ∧
          Outputs a (tdWordRAM MachineKit.Portable.wordArithmetic) x
            (x, List.ofFn (fun j => (1,encode (z j))))) ∧
        HaltsWithin a (tdWordRAM MachineKit.Portable.wordArithmetic) x (C * charge r w) ∧
        a.wordSize x ≤ a.width + a.scale * (w + 4 + 1) := by
  obtain ⟨C,PC,i,a,h,t⟩ := SegmentSums.compiled
  refine ⟨C,PC,i,a,?_⟩
  intro n m w r f hs hn hm hv
  refine ⟨⟨_,gather_eval r,?_⟩,?_,WordMetric.wordSize_le a _ (metric hs hn hm hv)⟩
  · obtain ⟨y,hy,he⟩ := h (pack r f (2^w))
    change y = build _ at he
    rw [he] at hy
    rw [← build_exact hs]
    exact hy
  · rw [← charge_eq r f w]
    exact t _

end BlockFlow.Impl.Fair.RowWords
