import BlockFlow.Impl.Finite.RationalServiceBound
import BlockFlow.Impl.Fair.BoxWordCost

/-! A single optimizer on arbitrary sparse graphs and potentials. -/

namespace BlockFlow.Impl.Fair.BoxWords
open Engine Engine.RationalWords Engine.RationalWords.OrientedBox BlockFlow.Spec
open Formalgo Formalgo.Lib.IR MachineKit.Control BlockFlow.Gen

open BlockFlow.Impl.Finite.RationalService (Instruction)

-- Sketch: Specialize the compiled postcondition and both resource
-- estimates at the exact arrays for the source call.
theorem word_optimizer :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC) (a : TDAlgorithm Instruction PC
        OrientedBox.Input (List Words)),
      ∀ {n m w : ℕ} (G : Digraph n m) (u : BoxData ℚ m) (p : Fin n → ℚ),
        n ≤ 2^w → m ≤ 2^w →
        (∀ i, RatWidth w (u.fwd i)) → (∀ i, RatWidth w (u.back i)) →
        (∀ i, RatWidth w (p i)) →
        (∃ f, evalRat (optimizerM G u 0 p) = some f ∧
          Outputs a (tdWordRAM MachineKit.Portable.wordArithmetic) (input G u p)
            (List.ofFn (fun i => encode (f i)))) ∧
        HaltsWithin a (tdWordRAM MachineKit.Portable.wordArithmetic) (input G u p)
          (C * (13*m + 3*n + 5)) ∧
        a.wordSize (input G u p) ≤ a.width + a.scale * (w+4+1) := by
  obtain ⟨C,PC,i,a,h,t⟩ := OrientedBox.compiled
  refine ⟨C,PC,i,a,?_⟩
  intro n m w G u p hn hm hf hb hp
  refine ⟨⟨_,optimum_eval G u p,?_⟩,?_,WordMetric.wordSize_le a _ (metric G u p hn hm hf hb hp)⟩
  · obtain ⟨y,hy,he⟩ := h (input G u p)
    change y = output _ at he
    rw [he,output_eq] at hy
    exact hy
  · rw [← total_eq G u p]
    exact t _

end BlockFlow.Impl.Fair.BoxWords
