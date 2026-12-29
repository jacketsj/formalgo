import BlockFlow.Impl.Fair.BalanceCost
import BlockFlow.Impl.Finite.RationalServiceBound
import Engine.RationalBalanceWord

/-! Word realization of residual demand with retained input flow. -/

namespace BlockFlow.Impl.Fair.BalanceWords

open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.Finite.RationalService (Instruction)
open Formalgo Formalgo.Lib.IR MachineKit.Control

-- Sketch: Install the compiled balance controller and use the same
-- public bit cap for both endpoint and pointwise arithmetic.
theorem word_remainder :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC)
        (a : TDAlgorithm Instruction PC Balance.Saved Balance.Output),
      ∀ {n m d l w W D : ℕ} (G : Digraph n m) (b : Fin n → ℚ) (f : Fin m → ℚ),
        Trace.Cells D w b → Trace.Cells D w f → GridSize d D →
        n ≤ 2 ^ W → m ≤ 2 ^ l → d + Trace.errBits l w + 1 ≤ W →
        let x := input G b f D w W
        (∃ r, evalRat (remainderM G b f) = some r ∧
          Outputs a (tdWordRAM MachineKit.Portable.wordArithmetic) x
            (x.1,1,List.ofFn (encode ∘ r))) ∧
        (∃ k ≤ C * ((2*m+n)*(24*(W+1)+75) + 8*m + 6*n + 28),
          HaltsWithin a (tdWordRAM MachineKit.Portable.wordArithmetic) x k) ∧
        a.wordSize x ≤ a.width + a.scale * (W + 5 + 1) := by
  obtain ⟨C,PC,i,a,h,t⟩ := Balance.compiled
  refine ⟨C,PC,i,a,?_⟩
  intro n m d l w W D G b f hb hf hd hn hm hw
  let x := input G b f D w W
  obtain ⟨r,hs,hy⟩ := exact_output G b f hb hf hd hm hw
  obtain ⟨z,ho,hz⟩ := h x
  change z = Balance.output x at hz
  rw [hz] at ho
  refine ⟨⟨r,hs,?_⟩,⟨_,Nat.mul_le_mul_left C (total_le G b f hd hm hw),t x⟩,
    WordMetric.wordSize_le a _ (metric G b f hb hf hd hn hm hw)⟩
  rw [← hy]
  exact ho

end BlockFlow.Impl.Fair.BalanceWords
