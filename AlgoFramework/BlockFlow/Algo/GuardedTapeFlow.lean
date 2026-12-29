import BlockFlow.Algo.FinitePrice
import BlockFlow.MaxFlow.Bridge.FiniteProviderBudget
import BlockFlow.Impl.Finite.OuterCheckedProvider

/-!
# Guarded finite-arithmetic maximum flow on a near-linear tape

The driver takes the original graph and supplied bits. The same
uniform polynomial bounds both the number of bits and the sum of
the three recorded search charges, including rejected paths.
The independent packing and return programs have separate costs.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Independent BlockFlow.Gen BlockFlow.Impl.Finite.Outer Resource

/-- The solver validates resource envelopes before committing to
the hierarchy, numerical serializer, bit draws and retry loop. -/
def guardedProvider : ProviderFamily := fun P a => P.checkedProvider a 240

theorem guarded_reliable : guardedProvider.Reliable :=
  fun P h a => P.checkedProvider_correct h a 240

-- Sketch: A legitimate threshold has the public decision scale.
-- Substitute that scale into the independent request allowance.
theorem guarded_priced (a : ℕ) :
    guardedProvider.Priced a
      (fun P => P.checkedProviderBill (scaleBits P.decisionScale) a 240)
      (fun P => P.checkedProviderBitBill (scaleBits P.decisionScale) a) := by
  intro P h
  refine ⟨P.checkedProvider_bounded h a 240,?_⟩
  intro F _ b hb S _ c q
  have hw := P.checkedProvider_within a 240 F b S c q
  rw [hb.bits] at hw
  exact hw

-- Sketch: The guarded graph and numerical provider discharges
-- both hypotheses of the generic finite replay theorem.
theorem guarded_tape_flow (a : ℕ) :
    ∃ C d : ℕ, ∀ P : Input,
      let n := C * (P.m + 1) * P.inputBits ^ d
      (finiteFlowM guardedProvider a (Check.graph P)).Within (fun _ => 1) n ∧
      (∀ xs, total (finiteTape guardedProvider a (Check.graph P) xs).work ≤ n) ∧
      (∀ xs o, P.finiteTapeAnswer guardedProvider a xs = some o → P.MaxFlowSolved o) ∧
      (Law.uniform (Fin 2)).probability n
        (fun xs => P.finiteTapeAnswer guardedProvider a xs = none) ≤
          1 / ((P.m : ℚ) + 1) ^ a :=
  ProviderFamily.efficient guardedProvider guarded_reliable (guarded_priced (a+2))
    (checkedWork (a+2) 240) (checkedDigits (a+2))

end BlockFlow.MaxFlow.Input
