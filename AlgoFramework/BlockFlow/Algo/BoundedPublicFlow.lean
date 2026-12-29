import BlockFlow.MaxFlow.Bridge.FinitePhysicalBudget
import BlockFlow.MaxFlow.Bridge.PublicContract

/-!
# Finite maximum flow with point-width checks

Installs the same guards used for physical cursor invariants.
The front and return programs remain fixed. The bit allocation
is inherited from the inner checked provider.
-/

namespace BlockFlow.MaxFlow.Input

open Engine BlockFlow.Gen BlockFlow.Impl.Finite.Outer Resource

/-- Check the incoming and outgoing columns at each refinement. -/
def boundedProvider : ProviderFamily := fun P a => P.physicalProvider a 240

theorem bounded_reliable : boundedProvider.Reliable :=
  fun P h a => P.physicalProvider_correct h a 240

-- Sketch: A legitimate threshold has the public decision scale.
-- Substitute that scale into the independent request allowance.
theorem bounded_priced (a : ℕ) :
    boundedProvider.Priced a
      (fun P => P.physicalProviderBill (scaleBits P.decisionScale) a 240)
      (fun P => P.checkedProviderBitBill (scaleBits P.decisionScale) a) := by
  intro P h
  refine ⟨P.physicalProvider_bounded h a 240,?_⟩
  intro F _ b hb S _ c q
  have hw := P.physicalProvider_within a 240 F b S c q
  rw [hb.bits] at hw
  exact hw


-- Sketch: Add the point checks at each query and apply the same
-- composition result as for the inner provider.
theorem bounded_public_flow :
    ∃ w : Boundary, ∀ a, ∃ C d : ℕ, ∀ P : Input,
      P.PublicContract w boundedProvider stages a (C * (P.m+1) * P.inputBits ^ d) :=
  ProviderFamily.public_contract stages_valid stages_realized fun a =>
    ProviderFamily.efficient boundedProvider bounded_reliable (bounded_priced (a+2))
      (physicalWork (a+2) 240) (checkedDigits (a+2))

end BlockFlow.MaxFlow.Input
