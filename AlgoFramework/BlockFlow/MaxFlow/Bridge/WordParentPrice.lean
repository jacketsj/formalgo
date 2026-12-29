import BlockFlow.MaxFlow.Bridge.WordStepPrice
import BlockFlow.MaxFlow.Bridge.WordObserved

/-! # Transfer a uniform local game rate to the full machine

Choose the rate before the instance or the public tape. A
polynomial in the reserved width remains polynomial in the
input scale. The graph guard covers the actual input grid.
-/
namespace BlockFlow.MaxFlow.WordFlow.Installed

open BlockFlow.Impl.CMGGame BlockFlow.Impl.Hierarchy BlockFlow.Impl.Level
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Services BlockFlow.Approx.Level
open Input.Resource

/-- A common polynomial across all game sizes and grid choices. -/
def UniformRate : Prop :=
  ∃ K j : ℕ, ∀ B r l S W : ℕ, hierarchyWidthPolynomial B r (graphInputBits S l) ≤ W →
    GraphMachine.PublicNodePricedBounded LocalNodeWords.region.plan B r l S (2^W)
      (K*(W+1)^j)

theorem parent_prices (h : UniformRate) (a : ℕ) :
    ∃ A : Input → ℕ, Input.Resource.Small A ∧ ParentPrice a A := by
  obtain ⟨K,j,hk⟩ := h
  refine ⟨_,(constant K).mul (((reserve_small a).add (constant 1)).pow j),?_⟩
  intro P S _ hg
  exact hk _ _ _ _ _ (graphOperandBits_global (a := a+2) hg)

theorem of_uniform_rate (hr : GraphMachine.CompactReplay LocalNodeWords.output)
    (hp : UniformRate) : Certified call :=
  certified_of_parents hr (parent_prices hp)

end BlockFlow.MaxFlow.WordFlow.Installed
