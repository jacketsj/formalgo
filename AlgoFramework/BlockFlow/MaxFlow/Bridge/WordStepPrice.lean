import BlockFlow.MaxFlow.Bridge.WordGraphPrice
import BlockFlow.Impl.Finite.StageWords.Controller.RefineLocalWork

/-! # Charge the installed refinement service

The local word-length estimate is the same public reserve as
the global graph cap. Supplying it once covers all reachable
thresholds, successful trims and guarded solver branches.
-/
namespace BlockFlow.MaxFlow.WordFlow.Installed

open Engine BlockFlow.Gen BlockFlow.Impl.CMGGame BlockFlow.Impl.Hierarchy
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Outer.StageWords.Controller
open Input.Resource

variable (a : ℕ) (A : Input → ℕ)

noncomputable def stepBill (P : Input) :=
  Refine.localBill P.normalized (a+2) (ell P) 240 (WordFlow.reserve P a) (tapeLength P a) +
    graphBill a A P

theorem stepBill_linear (ha : Small A) : Linear (stepBill a A) :=
  (localWork (a+2) 240 (reserve_small a) (tape_linear a)).add (graphBill_linear a A ha)

variable (h : GraphMachine.CompactReplay LocalNodeWords.output)
include h

-- Sketch: Only a passing split guard can consume the additive
-- graph allowance. The setup witness identifies its width.
theorem priced_steps (hp : ParentPrice a A) : PricedSteps a (stepBill a A) := by
  intro P xs hx F hF b hb S hs hg c hc i _ q _
  have hr : Refine.GraphCall.RealizesAt P.normalized graph (config P a) :=
    GraphMachine.realizes _ _ LocalNodeWords.node_live h
  have hz : 2^(globalCapBits (config P a).1 b.ell (config P a).2.1) ≤ (config P a).2.2 := by
    rw [hb.bits]
    exact le_rfl
  have hh := Refine.source_work P.normalized F hF P.normalized_positive b hb S c hc.1 q
    (config P a) xs i hz (WordFlow.reserve P a) le_rfl hs hg graph hr graphRegion
    (graphBill a A P) (graph_cost a A h hp P xs F hF b hb S hs hg c q i)
    NumericalController.retryCode (fun x => (NumericalController.retryCode_cost x).le)
  rw [hb.bits,hx] at hh
  exact hh

theorem certified_of_parents (hp : ∀ a, ∃ A : Input → ℕ, Input.Resource.Small A ∧ ParentPrice a A) : Certified call := by
  apply certified h
  intro k
  obtain ⟨B,hb,hp⟩ := hp k
  exact search_price h k (stepBill_linear k B hb) (priced_steps k B h hp)

end BlockFlow.MaxFlow.WordFlow.Installed
