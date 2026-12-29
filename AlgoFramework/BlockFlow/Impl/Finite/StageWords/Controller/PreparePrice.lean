import BlockFlow.Impl.Finite.StageWords.Controller.NumericalRegion
import BlockFlow.Impl.Finite.StageWords.Controller.PreparedSearchCost
import MachineKit.FixedPolynomialWork

/-! # Initial scan, cap generation and zero witness

The public decision scale is computed once. The guard
generator measures the shared input once and executes a
fixed scalar program independently of that measurement.
-/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.NumericalController
open Engine MachineKit.Control BlockFlow.Gen BlockFlow.MaxFlow

variable (P : BlockFlow.MaxFlow.Input) (cfg : Config) (xs : List ℕ)

noncomputable def publicFee :=
  let l := scaleBits P.decisionScale
  P.m+2*l+2*(cfg.2.1*l)+200*l+2*P.capSum.log2+27

theorem shared_cost :
    sharedRegion.plan.cost (cfg,Check.graph P,xs) = publicFee P cfg := by
  change 1+Public.work (Public.sourceInput P cfg.2.1 cfg.2.2)+1=_
  rw [Public.work,Public.source_ell P _ _ _ P.capacities_eq,
    Public.source_sumPeak P _ _ _ P.capacities_eq]
  have he := Pack.count_graph P
  change (Check.graph P).2.2.2.length = P.m at he
  simp only [Public.sourceInput,he,publicFee]
  omega

variable (D d : Nat)

-- Sketch: The metric scan pays by encoded length, and the
-- cached witness consists of one zero per represented edge.
theorem prepare_cost (z : Search.Shared) :
    (prepareRegion D d).plan.cost z ≤ 4*span z+D+d+z.2.1.1.2.2.2.length+10 := by
  change RawMetricPlan.work z+1+(VerifiedRegion.polynomial D d).plan.cost (base z)+1+
    (z.2.1.1.2.2.2.length+1)+1 ≤ _
  have hs : RawMetricPlan.work z+1 ≤ 4*span z := StructuralWordWork.Bounded.scan z
  have hp := VerifiedRegion.polynomial_cost D d (base z)
  omega

noncomputable def prepareFee :=
  publicFee P cfg + (4*(13+3*P.m+xs.length)+D+d+P.m+10)

theorem prepare_shared_cost (hc : Public.Adequate P cfg.2.1 cfg.2.2) :
    (sharedRegion.thenDo (prepareRegion D d)).plan.cost (cfg,Check.graph P,xs) ≤
      prepareFee P cfg xs D d := by
  rw [VerifiedRegion.thenDo_cost,shared_cost]
  refine Nat.add_le_add le_rfl ((prepare_cost D d _).trans ?_)
  have he := Public.source_output P _ _ _ P.capacities_eq hc
  change Public.output (Check.graph P,cfg.2) = _ at he
  unfold shared
  rw [he]
  change 4*span (cfg,Search.sourcePublic P cfg.2.1,xs)+D+d+
    (Check.graph P).2.2.2.length+10 ≤ _
  have hm := Pack.count_graph P
  change (Check.graph P).2.2.2.length = P.m at hm
  rw [hm,sharedSpan]

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.NumericalController
