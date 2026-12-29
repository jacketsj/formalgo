import BlockFlow.Impl.Finite.StageWords.Controller.NumericalReplay
import BlockFlow.Impl.Finite.StageWords.Controller.ActionWork
import BlockFlow.Impl.Finite.StageWords.Controller.ThresholdWork
import BlockFlow.Impl.Finite.StageWords.Controller.SearchWork

/-! # Price the complete prepared search

A local allowance is used only on a successful physical
trim. The threshold and binary search recurrences then
charge exactly the guarded paths that can be reached.
-/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.NumericalController
open Engine Engine.Library MachineKit.Control BlockFlow.Gen
open BlockFlow.MaxFlow.Input BlockFlow.Gen.BinaryRounding BlockFlow.Impl.Finite
open BlockFlow.Ipm.Driver

variable (P : BlockFlow.MaxFlow.Input)
variable (call : ConfiguredRefine) (p : VerifiedRegion call) (cfg : Config)
    (xs : List Nat) (B : Nat)

def LocalPrice : Prop :=
  ∀ F, F ≤ P.capSum → ∀ b, Setup.Rep P F b → ∀ S,
    0 < S → S ≤ 2^(cfg.2.1*b.ell) → ∀ c, P.PhysicalCursor cfg.1 b.ell cfg.2.1 c →
      ∀ i, i ≤ xs.length → ∀ q, (singletonTrimPlan c.point S (75*b.ell+3)).value = some q →
        p.plan.cost (Refine.sourceConfig P b S c q cfg xs i) ≤ B

noncomputable def actionFee := 5000*(scaleBits P.decisionScale+1)*(P.n+P.redEdges+1)+B

noncomputable def thresholdFee :=
  (loopLimits (scaleBits P.decisionScale)).fuel*StageLoop.pathFee P xs (actionFee P B)+
    500*(P.n+P.redEdges+1)+10

noncomputable def searchFee := queryLimit P.capSum*SearchLoop.pathFee P xs (thresholdFee P xs B)+6

variable (hcap : ∀ e, 0 < P.cap e) (hg : 240 ≤ cfg.2.1)
    (hcall : RealizesThresholds P call cfg)
    (hC : 2^(outerCapBits cfg.1 (scaleBits P.decisionScale) cfg.2.1) ≤ cfg.2.2)
    (D d : Nat) (hmetric : StepMetric call D d) (hp : LocalPrice P call p cfg xs B)

include hcap hg hcall hC hmetric hp in
theorem threshold_cost (F i : Nat) (hF : F ≤ P.capSum)
    (hi : i+thresholdBits P cfg.1 ≤ xs.length) :
    (ThresholdLoop.region call p).plan.cost
      (SearchLoop.sourceShared P cfg xs,i,F,SearchLoop.sourceStageCap P cfg D d xs) ≤
        thresholdFee P xs B := by
  refine ThresholdLoop.region_physical P _ P.endpoints_eq _ P.capacities_eq hcap
    call p cfg hg hcall hC D d hmetric xs (actionFee P B) ?_ F i hF hi
  intro f hf b hb S hS hw c hc j hj
  have h := Controller.region_source_cost P f S hf hcap b hb c cfg xs j call p B
    (hp f hf b hb S hS hw c hc j hj)
  rw [hb.bits] at h
  exact h

noncomputable def initial : BlockFlow.MaxFlow.Input.Cache P.m :=
  ⟨0,P.capSum,Vector.replicate P.m 0⟩

include hC in
theorem prepare_eq :
    prepare D d (shared (cfg,BlockFlow.MaxFlow.Check.graph P,xs)) =
      ((queryLimit P.capSum,SearchLoop.sourceStageCap P cfg D d xs,
         SearchLoop.sourceSearchCap P cfg D d xs),SearchLoop.sourceShared P cfg xs,
         Search.sourceCache P (initial P),0) := by
  have he := Public.source_output P cfg.2.1 cfg.2.2 _ P.capacities_eq (publicAdequate P cfg hC)
  change Public.output (BlockFlow.MaxFlow.Check.graph P,cfg.2) = _ at he
  have hz : Search.sourceCache P (initial P) =
      (0,P.capSum,List.replicate P.m 0) := by
    unfold Search.sourceCache initial
    simp only [Vector.getElem_replicate]
    congr 2
    apply List.ext_getElem
    · simp
    · intros; simp
  unfold shared
  rw [he,hz]
  have hm := BlockFlow.MaxFlow.Pack.count_graph P
  change (BlockFlow.MaxFlow.Check.graph P).2.2.2.length = P.m at hm
  unfold prepare
  dsimp only
  rw [hm]
  rfl

include hcap hg hcall hC hmetric hp in
theorem search_cost (htape : bits P cfg.1 ≤ xs.length) :
    (SearchLoop.region (ThresholdLoop.output call) (ThresholdLoop.region call p)).plan.cost
      (prepare D d (shared (cfg,BlockFlow.MaxFlow.Check.graph P,xs))) ≤ searchFee P xs B := by
  rw [prepare_eq P cfg xs hC D d]
  refine SearchLoop.region_physical P _ P.endpoints_eq _ P.capacities_eq hcap call cfg
    hg hcall hC D d hmetric xs (ThresholdLoop.region call p) (thresholdFee P xs B)
    ?_ (queryLimit P.capSum) (initial P) ⟨Nat.zero_le _,le_rfl⟩ 0
    (by rw [zero_add]; exact htape) (initialWitness P cfg xs D d)
  intro F hf i hi
  exact threshold_cost P call p cfg xs B hcap hg hcall hC D d hmetric hp F i hf hi

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.NumericalController
