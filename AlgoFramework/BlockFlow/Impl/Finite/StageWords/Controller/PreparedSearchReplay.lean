import BlockFlow.Impl.Finite.StageWords.Controller.NumericalPreparation
import BlockFlow.Impl.Finite.StageWords.Controller.SearchReplay

/-! exact full numerical controller replay. This is the final
source interface needed by the public tape and front-gate
composition. The hierarchy's actual graph call is the only
separately supplied computational replay contract. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.NumericalController
open Engine Engine.Library Formalgo.Lib.IR BlockFlow.Gen BinaryReplay BlockFlow.Gen.BinaryRounding
open BlockFlow.MaxFlow.Input BlockFlow.Ipm.Driver BlockFlow.Impl.Finite

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable (P : BlockFlow.MaxFlow.Input)

-- Sketch: The common global numerical reserve dominates both
-- public initial grid exponents from the actual graph scale.
theorem publicAdequate (cfg : Config)
    (hC : 2^(outerCapBits cfg.1 (scaleBits P.decisionScale) cfg.2.1) ≤ cfg.2.2) :
    Public.Adequate P cfg.2.1 cfg.2.2 := by
  have he := scaleBits_pos P.decisionScale_two_le
  have hb := outerCapBits_bounds cfg.1 _ cfg.2.1 he
  exact ⟨(Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans hb.outerGrid)).trans hC,
    (Nat.pow_le_pow_right (by decide) hb.staticGrid).trans hC⟩

@[local simp] private theorem run_link_pure {A : Type} (v : A) (xs : List ℕ) (i : ℕ) :
    run xs ((pure v : Method FiniteRandomRet A).link drawRandom) i = (v,i) := rfl

/-- The total public digital tape allowance of the actual
finite source search, expressed through its uniform threshold
allowance. -/
noncomputable def bits (a : ℕ) := queryLimit P.capSum*thresholdBits P a

-- Sketch: The encoded zero cache witness stores only its length
-- and zero words. The original shared graph already stores at
-- least one word per original edge occurrence.
theorem initialWitness (cfg : Config) (xs : List ℕ) (D d : ℕ) :
    let z := (cfg,Search.sourcePublic P cfg.2.1,xs)
    inputMetric (Search.sourceCache P ⟨0,P.capSum,Vector.replicate P.m 0⟩).2.2 ≤ max (stage D d z) 1 := by
  dsimp only
  have h : (Search.sourceCache P ⟨0,P.capSum,Vector.replicate P.m 0⟩).2.2=List.replicate P.m 0 := by
    unfold Search.sourceCache
    simp only [Vector.getElem_replicate]
    apply List.ext_getElem
    · simp
    · intros; simp
  rw [h]
  let z : Search.Shared := (cfg,Search.sourcePublic P cfg.2.1,xs)
  have hM : P.m ≤ inputMetric z := by
    let es := z.2.1.1.2.2.2
    have hh : inputMetric es ≤ inputMetric z := by
      have hpath : MachineKit.Control.Growth.MetricPath (fun x : Search.Shared=>x.2.1.1.2.2.2) := inferInstance
      exact hpath.le z
    have hl : es.length ≤ inputMetric es := le_inputMetric es (by change es.length∈es.length::_; simp)
    have he : es.length=P.m := by unfold es z Search.sourcePublic BlockFlow.MaxFlow.Check.graph; simp
    omega
  have hm : inputMetric (List.replicate P.m 0) ≤ P.m+1 := by
    apply Engine.WordMetric.metric_le
    · apply Engine.WordMetric.list (by simp)
      intro a ha
      have : a=0 := List.eq_of_mem_replicate ha
      rw [this]
      exact Engine.WordMetric.nat (by omega)
    · change ((List.replicate P.m 0).length :: (List.replicate P.m 0).flatMap (fun n : ℕ =>[n])).length ≤ _
      simp
  apply hm.trans
  unfold stage stageCap base metricBase
  change P.m+1 ≤ max (_+8*(cfg.2.2+inputMetric z+1)) 1
  omega

/-- Complete physical numerical source equality on the public
input encoding and full supplied bit tape. -/
-- Sketch: Compute exact shared scalar preparation, establish
-- the ranked search's arithmetic and digit invariants, apply
-- both guard transparency and complete source replay, and
-- identify the original zero cache initialization.
theorem prepared_output_source (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (cap : Vector ℕ P.m) (hc : vectorFn cap=P.cap) (hcap : ∀ e,0<P.cap e)
    (call : ConfiguredRefine) (cfg : Config) (hg : 240 ≤ cfg.2.1)
    (hcall : RealizesThresholds P call cfg)
    (hC : 2^(outerCapBits cfg.1 (scaleBits P.decisionScale) cfg.2.1) ≤ cfg.2.2)
    (D d : ℕ) (hmetric : StepMetric call D d) (xs : List ℕ)
    (htape : bits P cfg.1 ≤ xs.length) :
    SearchLoop.output (ThresholdLoop.output call) (prepare D d (shared (cfg,BlockFlow.MaxFlow.Check.graph P,xs)))=
      Search.proposalWords P (run xs ((fun z : FiniteMeter _=>z.value) <$>
        ((P.finiteSearch orig cap cfg.2.1 (P.physicalProvider cfg.1 cfg.2.1)).link drawRandom)) 0) := by
  let z : Search.Shared := (cfg,Search.sourcePublic P cfg.2.1,xs)
  let s : BlockFlow.MaxFlow.Input.Cache P.m := ⟨0,P.capSum,Vector.replicate P.m 0⟩
  have hs : P.CacheBounds s := ⟨Nat.zero_le _,le_rfl⟩
  have hp := Public.source_output P cfg.2.1 cfg.2.2 cap hc (publicAdequate P cfg hC)
  change Public.output (BlockFlow.MaxFlow.Check.graph P,cfg.2)=Search.sourcePublic P cfg.2.1 at hp
  have hshared : shared (cfg,BlockFlow.MaxFlow.Check.graph P,xs)=z := by unfold shared z; rw [hp]
  have hinit : (SearchLoop.start (prepare D d z)).2=SearchLoop.source P z (stage D d z) s 0 0 := by
    unfold SearchLoop.start prepare SearchLoop.source Search.sourceCache
    simp only [z,Search.sourcePublic,s,BlockFlow.MaxFlow.Check.graph,List.length_ofFn,Vector.getElem_replicate]
    congr 6
    apply List.ext_getElem
    · simp
    · intros; simp
  let cb := call
  have hcr := hcall
  have hh := SearchLoop.physicalFits P orig ho cap hc hcap cb cfg hg hcr hC D d hmetric xs
    (queryLimit P.capSum) s hs 0 (by simpa [bits] using htape) (initialWitness P cfg xs D d)
  rw [hshared,SearchLoop.output_eq cb _ _ (by
    rw [hinit]; exact hh)]
  have hcache : (prepare D d z).2.2.1=Search.sourceCache P s := by
    exact congrArg SearchLoop.cache hinit
  change Search.runSearch cb z (queryLimit P.capSum) (prepare D d z).2.2.1 0=_
  rw [hcache]
  change Search.runSearch cb (SearchLoop.sourceShared P cfg xs) (queryLimit P.capSum) (Search.sourceCache P s) 0=_
  rw [SearchLoop.runSearch_physicalSource P orig ho cap hc hcap cb cfg hg hcr hC D d hmetric xs
    (queryLimit P.capSum) s hs 0 (by simpa [bits] using htape)]
  unfold BlockFlow.MaxFlow.Input.finiteSearch BlockFlow.MaxFlow.Input.searchInit
  simp only [Charged.thenDo_value,Charged.pay_value,P.capSumPlan_value cap hc,Method.link_bind,
    run_map,run_bind,FiniteMeter.prepend]
  rfl

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.NumericalController
