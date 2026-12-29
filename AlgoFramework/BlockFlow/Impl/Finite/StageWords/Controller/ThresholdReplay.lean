import BlockFlow.Impl.Finite.StageWords.Controller.ReachableCap
import BlockFlow.Impl.Finite.StageWords.Controller.ThresholdLoop
import BlockFlow.Impl.Finite.OuterThresholdWork

/-! The complete guarded physical threshold independently
replays the installed finite source. The source digit allowance
is also the public guard-transparency budget. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller
open Engine Engine.Library Formalgo.Lib.IR BlockFlow.Gen BinaryReplay BlockFlow.Gen.BinaryRounding
open BlockFlow.MaxFlow.Input BlockFlow.Ipm.Driver BlockFlow.Impl.Finite

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable (P : BlockFlow.MaxFlow.Input)

noncomputable def thresholdBits (a : ℕ) :=
  (loopLimits (scaleBits P.decisionScale)).fuel*P.checkedProviderBitBill (scaleBits P.decisionScale) a

-- Sketch: Substitute the exact per-threshold setup scale in the
-- actual installed provider's unit digit allowance.
theorem threshold_within (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (cap : Vector ℕ P.m) (hc : vectorFn cap=P.cap) (cfg : Config) (hg : 240 ≤ cfg.2.1)
    (F : ℕ) (hF : F ≤ P.capSum) :
    ((P.finiteThreshold orig cap F cfg.2.1 (P.physicalProvider cfg.1 cfg.2.1)).link drawRandom).Within
      (fun _=>1) (thresholdBits P cfg.1) := by
  apply Method.Within.link _ _ drawRandom_within
  apply P.finiteThreshold_within F orig cap ho hc cfg.2.1 hg _ randomPrice _ _ hF
  intro F _ b hb S _ c q
  rw [←hb.bits]
  exact P.physicalProvider_within cfg.1 cfg.2.1 F b S c q

/-- Reachable callback realization at all actual represented
thresholds, with a common public numerical cap and grid degree. -/
def RealizesThresholds (call : ConfiguredRefine) (cfg : Config) : Prop :=
  ∀ F, F ≤ P.capSum → ∀ b, BlockFlow.MaxFlow.Input.Setup.Rep P F b →
    ∀ S, 0<S → S ≤ 2^(cfg.2.1*b.ell) →
      RefineCall.RealizesPhysical P (fun y=>call (cfg,y)) F b S cfg.1 cfg.2.1

@[local simp] private theorem run_link_pure {A : Type} (v : A) (xs : List ℕ) (i : ℕ) :
    run xs ((pure v : Method FiniteRandomRet A).link drawRandom) i = (v,i) := rfl

/-- Each actual reached threshold has exact indexed replay
and its emitted natural witness fits the checked live cap. -/
-- Sketch: Use exact seed initialization, its independent
-- physical invariant, the live guards, and the full source
-- stage replay. Every terminal witness was an accepted reply.
theorem thresholdPhysicalReplay (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (cap : Vector ℕ P.m) (hc : vectorFn cap=P.cap) (hcap : ∀ e,0<P.cap e)
    (call : ConfiguredRefine) (cfg : Config) (hg : 240 ≤ cfg.2.1)
    (hcall : RealizesThresholds P call cfg)
    (hC : 2^(outerCapBits cfg.1 (scaleBits P.decisionScale) cfg.2.1) ≤ cfg.2.2)
    (D d : ℕ) (hmetric : StepMetric call D d) (xs : List ℕ) (F i : ℕ)
    (hF : F ≤ P.capSum) (htape : i+thresholdBits P cfg.1 ≤ xs.length) :
    let shared := (cfg,Search.sourcePublic P cfg.2.1,xs)
    let C := stageCap D d (metricBase cfg (inputMetric shared))
    let z := ThresholdLoop.output call (shared,i,F,C)
    z=answerWords P (run xs ((fun z : FiniteMeter _=>z.value) <$>
      ((P.finiteThreshold orig cap F cfg.2.1 (P.physicalProvider cfg.1 cfg.2.1)).link drawRandom)) i) ∧
    inputMetric z.2.1 ≤ max C 1 ∧ z=Search.threshold call shared i F := by
  dsimp only
  let b := (P.setupPlan orig cap F).value
  have hb : BlockFlow.MaxFlow.Input.Setup.Rep P F b := P.setupPlan_rep orig cap F ho hc
  let H := (powerTwoPlan (cfg.2.1*b.ell-1)).value
  have hH := P.finiteScale_spec F cfg.2.1 b hb hg
  have hpub : Search.sourcePublic P cfg.2.1= (Setup.sourceInput P b H F).1 := by
    unfold Search.sourcePublic Setup.sourceInput
    have hh : H=2^(cfg.2.1*b.ell-1) := powerTwoPlan_value _
    rw [hh,←hb.bits,hb.grid.denom]
  let shared := (cfg,Search.sourcePublic P cfg.2.1,xs)
  let M := inputMetric shared
  let C := stageCap D d (metricBase cfg M)
  let r := (P.finiteFirstPlan orig cap F H b).value
  have hs := Setup.source_output P orig ho cap hc b H F hb
  have hinput : ThresholdLoop.stageInput (shared,i,F,C)=(((loopLimits b.ell).fuel,C),cfg,sourceState P b (2*H) r xs i) := by
    unfold ThresholdLoop.stageInput shared ThresholdLoop.cap ThresholdLoop.index ThresholdLoop.F
    rw [hpub]
    dsimp only
    rw [show ((Setup.sourceInput P b H F).1,F)=Setup.sourceInput P b H F from rfl,hs]
    rfl
  have hr := P.finiteFirst_physicalCursor F hF hcap orig cap ho hc H hH.1 b hb cfg.1 cfg.2.1 hH.2.1.le
  have hcalc := hcall F hF b hb (2*H) (by omega) hH.2.1.le
  have hcfg := WordMetric.metric_fst_le cfg (Search.sourcePublic P cfg.2.1,xs)
  have hxs := (WordMetric.metric_snd_le (Search.sourcePublic P cfg.2.1) xs).trans
    (WordMetric.metric_snd_le cfg (Search.sourcePublic P cfg.2.1,xs))
  have ht : i+(loopLimits b.ell).fuel*P.checkedProviderBitBill b.ell cfg.1 ≤ xs.length := by
    simpa only [hb.bits,thresholdBits] using htape
  have hC' : 2^(outerCapBits cfg.1 b.ell cfg.2.1) ≤ cfg.2.2 := by simpa only [hb.bits] using hC
  have hf := stageFits P F hF hcap orig ho b hb (2*H) cfg call hcalc hH.2.1.le hC'
    D d hmetric xs M hcfg hxs (loopLimits b.ell).fuel r hr i ht
  change ThresholdLoop.output call (shared,i,F,C)=_ ∧
    inputMetric (ThresholdLoop.output call (shared,i,F,C)).2.1 ≤ max C 1 ∧
    ThresholdLoop.output call (shared,i,F,C)=Search.threshold call shared i F
  rw [ThresholdLoop.output,hinput,StageLoop.output_eq call _ hf]
  refine ⟨?_,stageWitness_le call C _ cfg _ hf,?_⟩
  · rw [runStages_physicalSource P F orig ho b hb (2*H) _ cfg.1 cfg.2.1 hcalc _ r hr]
    unfold BlockFlow.MaxFlow.Input.finiteThreshold BlockFlow.MaxFlow.Input.finiteFromSetup
    simp only [Method.link_bind,run_map,run_bind,run_link_pure,FiniteMeter.prepend]
    rfl
  · unfold Search.threshold shared
    rw [hpub]
    dsimp only
    rw [show ((Setup.sourceInput P b H F).1,F)=Setup.sourceInput P b H F from rfl,hs]
    rfl

end BlockFlow.Impl.Finite.Outer.StageWords.Controller
