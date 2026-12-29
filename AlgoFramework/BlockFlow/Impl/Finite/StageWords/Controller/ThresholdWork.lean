import BlockFlow.Impl.Finite.StageWords.Controller.ThresholdRegion
import BlockFlow.Impl.Finite.StageWords.Controller.StageWork
import BlockFlow.Impl.Finite.StageWords.Controller.SearchReplay

/-! The physical threshold allocates only the reduced graph
and initial point. Its stage loop is charged independently
of the public live-state reserve and immutable tape. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller
open Engine Engine.Library Engine.FixedGrid Formalgo Formalgo.Lib.IR MachineKit.Control Layout BlockFlow.Gen
open BlockFlow.MaxFlow.Input BlockFlow.Gen.BinaryRounding BlockFlow.Impl.Finite
open BlockFlow.Ipm.Driver

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

namespace Setup
-- Sketch: The four region allowances are exactly the terms
-- of the existing setup work formula, at the actual seed.
theorem region_cost (x : Input) : region.plan.cost x=work x := by
  simp only [region,VerifiedRegion.thenDo_cost,VerifiedRegion.ofBound_cost,staticRegion,seedRegion,
    copyRegion,completeRegion,staticFee,seedFee,copyFee,completeFee,work]
  change (ClonePlan.work x+1+Static.work (staticInput x))+(1+SeedFlow.work (seedInput x))+
    (ClonePlan.work (SeedFlow.output (seedInput x),env x,Setup.H x)+1)+(1+Seed.work (pointInput x)+1)=_
  omega

@[local simp] private theorem span_pair {A B : Type} [Code A ℕ] [Code B ℕ] (a : A) (b : B) :
    span (a,b)=span a+span b := List.length_append
@[local simp] private theorem span_nat (x : ℕ) : span x=1 := rfl
@[local simp] private theorem span_list {A : Type} [Code A ℕ] [Layout A] [Flat A] (xs : List A) :
    span xs=width (A:=A)*xs.length+1 := by
  change (Code.encode (Value:=ℕ) xs).length=_
  rw [show Code.encode (Value:=ℕ) xs=xs.length::(rows xs).2 from rfl,List.length_cons,length_payload]
@[local simp] private theorem natWidth : width (A:=ℕ)=1 := rfl
@[local simp] private theorem pairWidth : width (A:=ℕ × ℕ)=2 := rfl
@[local simp] private theorem edgeWidth : width (A:=ℕ × ℕ × ℕ)=3 := rfl

variable (P : BlockFlow.MaxFlow.Input)

-- Sketch: The raw static frame has precisely the endpoint,
-- demand and three signed edge arrays. The retained seed adds
-- one signed flow array and two scalar words.
theorem source_seedSpan (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (cap : Vector ℕ P.m) (hc : vectorFn cap=P.cap)
    (b : P.Setup) (H F : ℕ) (hb : Setup.Rep P F b) :
    span (SeedFlow.output (seedInput (sourceInput P b H F)),env (sourceInput P b H F),H) =
      15+2*P.n+10*P.redEdges := by
  rw [env_source P b H F hb]
  have h := SeedFlow.source_seed (P:=P) orig ho cap hc F
  change (SeedFlow.output (seedInput (sourceInput P b H F))).1=_ at h
  rw [show SeedFlow.output (seedInput (sourceInput P b H F))=
    ((SeedFlow.output (seedInput (sourceInput P b H F))).1,(SeedFlow.output (seedInput (sourceInput P b H F))).2) from rfl,h]
  unfold Boundary.sourceEnv ArcRowsWords.sourceInput NaturalIncidence.Endpoint.finiteInput
  simp only [span_pair,span_nat,span_list,natWidth,pairWidth,List.length_ofFn]
  omega

-- Sketch: All threshold setup passes are linear in the
-- original and reduced graph sizes. The static frame copies
-- are charged on their exact represented word volumes.
theorem source_work (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (cap : Vector ℕ P.m) (hc : vectorFn cap=P.cap)
    (b : P.Setup) (H F : ℕ) (hb : Setup.Rep P F b) :
    work (sourceInput P b H F)≤500*(P.n+P.redEdges+1) := by
  let x := sourceInput P b H F
  have h := StructuralWordWork.Bounded.clone x
  have h' : span x=10+3*P.m := by
    unfold x sourceInput BlockFlow.MaxFlow.Check.graph
    simp only [span_pair,span_nat,span_list,edgeWidth,List.length_ofFn]
    omega
  change ClonePlan.work x+1≤8*span x at h
  rw [h'] at h
  have hf := StructuralWordWork.Bounded.clone (SeedFlow.output (seedInput x),env x,Setup.H x)
  change ClonePlan.work (SeedFlow.output (seedInput x),env x,Setup.H x)+1≤8*span (SeedFlow.output (seedInput x),env x,Setup.H x) at hf
  have hspan := source_seedSpan P orig ho cap hc b H F hb
  change span (SeedFlow.output (seedInput x),env x,Setup.H x)=15+2*P.n+10*P.redEdges at hspan
  rw [hspan] at hf
  have hs : Static.work (staticInput x)=12*P.redEdges+3*P.n+21 := by
    unfold Static.work
    change 12*Static.m (Static.sourceInput P b.ell (2*H) b.data.denom F)+3*Static.n (Static.sourceInput P b.ell (2*H) b.data.denom F)+21=_
    rw [Static.source_m,Static.source_n]
  have hflow : SeedFlow.work (seedInput x)=10*P.m+7*P.n+7*P.redEdges+35 := by
    unfold SeedFlow.work
    change 10*SeedFlow.oldM (SeedFlow.sourceInput P F)+7*SeedFlow.n (SeedFlow.sourceInput P F)+7*SeedFlow.m (SeedFlow.sourceInput P F)+35=_
    rw [SeedFlow.source_oldM,SeedFlow.source_n,SeedFlow.source_m]
  have hp : Seed.work (pointInput x)=3*P.n+21*P.redEdges+17 := by
    unfold Seed.work pointInput Seed.n Seed.m
    change _ = _
    rw [env_source P b H F hb]
    rfl
  have hm : P.m≤ P.redEdges := by unfold BlockFlow.MaxFlow.Input.redEdges; omega
  change work x≤ _
  unfold work
  change ClonePlan.work x+Static.work (staticInput x)+SeedFlow.work (seedInput x)+ClonePlan.work (SeedFlow.output (seedInput x),env x,Setup.H x)+Seed.work (pointInput x)+5≤ _
  rw [hs,hflow,hp]
  omega
end Setup

namespace ThresholdLoop
variable (P : BlockFlow.MaxFlow.Input)
variable (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (cap : Vector ℕ P.m) (hc : vectorFn cap=P.cap) (hcap : ∀ e,0<P.cap e)
    (call : ConfiguredRefine) (p : VerifiedRegion call) (cfg : Config) (hg : 240≤ cfg.2.1)
    (hcall : RealizesThresholds P call cfg)
    (hC : 2^(outerCapBits cfg.1 (scaleBits P.decisionScale) cfg.2.1)≤ cfg.2.2)
    (D d : ℕ) (hmetric : StepMetric call D d) (xs : List ℕ)
variable (B : ℕ) (hstep : ∀ F, F≤ P.capSum → ∀ b, Setup.Rep P F b → ∀ S,
    0<S → S≤2^(cfg.2.1*b.ell) → ∀ c, P.PhysicalCursor cfg.1 b.ell cfg.2.1 c → ∀ i, i≤ xs.length →
      (Controller.region call p).plan.cost (cfg,sourceState P b S c xs i)≤ B)

include ho hc hcap hg hcall hC hmetric hstep in
/-- Actual physical threshold work. This is the generic
allowance passed into the outer search work theorem. -/
-- Sketch: The physical setup exactly encodes the starting
-- cursor, which has its independent width invariant. The
-- ranked path has the full public tape allowance and its
-- local step bound applies to every reached cursor.
theorem region_physical (F i : ℕ) (hF : F≤ P.capSum) (htape : i+thresholdBits P cfg.1≤ xs.length) :
    (region call p).plan.cost (SearchLoop.sourceShared P cfg xs,i,F,SearchLoop.sourceStageCap P cfg D d xs)≤
      (loopLimits (scaleBits P.decisionScale)).fuel*StageLoop.pathFee P xs B+500*(P.n+P.redEdges+1)+10 := by
  let b := (P.setupPlan orig cap F).value
  have hb : Setup.Rep P F b := P.setupPlan_rep orig cap F ho hc
  let H := (powerTwoPlan (cfg.2.1*b.ell-1)).value
  have hH := P.finiteScale_spec F cfg.2.1 b hb hg
  have hpub : Search.sourcePublic P cfg.2.1=(Setup.sourceInput P b H F).1 := by
    unfold Search.sourcePublic Setup.sourceInput
    have hh : H=2^(cfg.2.1*b.ell-1) := powerTwoPlan_value _
    rw [hh,←hb.bits,hb.grid.denom]
  let shared := SearchLoop.sourceShared P cfg xs
  let M := inputMetric shared
  let C := SearchLoop.sourceStageCap P cfg D d xs
  let r := (P.finiteFirstPlan orig cap F H b).value
  have hs := Setup.source_output P orig ho cap hc b H F hb
  have hinput : stageInput (shared,i,F,C)=(((loopLimits b.ell).fuel,C),cfg,sourceState P b (2*H) r xs i) := by
    unfold stageInput shared SearchLoop.sourceShared ThresholdLoop.cap ThresholdLoop.index ThresholdLoop.F
    rw [hpub]
    dsimp only
    rw [show ((Setup.sourceInput P b H F).1,F)=Setup.sourceInput P b H F from rfl,hs]
    rfl
  have hr := P.finiteFirst_physicalCursor F hF hcap orig cap ho hc H hH.1 b hb cfg.1 cfg.2.1 hH.2.1.le
  have hcalc := hcall F hF b hb (2*H) (by omega) hH.2.1.le
  have hcfg := WordMetric.metric_fst_le cfg (Search.sourcePublic P cfg.2.1,xs)
  have hxs := (WordMetric.metric_snd_le (Search.sourcePublic P cfg.2.1) xs).trans
    (WordMetric.metric_snd_le cfg (Search.sourcePublic P cfg.2.1,xs))
  have ht : i+(loopLimits b.ell).fuel*P.checkedProviderBitBill b.ell cfg.1≤ xs.length := by
    simpa only [hb.bits,thresholdBits] using htape
  have hC' : 2^(outerCapBits cfg.1 b.ell cfg.2.1)≤ cfg.2.2 := by simpa only [hb.bits] using hC
  have hstage := StageLoop.region_physical P F hF hcap orig ho b hb (2*H) cfg call p hcalc D d hmetric xs M hcfg hxs hH.2.1.le hC' B
    (hstep F hF b hb (2*H) (by omega) hH.2.1.le) (loopLimits b.ell).fuel r hr i ht
  have hsetup := Setup.source_work P orig ho cap hc b H F hb
  change (region call p).plan.cost (shared,i,F,C)≤ _
  simp only [region,VerifiedRegion.thenDo_cost,setupRegion,prepRegion,assembleRegion,VerifiedRegion.action_cost,VerifiedRegion.first_cost,Setup.region_cost]
  change (1+Setup.work (Search.sourcePublic P cfg.2.1,F)+1)+(StageLoop.region call p).plan.cost (stageInput (shared,i,F,C))≤ _
  rw [hinput,hpub]
  change (1+Setup.work (Setup.sourceInput P b H F)+1)+(StageLoop.region call p).plan.cost
    (((loopLimits b.ell).fuel,C),cfg,sourceState P b (2*H) r xs i)≤ _
  rw [←hb.bits]
  exact Nat.add_le_add (by omega : 1+Setup.work (Setup.sourceInput P b H F)+1≤500*(P.n+P.redEdges+1)+2) hstage |>.trans (by omega)
end ThresholdLoop
end BlockFlow.Impl.Finite.Outer.StageWords.Controller
