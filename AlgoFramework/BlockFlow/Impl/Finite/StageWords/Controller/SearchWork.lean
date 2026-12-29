import BlockFlow.Impl.Finite.StageWords.Controller.SearchRegion
import BlockFlow.Impl.Finite.StageWords.Controller.SearchReplay
import BlockFlow.Impl.Finite.StageWords.Controller.SourceSpan
import MachineKit.VerifiedRegionWork

/-! Physical search time is the sum of the actual accepted
threshold calls and linear scans of the shared graph, tape
and retained flow witness. The storage cap itself is a scalar
and does not enter the structural price. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.SearchLoop
open Engine Engine.Library Formalgo MachineKit.Control Formalgo.Lib.IR BlockFlow.Gen BinaryReplay
open BlockFlow.MaxFlow.Input BlockFlow.Gen.BinaryRounding BlockFlow.Impl.Finite

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

noncomputable def bodyRegion (call : ThresholdCall) (p : VerifiedRegion call) :
    VerifiedRegion (GuardedCountdown.next (step call)) :=
  GuardedCountdown.verifiedBody (step call) (stepRegion call p) copyRegion measureRegion chooseRegion
noncomputable def bodyPrice (call : ThresholdCall) (p : VerifiedRegion call) (x : Frame) :=
  (bodyRegion call p).plan.cost x

-- Sketch: The owned path copies its old state, computes one
-- actual threshold reply and scans the constructed new state.
-- The allowance therefore refers to the observed branch only.
theorem bodyPrice_eq (call : ThresholdCall) (p : VerifiedRegion call) (x : Frame) :
    bodyPrice call p x=ClonePlan.work x.2+
      (if active x.2 then ClonePlan.work x.2.1+p.plan.cost (request x.2)+2 else 1)+
      RawMetricPlan.work (step call x.2)+3 := by
  simp only [bodyPrice,bodyRegion,GuardedCountdown.verifiedBody,VerifiedRegion.congr_cost,
    VerifiedRegion.thenDo_cost,copyRegion,stepRegion,measureRegion,chooseRegion,trialRegion,
    trialPrepRegion,trialFinish,doneRegion,VerifiedRegion.action_cost,VerifiedRegion.ofBound_cost,
    VerifiedRegion.first_cost,VerifiedRegion.branch_cost,copyFee,trialFee]
  split <;> omega

variable (P : BlockFlow.MaxFlow.Input)

@[local simp] private theorem span_pair {A B : Type} [Layout A] [Layout B]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] (a : A) (b : B) : span (a,b)=span a+span b := List.length_append
@[local simp] private theorem span_nat (x : ℕ) : span x=1 := rfl
@[local simp] private theorem span_natlist (xs : List ℕ) : span xs=xs.length+1 := by
  change (Formalgo.Code.encode (Value:=ℕ) xs).length=_
  rw [show Formalgo.Code.encode (Value:=ℕ) xs=xs.length::(rows xs).2 from rfl,List.length_cons,length_payload]
  change 1*xs.length+1=xs.length+1
  omega

def searchSpan (xs : List ℕ) := 19+4*P.m+xs.length

-- Sketch: The cache adds two scalar bounds and a list of P.m
-- integral coordinates, followed by the three scalar controls.
theorem sourceSpan (cfg : Config) (xs : List ℕ) (C : ℕ)
    (s : BlockFlow.MaxFlow.Input.Cache P.m) (i t : ℕ) :
    span (source P (sourceShared P cfg xs) C s i t)=searchSpan P xs := by
  have h := sharedSpan P cfg xs
  unfold source searchSpan
  rw [span_pair]
  change span (cfg,Search.sourcePublic P cfg.2.1,xs)+_=_
  rw [h]
  simp only [Search.sourceCache,span_pair,span_nat,span_natlist,List.length_ofFn]
  omega

variable (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (cap : Vector ℕ P.m) (hc : vectorFn cap=P.cap) (hcap : ∀ e,0<P.cap e)
    (call : ConfiguredRefine) (cfg : Config) (hg : 240≤ cfg.2.1)
    (hcall : RealizesThresholds P call cfg)
    (hC : 2^(outerCapBits cfg.1 (scaleBits P.decisionScale) cfg.2.1)≤ cfg.2.2)
    (D d : ℕ) (hmetric : StepMetric call D d) (xs : List ℕ)
    (p : VerifiedRegion (ThresholdLoop.output call))
    (B : ℕ) (hthreshold : ∀ F, F≤ P.capSum → ∀ i, i+thresholdBits P cfg.1≤ xs.length →
      p.plan.cost (sourceShared P cfg xs,i,F,sourceStageCap P cfg D d xs)≤ B)

def pathFee (xs : List ℕ) (B : ℕ) := B+20*searchSpan P xs+8

include ho hc hcap hg hcall hC hmetric hthreshold in
/-- Uniform physical work along actually reached search states.
The sole subcall allowance is for a threshold within the capacity
sum and with its full remaining digit budget. -/
-- Sketch: The actual replay gives the next integral cache,
-- including the exact witness length and consumed digit offset.
-- The countdown guard passes by physicalFits. Continuing states
-- use the smaller rank, and all terminal states stop immediately.
theorem charge_physical (k : ℕ) (s : BlockFlow.MaxFlow.Input.Cache P.m) (hs : P.CacheBounds s)
    (i : ℕ) (htape : i+k*thresholdBits P cfg.1≤ xs.length)
    (hw : inputMetric (Search.sourceCache P s).2.2≤ max (sourceStageCap P cfg D d xs) 1) :
    let x := source P (sourceShared P cfg xs) (sourceStageCap P cfg D d xs) s i 0
    Countdown.charge (GuardedCountdown.flag tag) (GuardedCountdown.next (step (ThresholdLoop.output call)))
      (bodyPrice (ThresholdLoop.output call) p) k ((k,sourceSearchCap P cfg D d xs,0),x)≤
      k*pathFee P xs B+1 := by
  dsimp only
  induction k generalizing s i with
  | zero => simp [Countdown.charge]
  | succ k ih =>
    let x := source P (sourceShared P cfg xs) (sourceStageCap P cfg D d xs) s i 0
    let C := sourceSearchCap P cfg D d xs
    let z : Frame := ((k+1,C,0),x)
    let y := step (ThresholdLoop.output call) x
    have hf := physicalFits P orig ho cap hc hcap call cfg hg hcall hC D d hmetric xs (k+1) s hs i htape hw
    have hfit : GuardedCountdown.accepted (step (ThresholdLoop.output call)) z := hf.1
    have hn : GuardedCountdown.next (step (ThresholdLoop.output call)) z=((k,C,0),y) := by
      unfold GuardedCountdown.next
      rw [if_pos hfit]
      rfl
    have hx := StructuralWordWork.Bounded.clone x
    have hxs := StructuralWordWork.Bounded.clone x.1
    change ClonePlan.work x+1≤8*span x at hx
    rw [sourceSpan P] at hx
    change ClonePlan.work (sourceShared P cfg xs)+1≤8*span (cfg,Search.sourcePublic P cfg.2.1,xs) at hxs
    rw [sharedSpan P] at hxs
    have hfinish (hspan : span y≤ searchSpan P xs)
        (hprice : (if active x then p.plan.cost (request x) else 0)≤ B) :
        bodyPrice (ThresholdLoop.output call) p z+2≤ pathFee P xs B := by
      have hy := StructuralWordWork.Bounded.scan y
      have hy' := hy.trans (Nat.mul_le_mul_left 4 hspan)
      rw [bodyPrice_eq]
      change ClonePlan.work x+(if active x then ClonePlan.work x.1+p.plan.cost (request x)+2 else 1)+RawMetricPlan.work y+3+2≤ _
      change ClonePlan.work x.1+1 ≤ 8*(13+3*P.m+xs.length) at hxs
      unfold pathFee
      unfold searchSpan at hx hy' ⊢
      by_cases h : active x
      · simp only [if_pos h] at hprice ⊢
        omega
      · simp only [if_neg h] at hprice ⊢
        omega
    change Countdown.charge (GuardedCountdown.flag tag) (GuardedCountdown.next (step (ThresholdLoop.output call)))
      (bodyPrice (ThresholdLoop.output call) p) (k+1) z≤ _
    rw [Countdown.charge,if_pos (show GuardedCountdown.flag tag z=0 from rfl),hn,Nat.succ_mul]
    by_cases hh : s.lo<s.hi
    · have ha : active x := hh
      have hF := P.cache_mid_le s hs hh
      have ht : i+thresholdBits P cfg.1≤ xs.length := by rw [Nat.succ_mul] at htape; omega
      have hprice : (if active x then p.plan.cost (request x) else 0)≤ B := by
        rw [if_pos ha]
        exact hthreshold s.mid hF i ht
      obtain ⟨hanswer,hmetric',_⟩ := thresholdPhysicalReplay P orig ho cap hc hcap call cfg hg hcall hC D d hmetric xs s.mid i hF ht
      have hbudget := threshold_within P orig ho cap hc cfg hg s.mid hF
      have hcount := (run_count xs _ i _ hbudget).2
      change (BinaryReplay.run xs ((P.finiteThreshold orig cap s.mid cfg.2.1 (P.physicalProvider cfg.1 cfg.2.1)).link drawRandom) i).2≤ _ at hcount
      rw [run_map] at hanswer
      generalize hr : BinaryReplay.run xs ((P.finiteThreshold orig cap s.mid cfg.2.1 (P.physicalProvider cfg.1 cfg.2.1)).link drawRandom) i=w at hanswer hcount
      rcases w with ⟨w,j⟩
      have hremain : j+k*thresholdBits P cfg.1≤ xs.length := by rw [Nat.succ_mul] at htape; omega
      change ThresholdLoop.output call (request x)=answerWords P (w.value,j) at hanswer
      change inputMetric (ThresholdLoop.output call (request x)).2.1≤ max (sourceStageCap P cfg D d xs) 1 at hmetric'
      rw [hanswer] at hmetric'
      have hy : y=record x (answerWords P (w.value,j)) := by unfold y step; rw [if_pos ha,hanswer]
      cases hv : w.value with
      | none =>
        have he : y=source P (sourceShared P cfg xs) (sourceStageCap P cfg D d xs) s j 2 := by
          rw [hy,hv]; simp [answerWords,record,source,x,cache,SearchLoop.shared,index,tag,SearchLoop.cap]
        have hspan : span y≤ searchSpan P xs := by rw [he,sourceSpan P]
        have hp := hfinish hspan hprice
        have hz : GuardedCountdown.flag tag ((k,C,0),y)≠0 := by rw [he]; simp [GuardedCountdown.flag,GuardedCountdown.aborted,tag,source]
        have hstop : Countdown.charge (GuardedCountdown.flag tag) (GuardedCountdown.next (step (ThresholdLoop.output call)))
            (bodyPrice (ThresholdLoop.output call) p) k ((k,C,0),y)=1 := by cases k <;> simp [Countdown.charge,hz]
        rw [hstop]
        omega
      | some o =>
        cases o with
        | none =>
          let s' := {s with hi:=s.mid-1}
          have hs' := P.record_cacheBounds s hs hh (some none)
          have he : y=source P (sourceShared P cfg xs) (sourceStageCap P cfg D d xs) s' j 0 := by
            rw [hy,hv]; simp [answerWords,record,source,x,cache,SearchLoop.shared,index,tag,SearchLoop.cap,s',source_mid,Search.sourceCache] <;> rfl
          have hspan : span y≤ searchSpan P xs := by rw [he,sourceSpan P]
          have hp := hfinish hspan hprice
          have rest := ih s' hs' j hremain hw
          rw [he]
          change Countdown.charge (GuardedCountdown.flag tag) (GuardedCountdown.next (step (ThresholdLoop.output call)))
            (bodyPrice (ThresholdLoop.output call) p) k ((k,C,0),source P (sourceShared P cfg xs) (sourceStageCap P cfg D d xs) s' j 0) ≤ k*pathFee P xs B+1 at rest
          omega
        | some f =>
          let s' : BlockFlow.MaxFlow.Input.Cache P.m := ⟨s.mid,s.hi,f⟩
          have hs' := P.record_cacheBounds s hs hh (some (some f))
          have hw' : inputMetric (Search.sourceCache P s').2.2≤ max (sourceStageCap P cfg D d xs) 1 := by
            simpa [hv,answerWords,Search.sourceCache,s'] using hmetric'
          have he : y=source P (sourceShared P cfg xs) (sourceStageCap P cfg D d xs) s' j 0 := by
            rw [hy,hv]; simp [answerWords,record,source,x,cache,SearchLoop.shared,index,tag,SearchLoop.cap,s',source_mid,Search.sourceCache] <;> rfl
          have hspan : span y≤ searchSpan P xs := by rw [he,sourceSpan P]
          have hp := hfinish hspan hprice
          have rest := ih s' hs' j hremain hw'
          rw [he]
          change Countdown.charge (GuardedCountdown.flag tag) (GuardedCountdown.next (step (ThresholdLoop.output call)))
            (bodyPrice (ThresholdLoop.output call) p) k ((k,C,0),source P (sourceShared P cfg xs) (sourceStageCap P cfg D d xs) s' j 0) ≤ k*pathFee P xs B+1 at rest
          omega
    · have ha : ¬active x := hh
      have he : y=source P (sourceShared P cfg xs) (sourceStageCap P cfg D d xs) s i 1 := by
        unfold y step; rw [if_neg ha]; rfl
      have hspan : span y≤ searchSpan P xs := by rw [he,sourceSpan P]
      have hp := hfinish hspan (by simp [ha])
      have hz : GuardedCountdown.flag tag ((k,C,0),y)≠0 := by rw [he]; simp [GuardedCountdown.flag,GuardedCountdown.aborted,tag,source]
      have hstop : Countdown.charge (GuardedCountdown.flag tag) (GuardedCountdown.next (step (ThresholdLoop.output call)))
          (bodyPrice (ThresholdLoop.output call) p) k ((k,C,0),y)=1 := by cases k <;> simp [Countdown.charge,hz]
      rw [hstop]
      omega

include ho hc hcap hg hcall hC hmetric hthreshold in
/-- The physical search including initial state assembly and
final witness projection. All internal loops are charged. -/
theorem region_physical (k : ℕ) (s : BlockFlow.MaxFlow.Input.Cache P.m) (hs : P.CacheBounds s)
    (i : ℕ) (htape : i+k*thresholdBits P cfg.1≤ xs.length)
    (hw : inputMetric (Search.sourceCache P s).2.2≤ max (sourceStageCap P cfg D d xs) 1) :
    (region (ThresholdLoop.output call) p).plan.cost
      ((k,sourceStageCap P cfg D d xs,sourceSearchCap P cfg D d xs),sourceShared P cfg xs,Search.sourceCache P s,i)≤
      k*pathFee P xs B+6 := by
  have h := charge_physical P orig ho cap hc hcap call cfg hg hcall hC D d hmetric xs p B hthreshold k s hs i htape hw
  change 1+Countdown.charge (GuardedCountdown.flag tag) (GuardedCountdown.next (step (ThresholdLoop.output call)))
    (bodyPrice (ThresholdLoop.output call) p) k ((k,sourceSearchCap P cfg D d xs,0),source P (sourceShared P cfg xs) (sourceStageCap P cfg D d xs) s i 0)+4≤ _
  omega

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.SearchLoop
