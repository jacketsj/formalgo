import BlockFlow.Impl.Finite.StageWords.Controller.ThresholdReplay
import BlockFlow.Impl.Finite.StageWords.Controller.SearchLoop
import BlockFlow.Impl.Finite.OuterSearchWork
import MachineKit.Growth

/-! Full search replay on the actual arithmetic cache bounds.
Every threshold is within the public capacity sum even if a
previous numerical answer was inaccurate. Both the search
live-state cap and the source replay use the actual tape budget. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller
open Engine Engine.Library Formalgo.Lib.IR BlockFlow.Gen BinaryReplay BlockFlow.Gen.BinaryRounding
open BlockFlow.MaxFlow.Input BlockFlow.Ipm.Driver BlockFlow.Impl.Finite MachineKit.Control

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace SearchLoop
variable (P : BlockFlow.MaxFlow.Input)

def source (shared : Search.Shared) (C : ℕ) (s : BlockFlow.MaxFlow.Input.Cache P.m) (i t : ℕ) : State :=
  (shared,Search.sourceCache P s,i,t,C)

-- Sketch: The source capacity total occupies its own stored
-- scalar field in the shared frame, and the tape has its actual
-- length tag. Both are bounded by the shared input metric.
theorem sourceMetric (cfg : Config) (xs : List ℕ) (C : ℕ)
    (s : BlockFlow.MaxFlow.Input.Cache P.m) (hs : P.CacheBounds s) (i t : ℕ)
    (hi : i ≤ xs.length) (ht : t ≤ 2)
    (hw : inputMetric (Search.sourceCache P s).2.2 ≤ max C 1) :
    let shared := (cfg,Search.sourcePublic P cfg.2.1,xs)
    inputMetric (source P shared C s i t) ≤ searchCap C (metricBase cfg (inputMetric shared)) := by
  dsimp only
  let shared : Search.Shared := (cfg,Search.sourcePublic P cfg.2.1,xs)
  let M := inputMetric shared
  have htotal : inputMetric P.capSum ≤ M := by
    have hpath : Growth.MetricPath (fun x : Search.Shared=>x.2.1.2.2.2.2.1) := inferInstance
    exact hpath.le shared
  have hxs : inputMetric xs ≤ M := by
    have hpath : Growth.MetricPath (fun x : Search.Shared=>x.2.2) := inferInstance
    exact hpath.le shared
  have hlen : xs.length ≤ inputMetric xs := le_inputMetric xs (by change xs.length∈xs.length::_; simp)
  have hlo : inputMetric s.lo ≤ M := by
    rw [WordMetric.metric_nat] at htotal ⊢
    have h₁ := hs.1
    have h₂ := hs.2
    omega
  have hhi : inputMetric s.hi ≤ M := by
    rw [WordMetric.metric_nat] at htotal ⊢
    have h₂ := hs.2
    omega
  have hij : inputMetric i ≤ M+1 := by rw [WordMetric.metric_nat]; omega
  have htag : inputMetric t ≤ 2 := by rw [WordMetric.metric_nat]; omega
  have hC : inputMetric C ≤ C+1 := by rw [WordMetric.metric_nat]; omega
  let f := (Search.sourceCache P s).2.2
  change inputMetric f ≤ max C 1 at hw
  have hp := WordMetric.metric_pair_le s.hi f
  have hcache := WordMetric.metric_pair_le s.lo (s.hi,f)
  have htc := WordMetric.metric_pair_le t C
  have hic := WordMetric.metric_pair_le i (t,C)
  have hc := WordMetric.metric_pair_le (Search.sourceCache P s) (i,t,C)
  have ha := WordMetric.metric_pair_le shared (Search.sourceCache P s,i,t,C)
  change inputMetric (Search.sourceCache P s) ≤ inputMetric s.lo+inputMetric (s.hi,f) at hcache
  unfold source searchCap metricBase
  change inputMetric (shared,Search.sourceCache P s,i,t,C) ≤ 8*(C+8*(cfg.2.2+M+1)+1)
  omega

-- Sketch: The projected interval midpoint is exactly the source
-- cache's upper integer midpoint.
theorem source_mid (s : BlockFlow.MaxFlow.Input.Cache P.m) : Search.mid (Search.sourceCache P s)=s.mid := rfl

variable (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (cap : Vector ℕ P.m) (hc : vectorFn cap=P.cap) (hcap : ∀ e,0<P.cap e)
    (call : ConfiguredRefine) (cfg : Config) (hg : 240 ≤ cfg.2.1)
    (hcall : RealizesThresholds P call cfg)
    (hC : 2^(outerCapBits cfg.1 (scaleBits P.decisionScale) cfg.2.1) ≤ cfg.2.2)
    (D d : ℕ) (hmetric : StepMetric call D d) (xs : List ℕ)

noncomputable def sourceShared := (cfg,Search.sourcePublic P cfg.2.1,xs)
noncomputable def sourceBase := metricBase cfg (inputMetric (sourceShared P cfg xs))
noncomputable def sourceStageCap := stageCap D d (sourceBase P cfg xs)
noncomputable def sourceSearchCap := searchCap (sourceStageCap P cfg D d xs) (sourceBase P cfg xs)

include ho hc hcap hg hcall hC hmetric

/-- The complete search guard is transparent on every actual
threshold trajectory under the public original digit budget. -/
-- Sketch: Check a current query's exact physical reply and its
-- checked witness metric, apply the arithmetic cache invariant,
-- and use the decreased tape and search rank for the next state.
theorem physicalFits (k : ℕ) (s : BlockFlow.MaxFlow.Input.Cache P.m) (hs : P.CacheBounds s)
    (i : ℕ) (htape : i+k*thresholdBits P cfg.1 ≤ xs.length)
    (hw : inputMetric (Search.sourceCache P s).2.2 ≤ max (sourceStageCap P cfg D d xs) 1) :
    Fits call (ThresholdLoop.output call) (sourceSearchCap P cfg D d xs) k (source P (sourceShared P cfg xs) (sourceStageCap P cfg D d xs) s i 0) := by
  induction k generalizing s i with
  | zero => trivial
  | succ k ih =>
    have hi : i ≤ xs.length := by omega
    let x := source P (sourceShared P cfg xs) (sourceStageCap P cfg D d xs) s i 0
    by_cases hh : s.lo<s.hi
    · have hactive : active x := hh
      have hF := P.cache_mid_le s hs hh
      have ht : i+thresholdBits P cfg.1 ≤ xs.length := by rw [Nat.succ_mul] at htape; omega
      obtain ⟨hanswer,hmetric',hexact⟩ := thresholdPhysicalReplay P orig ho cap hc hcap call cfg hg hcall hC D d hmetric xs s.mid i hF ht
      have hbudget := threshold_within P orig ho cap hc cfg hg s.mid hF
      have hcount := (run_count xs _ i _ hbudget).2
      change (BinaryReplay.run xs ((P.finiteThreshold orig cap s.mid cfg.2.1 (P.physicalProvider cfg.1 cfg.2.1)).link drawRandom) i).2 ≤ _ at hcount
      rw [run_map] at hanswer
      generalize hr : BinaryReplay.run xs ((P.finiteThreshold orig cap s.mid cfg.2.1 (P.physicalProvider cfg.1 cfg.2.1)).link drawRandom) i=z at hanswer hcount
      rcases z with ⟨z,j⟩
      have hremain : j+k*thresholdBits P cfg.1 ≤ xs.length := by rw [Nat.succ_mul] at htape; omega
      have hj : j ≤ xs.length := by omega
      change inputMetric (step (ThresholdLoop.output call) x) ≤ (sourceSearchCap P cfg D d xs) ∧
        (active x → ThresholdLoop.output call (request x)=Search.threshold call (SearchLoop.shared x) (index x) (Search.mid (cache x))) ∧ _
      unfold step
      rw [if_pos hactive]
      have hreq : request x=((sourceShared P cfg xs),i,s.mid,(sourceStageCap P cfg D d xs)) := rfl
      change ThresholdLoop.output call (sourceShared P cfg xs,i,s.mid,sourceStageCap P cfg D d xs)=answerWords P (z.value,j) at hanswer
      change inputMetric (ThresholdLoop.output call (sourceShared P cfg xs,i,s.mid,sourceStageCap P cfg D d xs)).2.1 ≤ max (sourceStageCap P cfg D d xs) 1 at hmetric'
      change ThresholdLoop.output call (sourceShared P cfg xs,i,s.mid,sourceStageCap P cfg D d xs)=Search.threshold call (sourceShared P cfg xs) i s.mid at hexact
      rw [hreq,hanswer]
      rw [hanswer] at hmetric' hexact
      refine ⟨?_,fun _=>hexact,?_⟩
      cases hv : z.value with
      | none =>
        have he : record x (answerWords P (z.value,j))=source P (sourceShared P cfg xs) (sourceStageCap P cfg D d xs) s j 2 := by simp [hv,answerWords,record,source,x,cache,SearchLoop.shared,index,tag,SearchLoop.cap]
        rw [hv] at he
        rw [he]
        exact sourceMetric P cfg xs (sourceStageCap P cfg D d xs) s hs j 2 hj (by decide) hw
      | some a =>
        cases a with
        | none =>
          let s' := {s with hi:=s.mid-1}
          have hs' : P.CacheBounds s' := P.record_cacheBounds s hs hh (some none)
          have he : record x (answerWords P (z.value,j))=source P (sourceShared P cfg xs) (sourceStageCap P cfg D d xs) s' j 0 := by simp [hv,answerWords,record,source,x,cache,SearchLoop.shared,index,tag,SearchLoop.cap,s',source_mid,Search.sourceCache] <;> rfl
          rw [hv] at he
          rw [he]
          exact sourceMetric P cfg xs (sourceStageCap P cfg D d xs) s' hs' j 0 hj (by decide) hw
        | some f =>
          let s' : BlockFlow.MaxFlow.Input.Cache P.m := ⟨s.mid,s.hi,f⟩
          have hs' : P.CacheBounds s' := P.record_cacheBounds s hs hh (some (some f))
          have hw' : inputMetric (Search.sourceCache P s').2.2 ≤ max (sourceStageCap P cfg D d xs) 1 := by simpa [hv,answerWords,Search.sourceCache,s'] using hmetric'
          have he : record x (answerWords P (z.value,j))=source P (sourceShared P cfg xs) (sourceStageCap P cfg D d xs) s' j 0 := by simp [hv,answerWords,record,source,x,cache,SearchLoop.shared,index,tag,SearchLoop.cap,s',source_mid,Search.sourceCache] <;> rfl
          rw [hv] at he
          rw [he]
          exact sourceMetric P cfg xs (sourceStageCap P cfg D d xs) s' hs' j 0 hj (by decide) hw'
      intro hz
      cases hv : z.value with
      | none => simp [hv,answerWords,record,tag] at hz
      | some a =>
        cases a with
        | none =>
          let s' := {s with hi:=s.mid-1}
          have hs' : P.CacheBounds s' := P.record_cacheBounds s hs hh (some none)
          have he : record x (answerWords P (z.value,j))=source P (sourceShared P cfg xs) (sourceStageCap P cfg D d xs) s' j 0 := by simp [hv,answerWords,record,source,x,cache,SearchLoop.shared,index,tag,SearchLoop.cap,s',source_mid,Search.sourceCache] <;> rfl
          rw [hv] at he
          rw [he]
          exact ih s' hs' j hremain hw
        | some f =>
          let s' : BlockFlow.MaxFlow.Input.Cache P.m := ⟨s.mid,s.hi,f⟩
          have hs' : P.CacheBounds s' := P.record_cacheBounds s hs hh (some (some f))
          have hw' : inputMetric (Search.sourceCache P s').2.2 ≤ max (sourceStageCap P cfg D d xs) 1 := by simpa [hv,answerWords,Search.sourceCache,s'] using hmetric'
          have he : record x (answerWords P (z.value,j))=source P (sourceShared P cfg xs) (sourceStageCap P cfg D d xs) s' j 0 := by simp [hv,answerWords,record,source,x,cache,SearchLoop.shared,index,tag,SearchLoop.cap,s',source_mid,Search.sourceCache] <;> rfl
          rw [hv] at he
          rw [he]
          exact ih s' hs' j hremain hw'
    · have hactive : ¬active x := hh
      change inputMetric (step (ThresholdLoop.output call) x) ≤ (sourceSearchCap P cfg D d xs) ∧ _ ∧ _
      rw [step,if_neg hactive]
      refine ⟨sourceMetric P cfg xs (sourceStageCap P cfg D d xs) s hs i 1 hi (by decide) hw,fun h=>(hactive h).elim,?_⟩
      intro ht
      simp [done,tag] at ht

omit ho hc hcap hg hcall hC hmetric in
@[local simp] private theorem run_link_pure {A : Type} (v : A) (xs : List ℕ) (i : ℕ) :
    BinaryReplay.run xs ((pure v : Method FiniteRandomRet A).link drawRandom) i = (v,i) := rfl

omit ho hc hcap hg hcall hC hmetric in
private theorem link_map' {A B : Type} (f : A → B) (p : Method FiniteRandomRet A) :
    (f <$> p).link drawRandom=f <$> p.link drawRandom := by
  simp only [← bind_pure_comp,Method.link_bind]
  rfl

/-- Exact unguarded ranked search replay, restricted to the
physical source's arithmetic cache and sufficient digit budget. -/
-- Sketch: Induct on the actual search rank. Both continuing
-- threshold replies preserve cache bounds and consume at most
-- the independent public threshold bit allowance.
theorem runSearch_physicalSource (k : ℕ) (s : BlockFlow.MaxFlow.Input.Cache P.m)
    (hs : P.CacheBounds s) (i : ℕ) (htape : i+k*thresholdBits P cfg.1 ≤ xs.length) :
    Search.runSearch call (sourceShared P cfg xs) k (Search.sourceCache P s) i =
      Search.proposalWords P (BinaryReplay.run xs ((fun z : FiniteMeter _=>z.value) <$>
        ((meterLoop (P.finiteSearchStep orig cap cfg.2.1 (P.physicalProvider cfg.1 cfg.2.1)) none k s).link drawRandom)) i) := by
  induction k generalizing s i with
  | zero => rfl
  | succ k ih =>
    by_cases hh : s.lo<s.hi
    · have hF := P.cache_mid_le s hs hh
      have ht : i+thresholdBits P cfg.1 ≤ xs.length := by rw [Nat.succ_mul] at htape; omega
      have hreplay := thresholdPhysicalReplay P orig ho cap hc hcap call cfg hg hcall hC D d hmetric xs s.mid i hF ht
      have hr := hreplay.2.2.symm.trans hreplay.1
      change Search.threshold call (sourceShared P cfg xs) i s.mid=_ at hr
      have hbudget := threshold_within P orig ho cap hc cfg hg s.mid hF
      have hcount := (run_count xs _ i _ hbudget).2
      have h : (Search.sourceCache P s).1<(Search.sourceCache P s).2.1 := hh
      rw [Search.runSearch,if_pos h]
      simp only [Search.mid,Search.sourceCache,BlockFlow.MaxFlow.Input.Cache.mid]
      change (let F := s.mid; let z := Search.threshold call (sourceShared P cfg xs) i F;
          if z.1=2 then Search.runSearch call (sourceShared P cfg xs) k
            (s.lo,F-1,List.ofFn (fun e : Fin P.m => s.flow[e.val])) z.2.2
          else if z.1=3 then Search.runSearch call (sourceShared P cfg xs) k
            (F,s.hi,z.2.1) z.2.2 else (0,0,[],z.2.2))=_
      dsimp only
      rw [hr]
      simp only [meterLoop,finiteSearchStep,if_pos hh,Method.link_bind,run_map,run_bind,run_link_pure,
        FiniteMeter.prepend,FiniteMeter.map]
      generalize hz : BinaryReplay.run xs ((P.finiteThreshold orig cap s.mid cfg.2.1 (P.physicalProvider cfg.1 cfg.2.1)).link drawRandom) i = z at hcount ⊢
      rcases z with ⟨z,j⟩
      have hremain : j+k*thresholdBits P cfg.1 ≤ xs.length := by rw [Nat.succ_mul] at htape; omega
      cases hz' : z.value with
      | none => simp [answerWords,hz',BlockFlow.MaxFlow.Input.record,Search.proposalWords,run_link_pure]
      | some z' =>
        cases z' with
        | none =>
          simp only [answerWords,hz',if_true,BlockFlow.MaxFlow.Input.record]
          have hs' : P.CacheBounds {s with hi:=s.mid-1} := P.record_cacheBounds s hs hh (some none)
          have hh := ih {s with hi:=s.mid-1} hs' j hremain
          unfold Search.sourceCache at hh
          rw [hh]
          simp [Search.sourceCache,Method.link_bind,link_map',run_map,run_bind,run_link_pure,FiniteMeter.prepend]
        | some f =>
          simp only [answerWords,hz',show ¬(3:ℕ)=2 by decide,if_false,if_true,BlockFlow.MaxFlow.Input.record]
          have hs' : P.CacheBounds ⟨s.mid,s.hi,f⟩ := P.record_cacheBounds s hs hh (some (some f))
          have hh := ih ⟨s.mid,s.hi,f⟩ hs' j hremain
          unfold Search.sourceCache at hh
          rw [hh]
          simp [Search.sourceCache,Method.link_bind,link_map',run_map,run_bind,run_link_pure,FiniteMeter.prepend]
    · have h : ¬(Search.sourceCache P s).1<(Search.sourceCache P s).2.1 := hh
      rw [Search.runSearch,if_neg h]
      simp [Search.sourceCache,meterLoop,finiteSearchStep,hh,Method.link_bind,run_map,run_bind,run_link_pure,
        Search.proposalWords]

end SearchLoop
end BlockFlow.Impl.Finite.Outer.StageWords.Controller
