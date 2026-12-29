import BlockFlow.Impl.Finite.StageWords.Controller.SetupCorrect
import BlockFlow.Impl.Finite.StageWords.Controller.Action
import BlockFlow.Impl.Finite.StageWords.Controller.Loop
import BlockFlow.Impl.Finite.OuterSearch

/-! Complete raw bounded search using the actual threshold
setup, full physical stage loop and one shared digit tape.
A successful threshold retains its integral witness at the
lower endpoint. A negative threshold shrinks the upper
endpoint. A failed threshold terminates with no proposal. -/

set_option maxHeartbeats 4000000

namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Search
open Engine Engine.Library BlockFlow.Gen BinaryReplay BlockFlow.Gen.BinaryRounding
open BlockFlow.MaxFlow.Input BlockFlow.Ipm.Driver

abbrev Shared := Config × Public.Output × List ℕ
abbrev Cache := ℕ × ℕ × List ℕ
/-- Tag 0 failed, 1 proposal present; value and witness are
returned alongside the exact consumed digit offset. -/
abbrev Result := ℕ × ℕ × List ℕ × ℕ

def threshold (call : ConfiguredRefine) (x : Shared) (i F : ℕ) : Decision :=
  let c := Setup.output (x.2.1,F)
  decision (runStages (fun y => call (x.1,y)) (loopLimits x.2.1.2.1).fuel
    (c,x.2.2,i))

def mid (s : Cache) := (s.1+s.2.1+1)/2

def runSearch (call : ConfiguredRefine) (x : Shared) : ℕ → Cache → ℕ → Result
  | 0,_,i => (0,0,[],i)
  | k+1,s,i =>
    if s.1<s.2.1 then
      let F := mid s
      let z := threshold call x i F
      if z.1=2 then runSearch call x k (s.1,F-1,s.2.2) z.2.2
      else if z.1=3 then runSearch call x k (F,s.2.1,z.2.1) z.2.2
      else (0,0,[],z.2.2)
    else (1,s.1,s.2.2,i)

def output (call : ConfiguredRefine) (cfg : Config) (G : BlockFlow.MaxFlow.Check.Graph)
    (xs : List ℕ) : Result :=
  let p := Public.output (G,cfg.2)
  runSearch call (cfg,p,xs) p.2.2.2.2.2 (0,p.2.2.2.2.1,List.replicate G.2.2.2.length 0) 0

variable (P : BlockFlow.MaxFlow.Input)

noncomputable def sourcePublic (g : ℕ) : Public.Output :=
  let e := scaleBits P.decisionScale
  (BlockFlow.MaxFlow.Check.graph P,e,2^(g*e-1),2^(100*e),P.capSum,queryLimit P.capSum)

def sourceCache (s : BlockFlow.MaxFlow.Input.Cache P.m) : Cache :=
  (s.lo,s.hi,List.ofFn (fun e : Fin P.m => s.flow[e.val]))

def proposalWords : Option (Proposal P.m) × ℕ → Result
  | (none,i) => (0,0,[],i)
  | (some (v,f),i) => (1,v,List.ofFn (fun e : Fin P.m => f[e.val]),i)

@[local simp] private theorem run_link_pure {A : Type} (v : A) (xs : List ℕ) (i : ℕ) :
    run xs ((pure v : Method FiniteRandomRet A).link drawRandom) i = (v,i) := rfl

private theorem link_map' {A B : Type} (f : A → B) (p : Method FiniteRandomRet A) :
    (f <$> p).link drawRandom=f <$> p.link drawRandom := by
  simp only [← bind_pure_comp,Method.link_bind]
  rfl

/-- The actual raw threshold starts from the precise physical
source initialization and consumes exactly the source method's
adaptive bits across the represented bounded stage loop. -/
-- Sketch: The shared scale and denominator agree with the
-- original source setup. Substitute the exact seed cursor and
-- the indexed replay theorem of the full stage loop.
theorem threshold_source (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (cap : Vector ℕ P.m) (hc : vectorFn cap=P.cap)
    (call : ConfiguredRefine) (cfg : Config) (provider : P.FiniteProvider FiniteRandomRet)
    (hcall : RefineCall.Realizes P (fun y => call (cfg,y)) provider) (xs : List ℕ) (i F : ℕ) :
    threshold call (cfg,sourcePublic P cfg.2.1,xs) i F =
      answerWords P (run xs ((fun z : FiniteMeter _ => z.value) <$>
        ((P.finiteThreshold orig cap F cfg.2.1 provider).link drawRandom)) i) := by
  let b := (P.setupPlan orig cap F).value
  have hb : Setup.Rep P F b := P.setupPlan_rep orig cap F ho hc
  let H := (powerTwoPlan (cfg.2.1*b.ell-1)).value
  have hpub : sourcePublic P cfg.2.1= (Setup.sourceInput P b H F).1 := by
    unfold sourcePublic Setup.sourceInput
    have hH : H=2^(cfg.2.1*b.ell-1) := powerTwoPlan_value _
    rw [hH,←hb.bits,hb.grid.denom]
  unfold threshold
  rw [hpub]
  dsimp only
  have hs := Setup.source_output P orig ho cap hc b H F hb
  change decision (runStages (fun y => call (cfg,y)) (loopLimits b.ell).fuel
    (Setup.output (Setup.sourceInput P b H F),xs,i))=_
  rw [hs]
  change decision (runStages (fun y => call (cfg,y)) (loopLimits b.ell).fuel
    (sourceState P b (2*H) (P.finiteFirstPlan orig cap F H b).value xs i))=_
  rw [runStages_source P F orig ho b hb (2*H) _ provider hcall]
  unfold BlockFlow.MaxFlow.Input.finiteThreshold BlockFlow.MaxFlow.Input.finiteFromSetup
  simp only [Method.link_bind,run_map,run_bind,run_link_pure,FiniteMeter.prepend]
  rfl

/-- All raw binary search actions realize the same source
threshold decisions and retained cached witness. -/
-- Sketch: Induct on the public search fuel. Condition each
-- strict interval on its one actual threshold reply and
-- thread the consumed offset. Terminal and failed replies
-- have the same observed result.
theorem runSearch_source (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (cap : Vector ℕ P.m) (hc : vectorFn cap=P.cap)
    (call : ConfiguredRefine) (cfg : Config) (provider : P.FiniteProvider FiniteRandomRet)
    (hcall : RefineCall.Realizes P (fun y => call (cfg,y)) provider) (xs : List ℕ)
    (k : ℕ) (s : BlockFlow.MaxFlow.Input.Cache P.m) (i : ℕ) :
    runSearch call (cfg,sourcePublic P cfg.2.1,xs) k (sourceCache P s) i =
      proposalWords P (run xs ((fun z : FiniteMeter _ => z.value) <$>
        ((meterLoop (P.finiteSearchStep orig cap cfg.2.1 provider) none k s).link drawRandom)) i) := by
  induction k generalizing s i with
  | zero => rfl
  | succ k ih =>
    by_cases hh : s.lo<s.hi
    · have hr := threshold_source P orig ho cap hc call cfg provider hcall xs i s.mid
      have h : (sourceCache P s).1<(sourceCache P s).2.1 := hh
      rw [runSearch,if_pos h]
      simp only [mid,sourceCache,BlockFlow.MaxFlow.Input.Cache.mid]
      change (let F := s.mid; let z := threshold call (cfg,sourcePublic P cfg.2.1,xs) i F;
          if z.1=2 then runSearch call (cfg,sourcePublic P cfg.2.1,xs) k
            (s.lo,F-1,List.ofFn (fun e : Fin P.m => s.flow[e.val])) z.2.2
          else if z.1=3 then runSearch call (cfg,sourcePublic P cfg.2.1,xs) k
            (F,s.hi,z.2.1) z.2.2 else (0,0,[],z.2.2))=_
      dsimp only
      rw [hr]
      simp only [meterLoop,finiteSearchStep,if_pos hh,Method.link_bind,run_map,run_bind,run_link_pure,
        FiniteMeter.prepend,FiniteMeter.map]
      generalize hz : run xs ((P.finiteThreshold orig cap s.mid cfg.2.1 provider).link drawRandom) i = z
      rcases z with ⟨z,j⟩
      cases hz' : z.value with
      | none => simp [answerWords,hz',BlockFlow.MaxFlow.Input.record,proposalWords,run_link_pure]
      | some z' =>
        cases z' with
        | none =>
          simp only [answerWords,hz',if_true,BlockFlow.MaxFlow.Input.record]
          have hh := ih {s with hi:=s.mid-1} j
          unfold sourceCache at hh
          rw [hh]
          simp [sourceCache,Method.link_bind,link_map',run_map,run_bind,run_link_pure,FiniteMeter.prepend]
        | some f =>
          simp only [answerWords,hz',show ¬(3:ℕ)=2 by decide,if_false,if_true,BlockFlow.MaxFlow.Input.record]
          have hh := ih ⟨s.mid,s.hi,f⟩ j
          unfold sourceCache at hh
          rw [hh]
          simp [sourceCache,Method.link_bind,link_map',run_map,run_bind,run_link_pure,FiniteMeter.prepend]
    · have h : ¬(sourceCache P s).1<(sourceCache P s).2.1 := hh
      rw [runSearch,if_neg h]
      simp [sourceCache,meterLoop,finiteSearchStep,hh,Method.link_bind,run_map,run_bind,run_link_pure,
        proposalWords]

/-- The complete packed raw search yields the same proposal
and final tape offset as the original deterministic linked
finite search. -/
-- Sketch: Start with the original cap sum and cached zero
-- flow, then apply the actual bounded search simulation.
theorem output_source (orig : Euler.Input P.n P.m) (ho : storedGraph orig=P.G)
    (cap : Vector ℕ P.m) (hc : vectorFn cap=P.cap)
    (call : ConfiguredRefine) (cfg : Config) (provider : P.FiniteProvider FiniteRandomRet)
    (hcall : RefineCall.Realizes P (fun y => call (cfg,y)) provider)
    (hC : Public.Adequate P cfg.2.1 cfg.2.2) (xs : List ℕ) :
    output call cfg (BlockFlow.MaxFlow.Check.graph P) xs=
      proposalWords P (run xs ((fun z : FiniteMeter _ => z.value) <$>
        ((P.finiteSearch orig cap cfg.2.1 provider).link drawRandom)) 0) := by
  unfold output
  have hp := Public.source_output P cfg.2.1 cfg.2.2 cap hc hC
  change Public.output (BlockFlow.MaxFlow.Check.graph P,cfg.2)=sourcePublic P cfg.2.1 at hp
  rw [hp]
  have hi : (0,P.capSum,List.replicate (BlockFlow.MaxFlow.Check.graph P).2.2.2.length 0)=
      sourceCache P ⟨0,P.capSum,Vector.replicate P.m 0⟩ := by
    unfold sourceCache
    simp only [BlockFlow.MaxFlow.Check.graph,List.length_ofFn,Vector.getElem_replicate]
    congr 2
    apply List.ext_getElem
    · simp
    · intros; simp
  change runSearch call (cfg,sourcePublic P cfg.2.1,xs) (queryLimit P.capSum)
    (0,P.capSum,List.replicate (BlockFlow.MaxFlow.Check.graph P).2.2.2.length 0) 0=_
  rw [hi,runSearch_source P orig ho cap hc call cfg provider hcall]
  unfold BlockFlow.MaxFlow.Input.finiteSearch BlockFlow.MaxFlow.Input.searchInit
  simp only [Charged.thenDo_value,Charged.pay_value,P.capSumPlan_value cap hc,Method.link_bind,
    run_map,run_bind,run_link_pure,FiniteMeter.prepend]

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Search
