import BlockFlow.Impl.CMGGame.LocalRunReplay
import BlockFlow.Impl.CMGGame.LocalRepairReplay
import BlockFlow.Impl.CMGGame.LocalNodeLive
import BlockFlow.Impl.Level.RoundedNode

/-! Exact source replay of a single compact node. The zero-volume
case does not consume signs. Every other path reserves exactly one
complete local sign tape, follows the rounded game, then selects
the source balance or repair continuation. -/

namespace BlockFlow.Impl.CMGGame.LocalReplayData
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx
open BlockFlow.Impl.Level BlockFlow.Impl.Repair
open LocalSetupWords

variable {n m : Nat} (d : LocalReplayData n m)

-- Sketch: The final status and natural balance predicate choose
-- the same source continuation, including an unsuccessful round.
theorem finish_source (h : d.Valid) (repair : FairCall ℚ n m) (hr : d.FairReplay repair 1)
    (r : Option (State ℚ n m)) (x : LocalRunWords.State) (hx : d.Result r (LocalRunWords.state x))
    (hvol : LocalRunWords.total x=d.total) (hctrl : LocalRunWords.controls x=d.ctl) :
    ∃ out : Option (SplitData n),
      evalRat (do
        match r with
        | none => pure none
        | some s =>
          let bal ← balancedM d.prepared s.removedBit
          if bal then pure (some ⟨s.removed,true⟩)
          else
            let caps ← repairCaps d.G d.c d.on s.removedBit d.φ d.ε d.prepared.weights.actual
            let f ← repair caps
            pure (f.map (fun q => repaired s q d.on)))=some out ∧
      WordController.MaskRep (LocalNodeWords.finish (LocalNodeWords.finishPrepare x)).1 out := by
  let z := LocalNodeWords.finishPrepare x
  cases r with
  | none =>
    refine ⟨none,rfl,?_⟩
    have hbad : LocalNodeWords.bad z := hx
    have hstop : LocalNodeWords.stop z := Or.inl hbad
    unfold LocalNodeWords.finish
    rw [if_pos hstop]
    change (if LocalNodeWords.bad z then 0 else 1)≠1
    simp [hbad]
  | some s =>
    have hx' : d.Rep s (LocalRunWords.state x) := hx
    have hstatus : LocalRoundWords.status (LocalRunWords.state x)=1 := hx'.2.2.2.1
    have hbad : ¬LocalNodeWords.bad z := by change ¬LocalRoundWords.status (LocalRunWords.state x)≠1; simp [hstatus]
    have hbal := d.balance h hx'
    change evalRat (balancedM d.prepared s.removedBit)=some (decide (LocalFlagsWords.balanced (T d.ctl) d.total
        (LocalFlagsWords.mass (LocalRoundWords.flags (LocalRunWords.state x))))) at hbal
    have he : LocalNodeWords.balanced z ↔ LocalFlagsWords.balanced (T d.ctl) d.total
        (LocalFlagsWords.mass (LocalRoundWords.flags (LocalRunWords.state x))) := by
      change LocalFlagsWords.balanced (T (LocalRunWords.controls x)) (LocalRunWords.total x) (LocalFlagsWords.mass (LocalRoundWords.flags (LocalRunWords.state x))) ↔ _
      rw [hvol,hctrl]
    by_cases hh : LocalNodeWords.balanced z
    · refine ⟨some ⟨s.removed,true⟩,?_,?_⟩
      · have hbTrue : evalRat (balancedM d.prepared s.removedBit)=some true := by
          rw [hbal]
          simp [he.mp hh]
        rw [evalRat_bind,hbTrue]
        rfl
      · have hstop : LocalNodeWords.stop z := Or.inr hh
        change WordController.MaskRep (LocalNodeWords.finish z).1 _
        unfold LocalNodeWords.finish
        rw [if_pos hstop]
        change (if LocalNodeWords.bad z then 0 else 1,1,LocalFlagsWords.removed (LocalRoundWords.flags (LocalRunWords.state x)))=_
        rw [show LocalRoundWords.flags (LocalRunWords.state x)=LocalFlagsWords.source d.actual d.on s.removedBit from hx'.2.2.1]
        simp [hbad,State.removedBit,LocalFlagsWords.source,LocalFlagsWords.removed]
    · have hh' : ¬LocalFlagsWords.balanced (T d.ctl) d.total (LocalFlagsWords.mass (LocalRoundWords.flags (LocalRunWords.state x))) := fun a => hh (he.mpr a)
      obtain ⟨out,ho,hm⟩ := d.repair_replay h repair hr hx'
      refine ⟨out,?_,?_⟩
      · have hbFalse : evalRat (balancedM d.prepared s.removedBit)=some false := by
          rw [hbal]
          simp [hh']
        rw [evalRat_bind,hbFalse]
        exact ho
      · have hstop : ¬LocalNodeWords.stop z := fun h => h.elim hbad hh
        change WordController.MaskRep (LocalNodeWords.finish z).1 _
        unfold LocalNodeWords.finish
        rw [if_neg hstop]
        change WordController.MaskRep (LocalRepairWords.output (LocalRunWords.state x,LocalRunWords.controls x)) out
        rwa [hctrl]

set_option maxHeartbeats 3000000 in
-- Sketch: The exact setup determines the initial state. A full
-- indexed sign reservation is supplied to both loops, the resulting
-- final state selects the same continuation, and cursor retention
-- gives precisely the endpoint of the reserved interval.
theorem node_core (h : d.Valid) (game repair : FairCall ℚ n m)
    (hg : d.FairReplay game 0) (hr : d.FairReplay repair 1)
    (hp : evalRat (prepareWeights d.G d.c d.P d.on (T d.ctl))=some d.prepared)
    (x : LocalNodeWords.Input) (xs : List Nat) (i : Nat)
    (hseed : LocalNodeWords.prepared x=(((d.static,LocalSeedWords.sourceHistory (m₀:=m) d.ctl d.prepared,
      LocalSeedWords.sourceFlags d.G d.ctl d.u d.P d.on,1),d.total,d.ctl),xs,i)) :
    ∃ out : Option (SplitData n), ∃ j,
      Replay.run xs (roundedNodeCore d.G d.c d.P d.on d.φ d.ε (T d.ctl)
        (fun z=>pure (gridFloorRat (F d.ctl) z)) game repair) i=(some out,j) ∧
      (LocalNodeWords.output x).2=(xs,j) ∧
      WordController.MaskRep (LocalNodeWords.output x).1 out := by
  have hzero := zeroWeight_source d.G d.c d.P d.on (T d.ctl) (LocalSetupWords.D d.ctl) d.total d.prepared hp h.grid_pos h.total_eq
  have hzero' : Replay.run xs (liftScalar (zeroWeightM d.G d.c d.P d.on)) i=(some (decide (d.total=0)),i) := by
    rw [Replay.run,rationalSigns_lift,hzero]; rfl
  unfold roundedNodeCore
  rw [Replay.bind xs hzero']
  have hcheck : LocalNodeWords.zero (LocalNodeWords.prepared x) ↔ d.total=0 := by rw [hseed]; rfl
  by_cases hz : d.total=0
  · refine ⟨none,i,?_,?_,?_⟩
    · simp only [hz,decide_true,if_true]; exact Replay.done xs none i
    · unfold LocalNodeWords.output
      rw [if_pos (hcheck.mpr hz),hseed]; rfl
    · unfold LocalNodeWords.output
      rw [if_pos (hcheck.mpr hz)]
      change (0:Nat)≠1
      decide
  · let k := T d.ctl
    let init := State.initial ℚ n m
    let s := LocalNodeWords.frame (LocalNodeWords.prepared x)
    have hs : d.RunRep init s := by
      unfold s LocalNodeWords.frame LocalRunWords.frame
      rw [hseed]
      exact ⟨d.initial_rep h,rfl,rfl,rfl⟩
    have hs0 : init.count=0 := rfl
    have htape : LocalRunWords.tape s=xs := by unfold s LocalNodeWords.frame LocalRunWords.frame; rw [hseed]; rfl
    have hbase : LocalRunWords.base s=i := by unfold s LocalNodeWords.frame LocalRunWords.frame; rw [hseed]; rfl
    have hfuel : LocalRunWords.fuel s=k := by unfold s LocalNodeWords.frame LocalRunWords.frame; rw [hseed]; rfl
    have hn : LocalRunWords.n s=n := congrArg LocalFlagsWords.n hs.1.2.2.1
    have hng : LocalRunWords.n s=BlockFlow.Impl.CMGPrep.NaturalWeightsWords.n (LocalRoundWords.graph (LocalRunWords.state s)) := by
      rw [hn,LocalRoundWords.graph,hs.1.1]; rfl
    let y := LocalNodeWords.run (LocalNodeWords.prepared x)
    obtain ⟨r,hRun,hrep⟩ := d.run_replay h game hg k hs (by rw [hs0]; simp [k])
    rw [htape,hbase,hs0,zero_mul,add_zero] at hRun
    have hrun : y=Countdown.run LocalRunWords.flag LocalRunWords.step k s := by unfold y LocalNodeWords.run LocalRunWords.output Countdown.output; rw [hfuel]
    rw [← hrun] at hrep
    have hshape := LocalRunWords.run_shape s k
    rw [← hrun] at hshape
    obtain ⟨out,ho,hm⟩ := d.finish_source h repair hr r y hrep
      (hshape.2.1.trans hs.2.1) (hshape.2.2.1.trans hs.2.2.1)
    have hscalar : evalRat (roundedSplitM d.G d.c d.P d.on d.φ d.ε (T d.ctl)
        (fun z=>pure (gridFloorRat (F d.ctl) z)) game repair (Replay.tape xs i n k))=some out := by
      unfold roundedSplitM
      rw [evalRat_bind,hp,Option.bind_some]
      rw [evalRat_bind]
      change ((evalRat (roundedRunM d.G d.c d.on d.φ d.ε _ d.prepared game k _ init)).bind _)=_
      rw [hRun]
      rw [Option.bind_some]
      cases r <;> exact ho
    refine ⟨out,i+n*k,?_,?_,?_⟩
    · simp only [hz,decide_false,Bool.false_eq_true,if_false]
      rw [Replay.bind xs (Replay.signs xs i n k)]
      rw [Replay.run,rationalSigns_lift,hscalar]; rfl
    · unfold LocalNodeWords.output
      rw [if_neg (fun h => hz (hcheck.mp h)),LocalNodeWords.nonzero,LocalNodeWords.finish_tape]
      change (LocalRunWords.tape y,LocalNodeWords.next y)=_
      rw [LocalNodeWords.next,hshape.2.2.2.1,hshape.2.2.2.2.1,hshape.2.2.2.2.2 hng,hshape.2.2.1,htape,hbase,hn,hs.2.2.1]
    · unfold LocalNodeWords.output
      rw [if_neg (fun h => hz (hcheck.mp h))]
      exact hm

end BlockFlow.Impl.CMGGame.LocalReplayData
