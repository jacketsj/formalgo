import BlockFlow.Impl.CMGGame.LocalRunPrice
import BlockFlow.Impl.CMGGame.LocalNodeReplay

/-! Aggregate the local setup, game visits and optional repair.
The fee is proportional to the compact graph span. -/
namespace BlockFlow.Impl.CMGGame.LocalReplayData
open Engine Engine.RationalWords BlockFlow.Spec
open MachineKit.Control Formalgo.Lib.IR
open BlockFlow.Impl.CMGPrep LocalSetupWords

variable {n m : Nat} (d : LocalReplayData n m)
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000

-- Sketch: Seed the local state and use exact replay to observe
-- whether the final repair is invoked. A failed game retains dimension.
theorem node_price (h : d.Valid) (game : FairCall ℚ n m) (hg : d.FairReplay game 0)
    {b A R S P : Nat} (hround : d.RoundPriced b A) (hrepair : d.RepairPriced R)
    (x : LocalNodeWords.Input) (xs : List Nat) (i : Nat)
    (hseed : LocalNodeWords.prepared x=(((d.static,LocalSeedWords.sourceHistory (m₀:=m) d.ctl d.prepared,
      LocalSeedWords.sourceFlags d.G d.ctl d.u d.P d.on,1),d.total,d.ctl),xs,i))
    (hsetup : LocalSetupWords.work x.1≤S*(n+m+1))
    (hprep : LocalSeedWords.work (LocalSetupWords.output x.1)≤P*(n+m+1))
    {M : Nat} (hM : 1<M) (hsize : SizeOK M (LocalSeedWords.output (LocalSetupWords.output x.1)).1)
    (hmetric : Layout.width (A := LocalGuardRound.Input)*(M+T d.ctl)≤2^b) :
    LocalNodeWords.work x≤(S+P+T d.ctl*(A+16)+R+14)*(n+m+1) := by
  let init := State.initial ℚ n m
  let z := LocalNodeWords.prepared x
  let s := LocalNodeWords.frame z
  let k := T d.ctl
  have hs : d.RunRep init s := by
    unfold s z LocalNodeWords.frame LocalRunWords.frame
    rw [hseed]
    exact ⟨d.initial_rep h,rfl,rfl,rfl⟩
  have hs0 : init.count=0 := rfl
  have hfuel : LocalRunWords.fuel s=k := by unfold s z LocalNodeWords.frame LocalRunWords.frame; rw [hseed]; rfl
  have hn : LocalRunWords.n s=n := congrArg LocalFlagsWords.n hs.1.2.2.1
  have hng : LocalRunWords.n s=NaturalWeightsWords.n (LocalRoundWords.graph (LocalRunWords.state s)) := by
    rw [hn,LocalRoundWords.graph,hs.1.1]; rfl
  have hsize' : SizeOK M (LocalRunWords.state s) := hsize
  have hbudget : init.count+k≤T d.ctl := by rw [hs0]; simp [k]
  have hrun := d.run_price h game hg hround k hs hbudget hM hsize' hmetric
  have hr : LocalRunWords.work s≤k*((A+16)*(n+m+1))+1 := by unfold LocalRunWords.work Countdown.metered; rw [hfuel]; exact hrun
  let y := LocalNodeWords.run z
  have hy : y=Countdown.run LocalRunWords.flag LocalRunWords.step k s := by unfold y LocalNodeWords.run LocalRunWords.output Countdown.output; rw [hfuel]
  have hshape := LocalRunWords.run_shape s k
  rw [← hy] at hshape
  have hyN : LocalRunWords.n y=n := (hshape.2.2.2.2.2 hng).trans hn
  obtain ⟨r,_,hrep⟩ := d.run_replay h game hg k hs hbudget
  rw [← hy] at hrep
  have hfin : (if LocalNodeWords.stop (LocalNodeWords.finishPrepare y) then 1
      else 1+LocalRepairWords.work (LocalNodeWords.repairPrepare (LocalNodeWords.finishPrepare y)).1)≤1+R*(n+m+1) := by
    cases r with
    | none =>
      have hbad : LocalNodeWords.bad (LocalNodeWords.finishPrepare y) := hrep
      have hstop : LocalNodeWords.stop (LocalNodeWords.finishPrepare y) := Or.inl hbad
      rw [if_pos hstop]
      omega
    | some t =>
      have ht : d.Rep t (LocalRunWords.state y) := hrep
      have hh := hrepair t (LocalRunWords.state y) ht
      have hc : LocalRunWords.controls y=d.ctl := hshape.2.2.1.trans hs.2.2.1
      split
      · omega
      · change 1+LocalRepairWords.work (LocalRunWords.state y,LocalRunWords.controls y)≤_
        rw [hc]
        omega
  have hmass : LocalFlagsWords.massWork (LocalRoundWords.flags (LocalRunWords.state y))=2*n+5 := by
    change 2*LocalRunWords.n y+5=_
    rw [hyN]
  unfold LocalNodeWords.work
  change LocalSetupWords.work x.1+LocalSeedWords.work (LocalSetupWords.output x.1)+
    (if LocalNodeWords.zero z then 1 else LocalNodeWords.nonzeroWork z)+1≤_
  rw [show (S+P+T d.ctl*(A+16)+R+14)*(n+m+1)=S*(n+m+1)+P*(n+m+1)+T d.ctl*((A+16)*(n+m+1))+R*(n+m+1)+14*(n+m+1) by ring]
  change LocalRunWords.n y=n at hyN
  split
  · omega
  · unfold LocalNodeWords.nonzeroWork
    change LocalSetupWords.work x.1+LocalSeedWords.work (LocalSetupWords.output x.1)+
      (LocalRunWords.work s+LocalFlagsWords.massWork (LocalRoundWords.flags (LocalRunWords.state y))+
        (if LocalNodeWords.stop (LocalNodeWords.finishPrepare y) then 1 else 1+LocalRepairWords.work (LocalNodeWords.repairPrepare (LocalNodeWords.finishPrepare y)).1)+4)+1≤_
    rw [hmass]
    change LocalRunWords.work s≤T d.ctl*((A+16)*(n+m+1))+1 at hr
    omega

end BlockFlow.Impl.CMGGame.LocalReplayData
