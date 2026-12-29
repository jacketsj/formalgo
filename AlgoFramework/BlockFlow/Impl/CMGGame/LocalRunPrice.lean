import BlockFlow.Impl.CMGGame.LocalStepPrice
import BlockFlow.Impl.CMGGame.LocalRunReplay
import BlockFlow.Impl.CMGGame.LocalStateMetric

/-! Sparse metering along the actual local game. A successful
visit represents one more source matching. An unsuccessful
visit terminates the countdown; its complete round fee is
already included. The retained external tape is never counted
as local arithmetic data. -/
namespace BlockFlow.Impl.CMGGame.LocalReplayData
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx
open BlockFlow.Impl.Level.Replay
open LocalSetupWords BlockFlow.Impl.Projection
open MachineKit.Control Formalgo.Lib.IR

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000

variable {n m : Nat} (d : LocalReplayData n m)

-- Sketch: The round price applies to the actual sign row from the
-- immutable tape. The local-state live bound increases by one;
-- the fixed remaining-iterations reserve absorbs that increase.
theorem run_price (h : d.Valid) (call : FairCall ℚ n m) (hf : d.FairReplay call 0)
    {b A : Nat} (hprice : d.RoundPriced b A) (k : Nat) {s : State ℚ n m} {x : LocalRunWords.State}
    (hx : d.RunRep s x) (hbudget : s.count+k≤T d.ctl)
    {M : Nat} (hM : 1<M) (hsize : SizeOK M (LocalRunWords.state x))
    (hmetric : Layout.width (A := LocalGuardRound.Input)*(M+k)≤2^b) :
    Countdown.charge LocalRunWords.flag LocalRunWords.step LocalRunWords.price k x≤
      k*((A+16)*(n+m+1))+1 := by
  induction k generalizing s x M with
  | zero => simp [Countdown.charge]
  | succ k ih =>
    let z := LocalRunWords.massStage x
    have hflag : LocalRunWords.flag x=0 := hx.2.2.2
    have hn : LocalRunWords.n x=n := congrArg LocalFlagsWords.n hx.1.2.2.1
    rw [Countdown.charge,if_pos hflag,Nat.succ_mul]
    have hfee : LocalRunWords.price x+2≤(A+16)*(n+m+1) := by
      unfold LocalRunWords.price LocalFlagsWords.massWork
      change 2*LocalRunWords.n x+5+3*LocalRunWords.n x+9+
        (if LocalRunWords.complete z then 0 else LocalGuardRound.work (LocalRunWords.state x,LocalRunWords.signs z))+2≤_
      rw [hn,Nat.add_mul]
      split
      · omega
      · have hm := LocalRunWords.round_metric hM hsize
        have hm' : inputMetric (LocalRunWords.state x,LocalRunWords.signs z)≤2^b :=
          hm.trans ((Nat.mul_le_mul_left _ (Nat.le_add_right M _)).trans hmetric)
        rw [d.sign_row hx] at hm' ⊢
        have hp := hprice s (LocalRunWords.state x) (row (LocalRunWords.tape x) (LocalRunWords.base x+s.count*n) n) hx.1 (by omega) hm'
        omega
    have htail : Countdown.charge LocalRunWords.flag LocalRunWords.step LocalRunWords.price k (LocalRunWords.step x)≤k*((A+16)*(n+m+1))+1 := by
      by_cases hb : LocalRunWords.complete z
      · have hstep : LocalRunWords.step x=LocalRunWords.stop z := if_pos hb
        rw [hstep]
        cases k <;> simp only [Countdown.charge,LocalRunWords.stop,LocalRunWords.flag,Nat.one_ne_zero,if_false]
        all_goals omega
      · let I : LocalGuardRound.Input := (LocalRunWords.state x,LocalFlagsWords.boolWords (row (LocalRunWords.tape x) (LocalRunWords.base x+s.count*n) n))
        obtain ⟨r,hr,hrep⟩ := d.round_replay h call hf hx.1 (row (LocalRunWords.tape x) (LocalRunWords.base x+s.count*n) n) (by omega)
        have hstep : LocalRunWords.step x=LocalRunWords.roundStep z := if_neg hb
        let y := LocalRunWords.step x
        have hy : LocalRunWords.state y=LocalGuardRound.output I := by
          unfold y
          rw [hstep]
          change LocalGuardRound.output (LocalRunWords.state x,LocalRunWords.signs z)=_
          rw [d.sign_row hx]
        have he : LocalRunWords.flag y=(if LocalRoundWords.status (LocalRunWords.state y)=1 then 0 else 1) := by unfold y; rw [hstep]; rfl
        have hrest := LocalRunWords.step_shape x
        cases r with
        | none =>
          have hbad : LocalRoundWords.status (LocalRunWords.state y)≠1 := by rw [hy]; exact hrep
          have hyflag : LocalRunWords.flag y=1 := by simp [he,hbad]
          change Countdown.charge _ _ _ k y≤_
          cases k <;> simp only [Countdown.charge,hyflag,Nat.one_ne_zero,if_false]
          all_goals omega
        | some t =>
          have hrep' : d.Rep t (LocalRunWords.state y) := by rw [hy]; exact hrep
          have hyflag : LocalRunWords.flag y=0 := by
            have hstatus : LocalRoundWords.status (LocalRunWords.state y)=1 := hrep'.2.2.2.1
            simp [he,hstatus]
          have hyrep : d.RunRep t y := ⟨hrep',hrest.2.1.trans hx.2.1,hrest.2.2.1.trans hx.2.2.1,hyflag⟩
          have hcount : t.count=s.count+1 := by
            have hh := roundedRoundM_count d.G d.c d.on d.φ d.ε (fun z=>pure (gridFloorRat (F d.ctl) z)) d.prepared call s (row (LocalRunWords.tape x) (LocalRunWords.base x+s.count*n) n)
            exact (ratPost_of_ensures hh _ hr) t (by simp)
          apply ih hyrep (by rw [hcount]; omega) (show 1<M+1 by omega) (LocalRunWords.local_state_live hM hsize)
          rwa [show M+1+k=M+(k+1) by omega]
    omega

end BlockFlow.Impl.CMGGame.LocalReplayData
