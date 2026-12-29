import BlockFlow.Impl.CMGGame.LocalRoundReplay
import BlockFlow.Spec.RationalEnsures
import BlockFlow.Impl.CMGGame.LocalRunShape
import BlockFlow.Impl.Level.ReplaySigns

/-! The bounded physical countdown follows the same sign rows
and stops at the same source balance test. The complete tape is
reserved outside this loop, so no early stop changes the cursor. -/

namespace BlockFlow.Impl.CMGGame.LocalReplayData
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx
open BlockFlow.Impl.Level.Replay
open LocalSetupWords BlockFlow.Impl.Projection

variable {n m : Nat} (d : LocalReplayData n m)

/-- The running frame stores the same static source parameters,
including the natural total used in each balance comparison. -/
def RunRep (s : State ℚ n m) (x : LocalRunWords.State) : Prop :=
  d.Rep s (LocalRunWords.state x) ∧ LocalRunWords.total x=d.total ∧ LocalRunWords.controls x=d.ctl ∧ LocalRunWords.flag x=0

-- Sketch: The history's committed prefix length is the exact
-- next source tape-row index, and each bit reads the low digit.
theorem sign_row {s : State ℚ n m} {x : LocalRunWords.State} (hx : d.RunRep s x) :
    LocalRunWords.signs (LocalRunWords.massStage x)=LocalFlagsWords.boolWords
      (row (LocalRunWords.tape x) (LocalRunWords.base x+s.count*n) n) := by
  have hc : HistoryReplay.rounds (LocalRoundWords.hist (LocalRunWords.state x))=s.count :=
    hx.1.2.1.rows.count.trans s.replayHistory_length
  have hn : LocalRunWords.n x=n := congrArg LocalFlagsWords.n hx.1.2.2.1
  apply List.ext_getElem
  · simp only [LocalRunWords.signs,List.length_map,List.length_range,LocalFlagsWords.boolWords,List.length_ofFn]
    change LocalRunWords.n x=n
    exact hn
  · intro i hi hj
    have h : i<n := by simpa [LocalFlagsWords.boolWords] using hj
    simp only [LocalRunWords.signs,List.getElem_map,List.getElem_range,LocalFlagsWords.boolWords,List.getElem_ofFn]
    change Coordinates.read (LocalRunWords.tape x) (LocalRunWords.base x+HistoryReplay.rounds (LocalRoundWords.hist (LocalRunWords.state x))*LocalRunWords.n x+i)%2=_
    rw [hc,hn]
    unfold row
    have hm := Nat.mod_lt (Coordinates.read (LocalRunWords.tape x) (LocalRunWords.base x+s.count*n+i)) (by decide : 0<2)
    split <;> simp_all <;> omega

set_option maxHeartbeats 3000000 in
-- Sketch: The natural and rational balance tests agree at every
-- visit. A successful unbalanced round appends exactly one history
-- prefix, advancing the next tape row. A failed provider stops.
theorem run_replay (h : d.Valid) (call : FairCall ℚ n m) (hf : d.FairReplay call 0)
    (k : Nat) {s : State ℚ n m} {x : LocalRunWords.State} (hx : d.RunRep s x)
    (hbudget : s.count+k≤T d.ctl) :
    ∃ r, evalRat (roundedRunM d.G d.c d.on d.φ d.ε (fun z=>pure (gridFloorRat (F d.ctl) z)) d.prepared call k
      (tape (LocalRunWords.tape x) (LocalRunWords.base x+s.count*n) n k) s)=some r ∧
      d.Result r (LocalRunWords.state (Countdown.run LocalRunWords.flag LocalRunWords.step k x)) := by
  induction k generalizing s x with
  | zero => exact ⟨some s,rfl,hx.1⟩
  | succ k ih =>
    let z := LocalRunWords.massStage x
    have hbal : evalRat (balancedM d.prepared s.removedBit)=some
        (decide (LocalRunWords.complete z)) := by
      have hb := d.balance h hx.1
      have he : LocalRunWords.complete z ↔ LocalFlagsWords.balanced (T d.ctl) d.total (LocalFlagsWords.mass (LocalRoundWords.flags (LocalRunWords.state x))) := by
        change LocalRoundWords.status (LocalRunWords.state x)≠1 ∨
          LocalFlagsWords.balanced (T (LocalRunWords.controls x)) (LocalRunWords.total x) (LocalFlagsWords.mass (LocalRoundWords.flags (LocalRunWords.state x))) ↔ _
        have hs : LocalRoundWords.status (LocalRunWords.state x)=1 := hx.1.2.2.2.1
        rw [hs,hx.2.1,hx.2.2.1]
        simp
      rw [hb]
      change some (decide (LocalFlagsWords.balanced (T d.ctl) d.total (LocalFlagsWords.mass (LocalRoundWords.flags (LocalRunWords.state x)))))=_
      by_cases hh : LocalRunWords.complete z
      · simp [hh,he.mp hh]
      · have hh' : ¬LocalFlagsWords.balanced (T d.ctl) d.total (LocalFlagsWords.mass (LocalRoundWords.flags (LocalRunWords.state x))) := fun a => hh (he.mpr a)
        simp [hh,hh']
    have hflag : LocalRunWords.flag x=0 := hx.2.2.2
    rw [Countdown.run,if_pos hflag]
    by_cases hb : LocalRunWords.complete z
    · refine ⟨some s,?_,?_⟩
      · rw [tape_succ,roundedRunM,evalRat_bind,hbal]
        simp [hb,evalRat_pure]
      · have hstop : LocalRunWords.step x=LocalRunWords.stop z := if_pos hb
        rw [hstop]
        cases k <;> simp only [Countdown.run,LocalRunWords.stop,LocalRunWords.flag,Nat.one_ne_zero,if_false]
        all_goals exact hx.1
    · have hsign := d.sign_row hx
      let I : LocalGuardRound.Input := (LocalRunWords.state x,row (LocalRunWords.tape x) (LocalRunWords.base x+s.count*n) n |> LocalFlagsWords.boolWords)
      obtain ⟨r,hr,hrep⟩ := d.round_replay h call hf hx.1 (row (LocalRunWords.tape x) (LocalRunWords.base x+s.count*n) n) (by omega)
      have hstep : LocalRunWords.step x=LocalRunWords.roundStep z := if_neg hb
      let y := LocalRunWords.step x
      have hy : LocalRunWords.state y=LocalGuardRound.output I := by
        unfold y
        rw [hstep]
        change LocalGuardRound.output (LocalRunWords.state x,LocalRunWords.signs z)=_
        rw [hsign]
      have hrest := LocalRunWords.step_shape x
      cases r with
      | none =>
        refine ⟨none,?_,?_⟩
        · rw [tape_succ,roundedRunM,evalRat_bind,hbal]
          simp only [hb,decide_false,Option.bind_some,Bool.false_eq_true,if_false,evalRat_bind,hr]
          rfl
        · have hbad : LocalRoundWords.status (LocalRunWords.state y)≠1 := by rw [hy]; exact hrep
          have hyflag : LocalRunWords.flag y=1 := by
            have he : LocalRunWords.flag y=(if LocalRoundWords.status (LocalRunWords.state y)=1 then 0 else 1) := by unfold y; rw [hstep]; rfl
            simp [he,hbad]
          change d.Result none (LocalRunWords.state (Countdown.run LocalRunWords.flag LocalRunWords.step k y))
          cases k <;> simp only [Countdown.run,hyflag,Nat.one_ne_zero,if_false]
          all_goals exact hbad
      | some t =>
        have hrep' : d.Rep t (LocalRunWords.state y) := by rw [hy]; exact hrep
        have hyflag : LocalRunWords.flag y=0 := by
          have he : LocalRunWords.flag y=(if LocalRoundWords.status (LocalRunWords.state y)=1 then 0 else 1) := by unfold y; rw [hstep]; rfl
          have hstatus : LocalRoundWords.status (LocalRunWords.state y)=1 := hrep'.2.2.2.1
          simp [he,hstatus]
        have hyrep : d.RunRep t y := ⟨hrep',hrest.2.1.trans hx.2.1,hrest.2.2.1.trans hx.2.2.1,hyflag⟩
        have hcount : t.count=s.count+1 := by
          have hh := (roundedRoundM_count d.G d.c d.on d.φ d.ε (fun z=>pure (gridFloorRat (F d.ctl) z)) d.prepared call s (row (LocalRunWords.tape x) (LocalRunWords.base x+s.count*n) n))
          exact (ratPost_of_ensures hh _ hr) t (by simp)
        obtain ⟨u,hu,hres⟩ := ih hyrep (by rw [hcount]; omega)
        refine ⟨u,?_,hres⟩
        rw [tape_succ,roundedRunM,evalRat_bind,hbal]
        simp only [hb,decide_false,Option.bind_some,Bool.false_eq_true,if_false,evalRat_bind,hr]
        change evalRat (roundedRunM d.G d.c d.on d.φ d.ε (fun z=>pure (gridFloorRat (F d.ctl) z)) d.prepared call k _ t)=_
        rw [show LocalRunWords.base x+s.count*n+n=LocalRunWords.base y+t.count*n by rw [hrest.2.2.2.2.1,hcount,Nat.succ_mul]; omega,← hrest.2.2.2.1]
        exact hu

end BlockFlow.Impl.CMGGame.LocalReplayData
