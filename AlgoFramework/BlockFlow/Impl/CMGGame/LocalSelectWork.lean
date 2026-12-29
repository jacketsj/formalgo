import BlockFlow.Impl.CMGGame.LocalSelectWords
import BlockFlow.Impl.CMGSelector.SelectShapeWords
import BlockFlow.Impl.CMGSelector.SelectWordService

/-! Uniform all-path pricing of local cut selection. The
active and right cursor counts never exceed local vertices,
and each history update retains its checked public fee. -/

namespace BlockFlow.Impl.CMGGame.LocalSelectWords

open Engine Engine.Library Engine.RationalWords MachineKit.Control LocalFlagsWords

def publicWork (x : Input) := activeWork x.2.1+HistoryReplay.work (x.1,[])+3*HistoryReplay.n x.1+
  400*(n x.2.1+1)*(Guard.work (x.2.2.2,0,zero,zero)+1)+3*n x.2.1+15

-- Sketch: The stable active filter cannot produce more
-- than n entries, and the selector's right cursor cannot
-- exceed that count. Both prices are therefore linear in
-- the public local vertex count and the appropriate guard.
theorem work_le (x : Input) : work x ≤ publicWork x := by
  let z := replayStage (firstStage x)
  let p := selectPrepare (z,degreeCopy z)
  have ha : p.1.2.2.1 ≤ n x.2.1 := by
    change (IndexFilter.selected n flag x.2.1).length ≤ n x.2.1
    exact (List.length_filter_le (p := fun i => decide (flag x.2.1 i=0)) (List.range (n x.2.1))).trans_eq (by simp)
  have hf := CMGSelector.SelectWords.fee_le p.1
  have hcap : p.1.1=x.2.2.2 := rfl
  rw [hcap] at hf
  have hprice := hf.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 400 (Nat.add_le_add_right ha 1)))
  have hs := (CMGSelector.SelectWords.shape p.1).1.trans ha
  have hm : markWork (markPrepare (selectStage (z,degreeCopy z))).1 ≤ 3*n x.2.1+6 := by
    change n x.2.1+2*(CMGSelector.SelectWords.output p.1).2.2.2.1+6≤_
    omega
  change activeWork x.2.1+HistoryReplay.work (x.1,[])+3*HistoryReplay.n x.1+CMGSelector.SelectWords.fee p.1+markWork (markPrepare (selectStage (z,degreeCopy z))).1+9≤_
  unfold publicWork
  omega

theorem public_solves : plan.kernel.Solves (fun x y => y=output x) publicWork := solves.bound work_le

instance : Growth publicWork := by
  letI : Growth (fun x : Input => activeWork x.2.1) := by unfold activeWork n; infer_instance
  letI : Growth (fun x : Input => HistoryReplay.work (x.1,[])) := by
    letI : Growth (fun x : Input => HistoryReplay.n x.1) := by unfold HistoryReplay.n; infer_instance
    letI : Growth (fun x : Input => HistoryReplay.stride x.1) := by unfold HistoryReplay.stride; infer_instance
    letI : Growth (fun x : Input => HistoryReplay.rounds x.1) := by unfold HistoryReplay.rounds; infer_instance
    letI : Growth (fun x : Input => Guard.work (HistoryReplay.cap x.1,0,zero,zero)) := by unfold Guard.work Guard.cap HistoryReplay.cap; dsimp only; infer_instance
    letI : Growth (fun x : Input => FloorGuard.work (HistoryReplay.cap x.1,HistoryReplay.grid x.1,zero)) := by unfold FloorGuard.work Guard.cap HistoryReplay.cap HistoryReplay.grid; dsimp only; infer_instance
    unfold HistoryReplay.work HistoryReplay.updatePrice
    dsimp only
    infer_instance
  unfold publicWork HistoryReplay.n n Guard.work Guard.cap
  dsimp only
  infer_instance

build_word compiled from (Mobile.certificate code public_solves)

end BlockFlow.Impl.CMGGame.LocalSelectWords
