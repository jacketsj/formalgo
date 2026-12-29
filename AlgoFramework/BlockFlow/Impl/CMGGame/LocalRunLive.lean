import BlockFlow.Impl.CMGGame.LocalRunWords
import MachineKit.RowChanges

/-! The local countdown keeps a bounded sparse history. Only the
committed round count can increase. Fresh sign rows have vertex
length and read bounded retained tape words. -/
namespace BlockFlow.Impl.CMGGame.LocalRunWords
open Engine Engine.RationalWords MachineKit.Control
open LocalSetupWords
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000

-- Sketch: A fresh sign row has local vertex length and reads only
-- retained tape words or default zero.
theorem signs_live {M : Nat} (hm : 1<M) {x : State} (h : SizeOK M x) : SizeOK M (signs (massStage x)) := by
  have hs := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp h).1).1
  have hf := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hs).2).2
  have hn : n x<M := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hf).1).1
  have ht := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp h).2).1
  apply SizeOK.list_iff.mpr
  refine ⟨?_,?_⟩
  · simp only [signs,List.length_map,List.length_range]
    change n x<M
    exact hn
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    change Coordinates.read (tape x) (base x+HistoryReplay.rounds (LocalRoundWords.hist (state x))*n x+i)%2<M
    exact (Nat.mod_lt _ (by decide : 0<2)).trans_le (by omega)

-- Sketch: Balance's terminal branch moves its old frame. The
-- running branch uses the guarded update, whose live size grows
-- by one unit. All other retained fields remain bounded.
theorem live {M : Nat} (hm : 1<M) {x : State} (h : SizeOK M x) : SizeOK (M+1) (step x) := by
  obtain ⟨ha,hrest⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hs,hrest₀⟩ := SizeOK.pair_iff.mp ha
  obtain ⟨ht,hc⟩ := SizeOK.pair_iff.mp hrest₀
  obtain ⟨htape,hrest⟩ := SizeOK.pair_iff.mp hrest
  obtain ⟨hb,hrest⟩ := SizeOK.pair_iff.mp hrest
  obtain ⟨hf,_⟩ := SizeOK.pair_iff.mp hrest
  have hfu := SizeOK.nat_iff.mp hf
  have hfuel : SizeOK (M+1) (fuel x-1) := SizeOK.nat_iff.mpr (by change fuel x<M at hfu; omega)
  unfold step afterMass
  split
  · change SizeOK (M+1) (x.1,tape x,base x,fuel x-1,1)
    simp only [SizeOK.pair_iff]
    exact ⟨ha.widen (Nat.le_succ _),htape.widen (Nat.le_succ _),hb.widen (Nat.le_succ _),hfuel,SizeOK.nat_iff.mpr (by omega)⟩
  · have hround : SizeOK (M+1) (LocalGuardRound.output (roundPrepare (massStage x,signs (massStage x))).1) :=
      LocalGuardRound.live hm (SizeOK.pair_iff.mpr ⟨hs,signs_live hm h⟩)
    change SizeOK (M+1) (roundFinish (LocalGuardRound.output (roundPrepare (massStage x,signs (massStage x))).1,(roundPrepare (massStage x,signs (massStage x))).2))
    unfold roundFinish
    simp only [SizeOK.pair_iff]
    refine ⟨⟨hround,ht.widen (Nat.le_succ _),hc.widen (Nat.le_succ _)⟩,htape.widen (Nat.le_succ _),hb.widen (Nat.le_succ _),hfuel,?_⟩
    apply SizeOK.nat_iff.mpr
    split <;> omega

def bound : IterationBound (Kernel.call step price) where
  cap := .linear 1
  inv M j s := 1<M → SizeOK (M+j) s
  start := by intro M s h _; exact h
  step := by intro M j x y k h hr hm; rw [hr.1]; exact live (by omega : 1<M+j) (h hm)
  fits := by intro M j s hm h; simpa [Envelope.linear] using h hm

end BlockFlow.Impl.CMGGame.LocalRunWords
