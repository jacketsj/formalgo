import BlockFlow.Impl.CMGGame.LocalGuardRound
import MachineKit.RowChanges

/-! The guarded round leaves the original graph and all prepared
weights fixed. Only the local removal mask, one bounded matching
prefix, history counter and status can change. -/
namespace BlockFlow.Impl.CMGGame.LocalGuardRound
open Engine Engine.RationalWords MachineKit.Control
open LocalRoundWords

def committedRows (x : Input) := (front (LocalRoundWords.commitPrepare (before x)).1).1.1
def committedMask (x : Input) := LocalFlagsWords.removedTable (LocalCommitWords.commitInput (LocalRoundWords.commitPrepare (before x)).1)

-- Sketch: The retained frame equations identify precisely which
-- arrays are updated, independently of any numerical success.
theorem fields (x : Input) :
    (output x).1=x.1.1 ∧ hist (output x)=HistoryReplay.guarded (hist x.1,committedRows x) ∧
    flags (output x)=(BlockFlow.Impl.CMGPrep.NaturalWeightsWords.n (graph x.1),LocalFlagsWords.weight (flags x.1),LocalFlagsWords.parent (flags x.1),committedMask x) := by
  exact ⟨rfl,rfl,rfl⟩

-- Sketch: The new mask has one bit per compact vertex and no
-- oversized field; the guarded append restores every history cell.
theorem live {M : Nat} (hm : 1<M) {x : Input} (hx : SizeOK M x) : SizeOK (M+1) (output x) := by
  have h := SizeOK.pair_iff.mp hx |>.1
  obtain ⟨hs,hrest⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hh,hrest⟩ := SizeOK.pair_iff.mp hrest
  obtain ⟨hf,hstatus⟩ := SizeOK.pair_iff.mp hrest
  obtain ⟨hn,hfrest⟩ := SizeOK.pair_iff.mp hf
  obtain ⟨hw,hfrest⟩ := SizeOK.pair_iff.mp hfrest
  obtain ⟨hp,hr⟩ := SizeOK.pair_iff.mp hfrest
  have hgraphN : SizeOK M (BlockFlow.Impl.CMGPrep.NaturalWeightsWords.n (graph x.1)) := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hs).1).2).1
  have hmask : SizeOK (M+1) (committedMask x) := by
    apply SizeOK.list_iff.mpr
    refine ⟨?_,?_⟩
    · have he : (committedMask x).length=BlockFlow.Impl.CMGPrep.NaturalWeightsWords.n (graph x.1) := by simp [committedMask,LocalFlagsWords.removedTable]; rfl
      rw [he]; exact (SizeOK.nat_iff.mp hgraphN).trans (Nat.lt_succ_self _)
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      unfold LocalFlagsWords.removedNext
      split <;> omega
  have hflag : SizeOK (M+1) (status (output x)) := by
    apply SizeOK.nat_iff.mpr
    unfold status output endStage LocalRoundWords.finish
    dsimp only
    split <;> omega
  have he := fields x
  change SizeOK (M+1) ((output x).1,hist (output x),flags (output x),status (output x))
  rw [he.1,he.2.1,he.2.2]
  simp only [SizeOK.pair_iff]
  exact ⟨hs.widen (Nat.le_succ _),HistoryReplay.guarded_live hm hh _,⟨hgraphN.widen (Nat.le_succ _),hw.widen (Nat.le_succ _),hp.widen (Nat.le_succ _),hmask⟩,hflag⟩

end BlockFlow.Impl.CMGGame.LocalGuardRound
