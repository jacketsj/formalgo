import BlockFlow.Impl.CMGGame.LocalNodeWords
import BlockFlow.Impl.CMGGame.LocalRunShape
import BlockFlow.Impl.Level.WordVisitLive

/-! Every physical compact node retains the original tape. Its
cursor either stays fixed for a zero-volume parent or advances by
exactly one full local sign reservation, regardless of early stops.
-/
namespace BlockFlow.Impl.CMGGame.LocalNodeWords
open Engine BlockFlow.Impl.CMGPrep
open LocalSetupWords

-- Sketch: Both final split branches preserve the tape and use the
-- same reservation endpoint. Repair does not request another sign.
theorem finish_tape (z : LocalRunWords.Massed) : (finish z).2=(LocalRunWords.tape (LocalRunWords.restore z),next (LocalRunWords.restore z)) := by
  unfold finish; split <;> rfl

-- Sketch: The actual countdown preserves graph size, controls,
-- tape and reservation start. The zero-volume branch has no draw.
theorem node_live : BlockFlow.Impl.Level.WordVisit.NodeLive output := by
  intro x
  unfold output
  split
  · exact ⟨rfl,Nat.le_add_right ..⟩
  · rw [nonzero,finish_tape]
    let s := frame (prepared x)
    let y := run (prepared x)
    have h := LocalRunWords.run_shape s (LocalRunWords.fuel s)
    change (LocalRunWords.state y).1=(LocalRunWords.state s).1 ∧ LocalRunWords.total y=LocalRunWords.total s ∧
      LocalRunWords.controls y=LocalRunWords.controls s ∧ LocalRunWords.tape y=LocalRunWords.tape s ∧ LocalRunWords.base y=LocalRunWords.base s ∧
      (LocalRunWords.n s=NaturalWeightsWords.n (LocalRoundWords.graph (LocalRunWords.state s)) → LocalRunWords.n y=LocalRunWords.n s) at h
    have hn : LocalRunWords.n s=NaturalWeightsWords.n (LocalRoundWords.graph (LocalRunWords.state s)) := rfl
    change LocalRunWords.tape y=x.2.1 ∧ LocalRunWords.base y+LocalRunWords.n y*T (LocalRunWords.controls y)≤_
    rw [h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2 hn,h.2.2.1]
    exact ⟨rfl,le_rfl⟩
end BlockFlow.Impl.CMGGame.LocalNodeWords
