import BlockFlow.Impl.Fair.PairWords.Bounds

/-! # Identify the physical finalization state, saved cut and original forest -/

namespace BlockFlow.Impl.Fair.PairWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable {n m L d w l r v : ℕ} {p : Data n m L}

theorem Data.transfer {z : Front.Output} {a : IterationData ℚ n m} {t : Postorder n m}
    (ha : z.1.1 = p.outer.input a)
    (ht : z.2 = (CorrectionWords.Leaf.order t,encode p.ε,encode p.q)) :
    splitData (z,p.runtime) = (p.last.input t a,SweepWords.marks a.cut) := by
  simp only [splitData,ha,ht]
  have hn : (p.outer.input a).1.2.2.1.1.length = n := by
    simp [StepWords.Data.input,ResidualBoxWords.input,ProgressWords.input,SweepWords.marks]
  rw [hn]
  rfl

structure Link (p : Data n m L) (a : IterationData ℚ n m) (z : Charged (Postorder n m)) : Prop where
  params : evalRat (pairParamsM p.ε p.q p.N) = some (p.outer.theta,p.outer.eta)
  iterate : evalRat p.iterate = some (some a)
  forest : evalRat (maxForestM p.graph p.base) = some z
  ready_eq : ready p.input = (p.last.input z.value a,SweepWords.marks a.cut)

theorem Valid.link (h : Valid p d w l r v) : ∃ a z, Link p a z := by
  obtain ⟨a,z,hp,ha,hz,hu,ht⟩ := Front.output_source p.graph p.outer p.ε p.q p.N
    rfl rfl rfl h.ε h.q h.count h.params h.init h.outer
  exact ⟨a,z,hp,ha,hz,Data.transfer (p := p) (t := z.value) hu ht⟩

end BlockFlow.Impl.Fair.PairWords
