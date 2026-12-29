import BlockFlow.Impl.Fair.StepLayout

/-! # Source correspondence for a single outer step -/

namespace BlockFlow.Impl.Fair.StepWords
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen WeightLoop

variable {n m L D d w l r : ℕ}

namespace Data
variable (p : Data n m L) (a : IterationData ℚ n m)

theorem source_eq :
    evalRat (p.source a) =
      if p.residual a ≤ 0 then some (some (.inl a))
      else (evalRat (p.call a)).bind fun y =>
        some (y.map fun z => Sum.inr (p.advance a z)) := by
  unfold source stepM
  rw [evalRat_bind,ResidualBoxWords.source,Option.bind_some]
  rw [evalRat_bind,ResidualScan.source,Option.bind_some]
  simp only [evalRat_bind,evalRat_ask,replyRat,Option.bind_some,decide_eq_true_eq]
  change evalRat (if p.residual a ≤ 0 then _ else _) = _
  split
  · rfl
  · simp only [evalRat_bind,evalRat_ask,replyRat,Option.bind_some,TargetWords.source]
    generalize hy : evalRat (p.call a) = y
    unfold call demand residual ResidualPrep.value box at hy
    rw [hy]
    cases y with
    | none => rfl
    | some z =>
      cases z with
      | none => rfl
      | some u =>
        simp only [Option.bind_some,evalRat_bind,AdvanceWords.source]
        rfl

def encodeStep (p : Data n m L) :
    IterationData ℚ n m ⊕ IterationData ℚ n m → Output
  | .inl b => (0,p.input b)
  | .inr b => (1,p.input b)

end Data

-- Sketch: The measured residual selects the same branch in both
-- semantics. On continuation use the decoded result of the exact
-- directed machine and the corresponding advance theorem.
theorem Live.exact_step {p : Data n m L} {a : IterationData ℚ n m}
    (h : Live p a D d w l) (v : Valid p l r) :
    ∃ z, evalRat (p.source a) = some (some z) ∧
      output (p.input a) = p.encodeStep z ∧
      Trace.State (D * Grid.factor p.k) (w + Trace.advanceBits l) (Sum.elim id id z) := by
  suffices key : ∃ z, evalRat (p.source a) = some (some z) ∧
      output (p.input a) = p.encodeStep z by
    obtain ⟨z,hz,ho⟩ := key
    exact ⟨z,hz,ho,h.next_state v hz⟩
  rw [Data.source_eq,output,h.test_eq v,finish]
  by_cases hi : p.residual a ≤ 0
  · rw [if_pos hi,if_pos ((p.stopped_iff a).mpr hi)]
    exact ⟨.inl a,rfl,rfl⟩
  · obtain ⟨y,he,hy⟩ := h.route v
    rw [if_neg hi,if_neg (mt (p.stopped_iff a).mp hi),he,h.ready_eq v]
    exact ⟨.inr (p.advance a y),rfl,h.next_eq v he hy⟩

end BlockFlow.Impl.Fair.StepWords
