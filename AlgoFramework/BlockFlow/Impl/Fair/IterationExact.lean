import BlockFlow.Impl.Fair.IterationRoom

/-! # A checked physical execution of the bounded outer iteration -/

namespace BlockFlow.Impl.Fair.IterationWords
open Engine BlockFlow.Spec BlockFlow.Gen StepWords

variable {n m L D d w l r j : ℕ} {p : Data n m L} {a : IterationData ℚ n m}

-- Sketch: Apply one exact step to the live prefix. The terminal flag
-- returns the saved state. The recursive branch spends one factor
-- and starts again with the same physical configuration.
theorem run_exact (h : Room p a D d w l j) (v : Valid p l r) :
    ∃ b, evalRat (source p a j) = some (some b) ∧
      (run j (input p a j)).1 = p.input b := by
  induction j generalizing D d w a with
  | zero => exact ⟨a,rfl,rfl⟩
  | succ j ih =>
    obtain ⟨z,hz,ho,hs⟩ := h.live.exact_step v
    rw [run_succ,ho]
    unfold Data.source at hz
    rw [source,iterateM,evalRat_bind,hz,Option.bind_some]
    cases z with
    | inl b =>
      refine ⟨b,rfl,?_⟩
      rw [stop]
      · rfl
      · exact Nat.one_ne_zero
    | inr b =>
      exact ih (h.next v (b := b) hs)

theorem output_exact (h : Room p a D d w l j) (v : Valid p l r) :
    ∃ b, evalRat (source p a j) = some (some b) ∧
      (IterationWords.output (input p a j)).1 = p.input b :=
  run_exact h v

end BlockFlow.Impl.Fair.IterationWords
