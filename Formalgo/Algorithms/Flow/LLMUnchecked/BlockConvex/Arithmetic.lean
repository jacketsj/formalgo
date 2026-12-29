import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Tape
import BlockFlow.Ipm.Nonlinear.Adaptive.Services

set_option linter.all false

/-! # The tape solver with arithmetic methods for numerical refinements

A table supplies the value and gradient of each local cost.
Callers can change the table without changing the result, even on
tapes on which the solver rejects. The method exposes scalar work
in the refinements. Other controller actions are still model operations.
-/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow Engine BlockFlow.Spec Ipm.Nonlinear Adaptive

variable {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}

/-- Joining components leaves all cost arguments unchanged. -/
noncomputable def joinedCosts (f₀ : Fin I.m → ℝ) (c : Costs I) : Costs (I.join f₀) :=
  ⟨c.layout, c.valid, c.ranks, c.ranked, c.calls, c.correct⟩

noncomputable def withCosts (h : Valid I f₀ L ε δ) (a : ℕ) (c : Costs I)
    (bits : List Bool) : Method (OpRet ℝ) (Option (Ipm.Driver.ExitResult I) × ℕ) := do
  if hm : 1 ≤ I.m then
    let d := h.problem hm
    let z ← program (services d a (joinedCosts f₀ c)) (Tape.Installed.source d a)
      (bits.map Bool.toNat) 0
    pure (z.1.map (I.restore f₀), z.2)
  else pure (some ⟨f₀,0⟩,0)

theorem withCosts_eq (h : Valid I f₀ L ε δ) (a : ℕ) (c : Costs I) (bits : List Bool) :
    evalExact (withCosts h a c bits) = runWithBits h a bits := by
  unfold withCosts runWithBits
  split
  · rw [evalExact_bind, program_eq, evalExact_pure]
    rfl
  · rfl

theorem withCosts_law (h : Valid I f₀ L ε δ) (a : ℕ) (c : Costs I) :
    (fairBits (bitBudget h a)).map (fun bits => (evalExact (withCosts h a c bits)).1) =
      solve h a := by
  simp_rw [withCosts_eq]
  exact runWithBits_law h a _ le_rfl

end Formalgo.Algorithms.BlockConvexFlow
