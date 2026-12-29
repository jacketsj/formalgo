import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Program
import BlockFlow.Ipm.Nonlinear.Execution.Field.Driver

set_option linter.all false

/-! # Exact arithmetic with regularizers and rounding implemented

Every charged question is a rational constant, a field operation,
an absolute value or a comparison. The input cost routines have one
uniform price independent of the price of a regularizer query. -/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow Engine BlockFlow.Spec Ipm.Nonlinear Adaptive Execution.Field

variable {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}
    (h : Valid I f₀ L ε δ) (a : ℕ) (c : Costs I) {T : ℕ} (hc : ∀ u, c.Priced u T)

noncomputable def fieldProgram (bits : List Bool) :
    Basic (Option (Ipm.Driver.ExitResult I) × ℕ) := do
  if hm : 1 ≤ I.m then
    let z ← driver (h.problem hm) a (joinedCosts f₀ c) (T := T) hc I.n
      (inputScale h hm c) (bits.map Bool.toNat)
    pure (z.1.map (I.restore f₀),z.2)
  else pure (some ⟨f₀,0⟩,0)

theorem fieldProgram_eq (bits : List Bool) :
    run (fieldProgram h a c hc bits) = Execution.observe (program h a c bits) := by
  unfold fieldProgram program
  split
  · rw [run_bind, driver_eq, run_pure, Execution.observe_bind, Execution.observe_pure]
  · rfl

theorem fieldProgram_law :
    (fairBits (bitBudget h a)).map (fun bits => (run (fieldProgram h a c hc bits)).1) =
      solve h a := by
  simp only [fieldProgram_eq]
  exact program_law h a c

end Formalgo.Algorithms.BlockConvexFlow
