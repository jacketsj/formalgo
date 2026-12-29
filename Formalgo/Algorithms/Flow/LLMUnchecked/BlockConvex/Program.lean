import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Refinements
import BlockFlow.Ipm.Nonlinear.Execution.Solve

set_option linter.all false

/-! # Arithmetic implementation of the public tape solver

The program computes its starting cost and numerical schedule before
drawing cuts. It returns a flow with prices or a rejection, together
with the number of bits read. The zero-edge case makes no requests.
-/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow Engine BlockFlow.Spec Ipm.Nonlinear Adaptive

variable {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}

theorem inputScale (h : Valid I f₀ L ε δ) (hm : 1 ≤ I.m) (c : Costs I) :
    Execution.InputScale I.n (h.problem hm) (joinedCosts f₀ c) := by
  intro fuel
  exact Setup.input_eval L ε δ h.start h.smooth c fuel

noncomputable def program (h : Valid I f₀ L ε δ) (a : ℕ) (c : Costs I) (bits : List Bool) :
    Execution.Code (Option (Ipm.Driver.ExitResult I) × ℕ) := do
  if hm : 1 ≤ I.m then
    let z ← Execution.solve I.n (h.problem hm) a (joinedCosts f₀ c)
      (inputScale h hm c) (bits.map Bool.toNat)
    pure (z.1.map (I.restore f₀),z.2)
  else pure (some ⟨f₀,0⟩,0)

theorem program_eq (h : Valid I f₀ L ε δ) (a : ℕ) (c : Costs I) (bits : List Bool)
    (hn : bits.length = bitBudget h a) :
    Execution.observe (program h a c bits) = runWithBits h a bits := by
  unfold program runWithBits
  split
  next hm =>
    rw [bitBudget, dif_pos hm] at hn
    rw [Execution.observe_bind, Execution.solve_eq _ _ _ _ _ _ (by rw [List.length_map, hn]),
      Execution.observe_pure]
  next => rfl

-- Sketch: Every supported bit list has exactly the required length.
-- Push forward the pointwise equality, then use the installed law.
theorem program_law (h : Valid I f₀ L ε δ) (a : ℕ) (c : Costs I) :
    (fairBits (bitBudget h a)).map (fun bits => (Execution.observe (program h a c bits)).1) =
      solve h a := by
  rw [← runWithBits_law h a _ le_rfl]
  ext y
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun bits => ?_
  by_cases hb : bits ∈ (fairBits (bitBudget h a)).support
  · rw [program_eq h a c bits (fairBits_length hb)]
  · have hz : fairBits (bitBudget h a) bits = 0 := not_ne_iff.mp hb
    simp [hz]

end Formalgo.Algorithms.BlockConvexFlow
