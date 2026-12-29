import BlockFlow.Applications.Power.Line

/-! # Curvature certificate for weighted natural-power costs

For every positive natural exponent p and nonnegative weights,
the cost satisfies the BlockFlow curvature bound with L = p.
The closed orthant convexity follows from the same proof used
for the open orthant, and the global smoothness includes all
degenerate choices of weights and block dimension.
-/
namespace BlockFlow.Applications.Power

open BlockFlow.Gen.Curvature

variable {J : ℕ}

-- Sketch: Restrict global smoothness and closed-orthant convexity
-- to the positive orthant. The relative directional estimate
-- proved along lines supplies the last curvature field.
theorem curvature (w : Fin J → ℝ) (p : ℕ) (hw : ∀ j, 0 ≤ w j)
    (hp : 1 ≤ p) : Gen.Curvature.CurvatureBound (p : ℝ) (cost w p) := by
  apply CurvatureBound.of_smooth
  have hsub : posOrthant (J := J) ⊆ Nonneg J := by
    intro x hx j
    exact (hx j).le
  refine ⟨by exact_mod_cast hp, (contDiff_cost w p).contDiffOn, ?_, ?_, ?_⟩
  · intro x hx
    exact nonneg w p hw (hsub hx)
  · exact (convex w p hw).subset hsub posOrthant_convex
  · intro x hx h hh
    exact line_bound w p hw x h (hsub hx) hh

end BlockFlow.Applications.Power
