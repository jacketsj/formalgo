import BlockFlow.Ipm.Nonlinear.Transitions.Chosen
import BlockFlow.Ipm.Nonlinear.Exit.Service

/-! # Stage facts for arbitrary smooth block costs

The existing driver chooses the same refinement counts and accuracy
regardless of block arity. The three stage changes and the exit now
apply without a constant-gradient hypothesis.
-/
namespace BlockFlow.Ipm.Nonlinear

open Gen.Curvature Driver Start

variable {I : BlockInstance}

-- Sketch: Use the original initial and center estimates. Supply the
-- nonlinear invariant transitions and the margin-preserving exit.
theorem stageFacts {f₀ : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf₀ : I.StrictlyFeasible f₀) (hc : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (hε : 0 < ε) (hε' : ε ≤ 1) (hδ : 0 < δ)
    (h : DataBounds I f₀ L ε δ R) :
    StageFacts (chosenSchedule I f₀ L R) (costGrad I.totalCost)
      (liftStart I f₀) ε δ (precision R) where
  start := chosen_start_inv hf₀ hc hm hε hε'
  halve k s _ hs hinv hΓ := Nonlinear.chosen_halve_inv hf₀ hc hm h k s hs hinv hΓ
  drop s hs hinv hΓ := Nonlinear.chosen_drop_inv hf₀ hc hm h s hs hinv hΓ
  double k s hk hs hinv hΓ hG :=
    Nonlinear.chosen_double_inv hf₀ hc hm hε h k hk s hs hinv hΓ hG
  center_cost p _ hs _ hX := scheduled_center_cost hc hf₀ rfl hm hε hε' p hs hX
  exit k s hk hs hinv hΓ := by
    obtain ⟨out,ho,_⟩ := Exit.margin_service hf₀ hc hm hδ h k s hk hs hinv hΓ
    exact ⟨out,ho⟩

end BlockFlow.Ipm.Nonlinear
