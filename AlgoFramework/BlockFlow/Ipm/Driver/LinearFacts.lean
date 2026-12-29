import BlockFlow.Ipm.Driver.LinearStage
import BlockFlow.Ipm.Driver.StageSize
import BlockFlow.Ipm.Driver.ExitCandidate

/-!
# L6: discharge of the stage-facts contract for linear costs

Paper §6. The stage schedule, center bounds, stage-start transfers
and exit certificate together provide all mathematical stage facts
needed by the driver. The curvature-bounded block-convex setting is
used throughout the data and schedule estimates. A3k/A3e3 retain
their constant-gradient hypothesis for the stage transfers and exit.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Start BlockFlow.Ipm.Loop BlockFlow.Gen.Curvature

variable {I : BlockInstance}

/-- The chosen precision and uniform center bound discharge the exit contract. -/
-- Sketch: Use the scheduled stage's center bound, the data bounds on
-- capacities and coefficients, and the precision estimates to invoke linear_exit_exists.
theorem chosen_linear_exit {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    (hm : 1 ≤ (I.m : ℝ)) (hδ : 0 < δ) (h : DataBounds I f0 L ε δ R)
    (k : ℕ) (hk : k ≤ (chosenSchedule I f0 L R).doublings) (s : IpmState I)
    (hs : s.st = (chosenSchedule I f0 L R).stage (.objective k))
    (hinv : IpmInv I (costGrad I.totalCost) ε s) (hΓ : s.Γ ≤ precision R ^ 2) :
    ∃ out : ExitResult I, ExitOK (costGrad I.totalCost) δ s.st.tau out := by
  have hp : (chosenSchedule I f0 L R).Valid (.objective k) := hk
  have hc : ∀ i, s.st.c i = 0 := by rw [hs]; exact fun _ => rfl
  have hξ := chosen_precision_bounds h
  have hR := chosen_exit_scale_bounds h
  have hXsR : ∀ Xs, Center.IsCenter I s.st Xs → ∀ i, 1 / exitScale R ≤ Xs i := by
    intro Xs hXs
    rw [hs] at hXs
    exact chosen_center_lower hf0 hcurv hm h (.objective k) hp hXs
  have hgap : 10000 * (I.m : ℝ) ^ 3 * exitScale R ^ 3 * precision R ≤ δ * s.st.tau / 8 := by
    rw [hs]
    exact chosen_gap_precision hf0 hcurv hδ h (.objective k) hp
  exact linear_exit_exists hcurv w hlin hm hinv hΓ hc hξ.1.le hξ.2 hδ hR.1 hR.2.1
    hR.2.2 hXsR hgap

/-- Stage facts for the chosen schedule with linear costs. -/
-- Sketch: Assemble the explicitly discharged start, stage change, center
-- cost, and exit lemmas.
theorem linear_stageFacts {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (h : DataBounds I f0 L ε δ R) :
    StageFacts (chosenSchedule I f0 L R) (costGrad I.totalCost) (liftStart I f0)
      ε δ (precision R) where
  start := chosen_start_inv hf0 hcurv hm hε0 hε1
  halve k s _hk hs hinv hΓ := chosen_halve_inv hf0 hcurv w hlin hm h k s hs hinv hΓ
  drop s hs hinv hΓ := chosen_drop_inv hf0 hcurv w hlin hm h s hs hinv hΓ
  double k s _hk hs hinv hΓ hG := chosen_double_inv hf0 hcurv w hlin hm hε0 h k s hs hinv hΓ hG
  center_cost p _hp hs _Xs hXs := scheduled_center_cost hcurv hf0 rfl hm hε0 hε1 p hs hXs
  exit k s hk hs hinv hΓ := chosen_linear_exit hf0 hcurv w hlin hm hδ h k hk s hs hinv hΓ

end BlockFlow.Ipm.Driver
