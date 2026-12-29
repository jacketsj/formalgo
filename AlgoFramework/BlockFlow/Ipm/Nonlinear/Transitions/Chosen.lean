import BlockFlow.Ipm.Nonlinear.Transitions.Invariant
import BlockFlow.Ipm.Nonlinear.Transitions.Scale

/-! # Nonlinear stage-start provider for the existing schedule

Instantiate the three refinement-invariant transitions with the
chosen stage sequence and its original precision. The exact
center budgets follow from §6's center estimates. The objective
doubling uses the public doubling cap, independently of previous
certificate success or failure.
-/
namespace BlockFlow.Ipm.Nonlinear

open BlockFlow Finset Gen Gen.Curvature Driver Start Loop
variable {I : BlockInstance}

-- Sketch: The original penalty dominates every scheduled penalty.
-- Apply the center estimate at the initial feasible point.
private theorem penalty_center_cost {f0 : Fin I.m → ℝ} {L R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (k : ℕ) {U : I.Coord → ℝ}
    (hU : Center.IsCenter I ((chosenSchedule I f0 L R).stage (.penalty k)) U) :
    I.Gval ((chosenSchedule I f0 L R).stage (.penalty k)) U ≤ 2 * I.nu + 1 := by
  let a := chosenSchedule I f0 L R
  have hc0 : ∀ i, 0 ≤ a.initial.c i :=
    fun i => div_nonneg (I.mult_pos i).le ((liftStart_pos hf0) i).le
  have hok := scheduled_stageOK (a := a) hcurv hf0 rfl (.penalty k)
  exact (center_G_le_start hcurv hf0 (a.stage (.penalty k)) rfl hok.c_nonneg
    (a.penalty_le_initial hc0 k) hok hU).1

-- Sketch: The scheduled old/new centers satisfy the original and
-- halved penalty budgets. The explicit chosen precision absorbs
-- their nonlinear gradient change by one unit.
theorem chosen_halve_inv {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R) (k : ℕ) (s : IpmState I)
    (hs : s.st = (chosenSchedule I f0 L R).stage (.penalty k))
    (hinv : IpmInv I (costGrad I.totalCost) ε s) (hΓ : s.Γ ≤ precision R ^ 2) :
    IpmInv I (costGrad I.totalCost) ε
      (enterStage (chosenSchedule I f0 L R) (.penalty (k + 1)) s.X s.y) := by
  let a := chosenSchedule I f0 L R
  change s.st = a.stage (.penalty k) at hs
  obtain ⟨U, hU⟩ := (center_facts hinv).1
  have hGU : I.Gval s.st U ≤ 2 * I.nu + 1 := by
    rw [hs] at hU ⊢
    exact penalty_center_cost hf0 hcurv k hU
  have hstage : a.stage (.penalty (k + 1)) = ⟨s.st.tau, fun i => s.st.c i / 2⟩ := by
    rw [a.stage_halve k, ← hs]
  have hV : ∀ V, Center.IsCenter I ⟨s.st.tau, fun i => s.st.c i / 2⟩ V →
      ∑ i, s.st.c i * V i ≤ 2 * I.nu + 1 := by
    intro V hVc
    rw [← hstage] at hVc
    rw [hs]
    exact scheduled_halve_penalty hcurv hf0 (a := a) rfl k hVc
  have hν : 0 ≤ I.nu := by unfold BlockInstance.nu; positivity
  have hp := Transitions.chosen_penalty_margin hcurv h
    (M := (2 * I.nu + 1) / 2) (by linarith) (by linarith)
  have hξ := Transitions.chosen_precision_small h
  have hnext := Transitions.halve_inv hcurv hm hξ.1 hξ.2 s hinv hΓ hU hGU hV hp
  change IpmInv I (costGrad I.totalCost) ε ⟨s.X, s.y, a.stage (.penalty (k + 1)), 9 * I.m⟩
  rw [hstage]
  exact hnext

-- Sketch: At the final scheduled penalty the converged penalty is
-- at most one throughout the positive slice, applying to both
-- centers. The same chosen precision covers the nonlinear jump.
theorem chosen_drop_inv {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R) (s : IpmState I)
    (hs : s.st = (chosenSchedule I f0 L R).stage (.penalty (chosenSchedule I f0 L R).halvings))
    (hinv : IpmInv I (costGrad I.totalCost) ε s) (hΓ : s.Γ ≤ precision R ^ 2) :
    IpmInv I (costGrad I.totalCost) ε
      (enterStage (chosenSchedule I f0 L R) (.objective 0) s.X s.y) := by
  let a := chosenSchedule I f0 L R
  change s.st = a.stage (.penalty a.halvings) at hs
  obtain ⟨U, hU⟩ := (center_facts hinv).1
  have hGU : I.Gval s.st U ≤ 2 * I.nu + 1 := by
    rw [hs] at hU ⊢
    exact penalty_center_cost hf0 hcurv a.halvings hU
  have hcU : ∑ i, s.st.c i * U i ≤ 1 := by
    rw [hs]
    exact chosen_drop_bound hf0 h hU.1 hU.2.1
  have hstage : a.stage (.objective 0) = ⟨s.st.tau, fun _ => 0⟩ := by
    rw [a.stage_drop a.halvings, ← hs]
  have hV : ∀ V, Center.IsCenter I ⟨s.st.tau, fun _ => 0⟩ V → ∑ i, s.st.c i * V i ≤ 1 := by
    intro V hVc
    rw [hs]
    exact chosen_drop_bound hf0 h hVc.1 hVc.2.1
  have hν : 0 ≤ I.nu := by unfold BlockInstance.nu; positivity
  have hp := Transitions.chosen_penalty_margin hcurv h (M := 1) (by norm_num) (by linarith)
  have hξ := Transitions.chosen_precision_small h
  have hnext := Transitions.drop_inv hcurv hm hξ.1 hξ.2 s hinv hΓ hU hGU hcU hV hp
  change IpmInv I (costGrad I.totalCost) ε ⟨s.X, s.y, a.stage (.objective 0), 9 * I.m⟩
  rw [hstage]
  exact hnext

-- Sketch: At any legal objective doubling, the scheduled τ cap
-- supplies a polynomial center-cost envelope. Apply the uniform
-- precision margin and the post-refinement actual cost allowance.
theorem chosen_double_inv {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (hε : 0 < ε) (h : DataBounds I f0 L ε δ R)
    (k : ℕ) (hk : k < (chosenSchedule I f0 L R).doublings) (s : IpmState I)
    (hs : s.st = (chosenSchedule I f0 L R).stage (.objective k))
    (hinv : IpmInv I (costGrad I.totalCost) ε s) (hΓ : s.Γ ≤ precision R ^ 2)
    (hG : I.Gval s.st s.X ≤ 40 * I.m / ε) :
    IpmInv I (costGrad I.totalCost) ε
      (enterStage (chosenSchedule I f0 L R) (.objective (k + 1)) s.X (fun r => 2 * s.y r)) := by
  let a := chosenSchedule I f0 L R
  change s.st = a.stage (.objective k) at hs
  obtain ⟨U, hU⟩ := (center_facts hinv).1
  have hGU : I.Gval s.st U ≤ dyadicScale R ^ 14 := by
    rw [hs] at hU ⊢
    exact Transitions.chosen_objective_envelope hf0 hcurv h k hk.le hU
  have hc : ∀ i, s.st.c i = 0 := by rw [hs]; exact fun _ => rfl
  have hstage : a.stage (.objective (k + 1)) = ⟨2 * s.st.tau, fun _ => 0⟩ := by
    rw [a.stage_double k, ← hs]
  have hp := Transitions.chosen_double_margin hcurv h
  have hξ := Transitions.chosen_precision_small h
  have hnext := Transitions.double_inv hcurv hm hε hξ.1 hξ.2 s hinv hΓ hc hG hU hGU hp
  change IpmInv I (costGrad I.totalCost) ε
    ⟨s.X, fun r => 2 * s.y r, a.stage (.objective (k + 1)), 9 * I.m⟩
  rw [hstage]
  exact hnext

end BlockFlow.Ipm.Nonlinear
