import BlockFlow.Ipm.Driver.ChosenSchedule
import BlockFlow.Ipm.StageStart

/-!
# L6: stage-start provider for linear costs

Paper §6, "First stage" and "Changing stage". A3k provides the
cost-specific invariant transfers. This module instantiates their
hypotheses from the scheduled stage facts. The requirement specific
to linear costs is the constant cost gradient in A3k.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop BlockFlow.Ipm.Start BlockFlow.Gen.Curvature Finset

variable {I : BlockInstance}

/-- The chosen initial state satisfies IpmInv. -/
-- Sketch: The first stage is startStage and has StageOK, so apply A3k.start_inv.
theorem chosen_start_inv {f0 : Fin I.m → ℝ} {L ε R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IpmInv I (costGrad I.totalCost) ε
      (startPoint (chosenSchedule I f0 L R) (liftStart I f0)) := by
  let a := chosenSchedule I f0 L R
  have hok := scheduled_stageOK (a := a) hcurv hf0 rfl (.penalty 0)
  rw [a.stage_initial] at hok
  change Center.StageOK I (startStage I f0 L) (costGrad I.totalCost) at hok
  have hi := start_inv hcurv hf0 hε0 hε1 hm rfl hok
  change IpmInv I (costGrad I.totalCost) ε
    ⟨liftStart I f0, fun _ => 0, a.stage (.penalty 0), 9 * I.m⟩
  rw [a.stage_initial]
  exact hi

-- Sketch: The exact-balance tolerance is no larger than 1/100.
private theorem precision_small {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (h : DataBounds I f0 L ε δ R) : 0 ≤ precision R ∧ precision R ≤ 1 / 100 := by
  have hp := chosen_precision_bounds h
  exact ⟨hp.1.le, hp.2.trans (one_div_le_one_div_of_le (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) I.m]))⟩

/-- At the end of a penalty stage, halving c establishes the new invariant. -/
-- Sketch: The old center cost is ≤2ν+1 by center_G_le_start; the new
-- center's old penalty is ≤2ν+1 by scheduled_halve_penalty. Existence
-- and prices follow from StageOK, and the precision bound licenses halve_inv.
theorem chosen_halve_inv {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R) (k : ℕ) (s : IpmState I)
    (hs : s.st = (chosenSchedule I f0 L R).stage (.penalty k))
    (hinv : IpmInv I (costGrad I.totalCost) ε s) (hΓ : s.Γ ≤ precision R ^ 2) :
    IpmInv I (costGrad I.totalCost) ε
      (enterStage (chosenSchedule I f0 L R) (.penalty (k + 1)) s.X s.y) := by
  let a := chosenSchedule I f0 L R
  change s.st = a.stage (.penalty k) at hs
  obtain ⟨⟨U, hU⟩, hprices⟩ := center_facts hinv
  obtain ⟨yU, hyU⟩ := hprices U hU
  have hc0 : ∀ i, 0 ≤ a.initial.c i :=
    fun i => div_nonneg (I.mult_pos i).le ((liftStart_pos hf0) i).le
  have hGU : I.Gval s.st U ≤ 2 * I.nu + 1 := by
    rw [hs] at hU ⊢
    have hok := scheduled_stageOK (a := a) hcurv hf0 rfl (.penalty k)
    exact (center_G_le_start hcurv hf0 (a.stage (.penalty k)) rfl hok.c_nonneg
      (a.penalty_le_initial hc0 k) hok hU).1
  have hstage : a.stage (.penalty (k + 1)) = ⟨s.st.tau, fun i => s.st.c i / 2⟩ := by
    rw [a.stage_halve k, ← hs]
  have hok' := scheduled_stageOK (a := a) hcurv hf0 rfl (.penalty (k + 1))
  rw [hstage] at hok'
  have hV : ∀ V, Center.IsCenter I ⟨s.st.tau, fun i => s.st.c i / 2⟩ V →
      (∃ yV : I.Row → ℝ, ∀ i,
        I.residual (costGrad I.totalCost) ⟨s.st.tau, fun i => s.st.c i / 2⟩ V yV i = 0) ∧
      ∑ i, s.st.c i * V i ≤ 2 * I.nu + 1 := by
    intro V hVc
    refine ⟨Center.center_prices hok' hVc, ?_⟩
    rw [← hstage] at hVc
    rw [hs]
    exact scheduled_halve_penalty hcurv hf0 (a := a) rfl k hVc
  have hξ := precision_small h
  have hnext := halve_inv w hlin hm rfl hξ.1 hξ.2 s hinv hΓ hinv.1.c_nonneg
    hU hyU hGU hok' hV
  change IpmInv I (costGrad I.totalCost) ε
    ⟨s.X, s.y, a.stage (.penalty (k + 1)), 9 * I.m⟩
  rw [hstage]
  exact hnext

/-- At the last penalty stage, dropping c establishes the objective-phase invariant. -/
-- Sketch: The chosen number of halvings bounds the old penalty by one
-- throughout the positive slice, both at the old and the new center.
-- Apply A3k.drop_inv using those bounds and the KKT prices.
theorem chosen_drop_inv {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R) (s : IpmState I)
    (hs : s.st = (chosenSchedule I f0 L R).stage
      (.penalty (chosenSchedule I f0 L R).halvings))
    (hinv : IpmInv I (costGrad I.totalCost) ε s) (hΓ : s.Γ ≤ precision R ^ 2) :
    IpmInv I (costGrad I.totalCost) ε
      (enterStage (chosenSchedule I f0 L R) (.objective 0) s.X s.y) := by
  let a := chosenSchedule I f0 L R
  change s.st = a.stage (.penalty a.halvings) at hs
  obtain ⟨⟨U, hU⟩, hprices⟩ := center_facts hinv
  obtain ⟨yU, hyU⟩ := hprices U hU
  have hcU : ∑ i, s.st.c i * U i ≤ 1 := by
    rw [hs]
    exact chosen_drop_bound hf0 h hU.1 hU.2.1
  have hstage : a.stage (.objective 0) = ⟨s.st.tau, fun _ => 0⟩ := by
    rw [a.stage_drop a.halvings, ← hs]
  have hok' := scheduled_stageOK (a := a) hcurv hf0 rfl (.objective 0)
  rw [hstage] at hok'
  have hV : ∀ V, Center.IsCenter I ⟨s.st.tau, fun _ => 0⟩ V →
      (∃ yV : I.Row → ℝ, ∀ i,
        I.residual (costGrad I.totalCost) ⟨s.st.tau, fun _ => 0⟩ V yV i = 0) ∧
      ∑ i, s.st.c i * V i ≤ 2 * I.nu + 1 := by
    intro V hVc
    refine ⟨Center.center_prices hok' hVc, ?_⟩
    rw [hs]
    exact (chosen_drop_bound hf0 h hVc.1 hVc.2.1).trans
      (by unfold BlockInstance.nu; linarith)
  have hξ := precision_small h
  have hnext := drop_inv w hlin hm rfl hξ.1 hξ.2 s hinv hΓ hinv.1.c_nonneg
    hU hyU hcU hok' hV
  change IpmInv I (costGrad I.totalCost) ε
    ⟨s.X, s.y, a.stage (.objective 0), 9 * I.m⟩
  rw [hstage]
  exact hnext

/-- Doubling τ in the objective phase establishes the new invariant
when the last refinement supplies the stronger cost bound. -/
-- Sketch: c=0 in the objective phase, double the prices, and apply
-- A3k.double_inv with the center existence and KKT price facts.
theorem chosen_double_inv {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (h : DataBounds I f0 L ε δ R)
    (k : ℕ) (s : IpmState I) (hs : s.st = (chosenSchedule I f0 L R).stage (.objective k))
    (hinv : IpmInv I (costGrad I.totalCost) ε s) (hΓ : s.Γ ≤ precision R ^ 2)
    (hG : I.Gval s.st s.X ≤ 40 * I.m / ε) :
    IpmInv I (costGrad I.totalCost) ε
      (enterStage (chosenSchedule I f0 L R) (.objective (k + 1)) s.X (fun r => 2 * s.y r)) := by
  let a := chosenSchedule I f0 L R
  change s.st = a.stage (.objective k) at hs
  obtain ⟨⟨U, hU⟩, hprices⟩ := center_facts hinv
  obtain ⟨yU, hyU⟩ := hprices U hU
  have hc : ∀ i, s.st.c i = 0 := by rw [hs]; exact fun _ => rfl
  have hstage : a.stage (.objective (k + 1)) = ⟨2 * s.st.tau, fun _ => 0⟩ := by
    rw [a.stage_double k, ← hs]
  have hok' := scheduled_stageOK (a := a) hcurv hf0 rfl (.objective (k + 1))
  rw [hstage] at hok'
  have hV : ∀ V, Center.IsCenter I ⟨2 * s.st.tau, fun _ => 0⟩ V →
      ∃ yV : I.Row → ℝ, ∀ i,
        I.residual (costGrad I.totalCost) ⟨2 * s.st.tau, fun _ => 0⟩ V yV i = 0 :=
    fun _ hVc => Center.center_prices hok' hVc
  have hξ := precision_small h
  have hnext := double_inv w hlin hε0 hm rfl hξ.1 hξ.2 s hinv hΓ hc hG hU hyU hok' hV
  change IpmInv I (costGrad I.totalCost) ε
    ⟨s.X, fun r => 2 * s.y r, a.stage (.objective (k + 1)), 9 * I.m⟩
  rw [hstage]
  exact hnext

end BlockFlow.Ipm.Driver
