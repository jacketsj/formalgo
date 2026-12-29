import BlockFlow.Ipm.Driver.LinearDriver
import BlockFlow.Ipm.Driver.MarginRun

/-!
# L6/L7: linear driver with an explicit strict-feasibility guarantee

The stage and refinement schedules coincide with the linear driver.
Select the exact balance and certificate service with the uniform
margin provided by A3e1. Every successful return is suitable for
dyadic rounding; the failure probability is the same as in L6.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Start BlockFlow.Gen.Curvature Engine
open scoped ENNReal

variable {I : BlockInstance}

/-- Linear IPM with a deterministic margin-preserving exit service. -/
noncomputable def strictLinearIpmLaw {f0 : Fin I.m → ℝ} {L ε δ R q : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    (hb : Function.Bijective I.block) (h : DataBounds I f0 L ε δ R)
    {overlap : ℕ} {cutRisk : ℝ≥0∞} (oracle : CutOracle I q overlap cutRisk) (t : ℕ) :
    PMF (Option (ExitResult I)) :=
  let bounds := chosen_schedule_bounds hf0 hcurv hm hε0 hε1 hδ h
  let facts := linear_stageFacts hf0 hcurv w hlin hm hε0 hε1 hδ h
  let service := chosen_marginService hf0 hcurv w hlin hm hδ h
  let actions := linearActions hcurv hG hm w hlin hb bounds facts oracle t
  startLaw bounds facts (actions.withMargin bounds service)

/-- The successful return event includes both the approximation
guarantee and the uniform exit margin. -/
-- Sketch: Instantiate startLaw_margin_almost using the chosen margin service.
theorem strictLinearIpmLaw_almost {f0 : Fin I.m → ℝ} {L ε δ R q : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    (hb : Function.Bijective I.block) (h : DataBounds I f0 L ε δ R)
    {overlap : ℕ} {cutRisk : ℝ≥0∞} (oracle : CutOracle I q overlap cutRisk) (t : ℕ) :
    Almost (strictLinearIpmLaw hf0 hcurv hG hm hε0 hε1 hδ w hlin hb h oracle t)
      (fun out => ∃ sol, out = some sol ∧ Solved ε δ sol ∧ Margin (exitMargin R) sol)
      ((actionLimit (chosenSchedule I f0 L R) : ℝ≥0∞) *
        (cutRisk + ENNReal.ofReal ((1 / 4 : ℝ) ^ t))) := by
  let bounds := chosen_schedule_bounds hf0 hcurv hm hε0 hε1 hδ h
  let facts := linear_stageFacts hf0 hcurv w hlin hm hε0 hε1 hδ h
  let service := chosen_marginService hf0 hcurv w hlin hm hδ h
  exact startLaw_margin_almost bounds facts
    (linearActions hcurv hG hm w hlin hb bounds facts oracle t) service

/-- Every supported return has the approximation guarantee and margin. -/
-- Sketch: The original invariant yields Solved and the stronger selected
-- exit yields runLaw_margin.
theorem strictLinearIpmLaw_sound {f0 : Fin I.m → ℝ} {L ε δ R q : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    (hb : Function.Bijective I.block) (h : DataBounds I f0 L ε δ R)
    {overlap : ℕ} {cutRisk : ℝ≥0∞} (oracle : CutOracle I q overlap cutRisk) (t : ℕ)
    {out : ExitResult I}
    (ho : some out ∈
      (strictLinearIpmLaw hf0 hcurv hG hm hε0 hε1 hδ w hlin hb h oracle t).support) :
    Solved ε δ out ∧ Margin (exitMargin R) out := by
  let bounds := chosen_schedule_bounds hf0 hcurv hm hε0 hε1 hδ h
  let facts := linear_stageFacts hf0 hcurv w hlin hm hε0 hε1 hδ h
  let service := chosen_marginService hf0 hcurv w hlin hm hδ h
  let actions := linearActions hcurv hG hm w hlin hb bounds facts oracle t
  let s : ValidState (chosenSchedule I f0 L R) (costGrad I.totalCost) ε δ :=
    ⟨initialState (chosenSchedule I f0 L R) (liftStart I f0), initial_inv bounds facts⟩
  exact ⟨runLaw_sound bounds facts (actions.withMargin bounds service) s ho,
    runLaw_margin bounds facts actions service s trivial ho⟩

/-- With the logarithmic retry length, the whole strict solution
event fails with probability at most R⁻ᶜ. -/
-- Sketch: Sum the cut risk and the retry risk over the action limit.
theorem strictLinearIpmLaw_target {f0 : Fin I.m → ℝ} {L ε δ R q : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    (hb : Function.Bijective I.block) (h : DataBounds I f0 L ε δ R)
    {overlap : ℕ} {cutRisk : ℝ≥0∞} (oracle : CutOracle I q overlap cutRisk)
    (c : ℕ) (hRisk : (actionLimit (chosenSchedule I f0 L R) : ℝ≥0∞) * cutRisk ≤
      ENNReal.ofReal ((1 / R ^ c) / 2)) :
    Almost (strictLinearIpmLaw hf0 hcurv hG hm hε0 hε1 hδ w hlin hb h oracle (chosenRetries R c))
      (fun out => ∃ sol, out = some sol ∧ Solved ε δ sol ∧ Margin (exitMargin R) sol)
      (ENNReal.ofReal (1 / R ^ c)) := by
  have halmost := strictLinearIpmLaw_almost hf0 hcurv hG hm hε0 hε1 hδ w hlin hb h
    oracle (chosenRetries R c)
  apply halmost.trans
  rw [mul_add]
  have hsolve := chosenRetries_failure_ennreal (f0 := f0) (L := L) h.two_le c
  have hR0 : 0 < R := by linarith [h.two_le]
  calc
    (actionLimit (chosenSchedule I f0 L R) : ℝ≥0∞) * cutRisk +
      (actionLimit (chosenSchedule I f0 L R) : ℝ≥0∞) *
        ENNReal.ofReal ((1 / 4 : ℝ) ^ chosenRetries R c) ≤
          ENNReal.ofReal ((1 / R ^ c) / 2) + ENNReal.ofReal ((1 / R ^ c) / 2) :=
      add_le_add hRisk hsolve
    _ = ENNReal.ofReal (1 / R ^ c) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end BlockFlow.Ipm.Driver
