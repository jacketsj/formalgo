import BlockFlow.Ipm.Driver.LinearActions
import BlockFlow.Ipm.Driver.LinearFacts
import BlockFlow.Ipm.Driver.RandomRun
import BlockFlow.Ipm.Driver.Retry

/-!
# L6: linear-cost IPM correctness with an explicit failure budget

Paper §6, proof of Theorem 1.1. Instantiate the numerical stage schedule
and the mathematical stage-facts provider, then compose the actual
linear refinement law with valid stage-end transitions. The resulting
law returns feasible flows with the stated cost approximation. The
conditional sparse-cut failure risk and the explicit solver tape
failure risk are summed over the rank budget. This is the mathematical
provider of L6 for singleton cost blocks.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Start BlockFlow.Gen.Curvature Engine
open scoped ENNReal

variable {I : BlockInstance}

/-- Mathematical linear-cost driver, using the given conditional cut oracle
and t solver trials per refinement. -/
noncomputable def linearIpmLaw {f0 : Fin I.m → ℝ} {L ε δ R q : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    (hb : Function.Bijective I.block) (h : DataBounds I f0 L ε δ R)
    {overlap : ℕ} {cutRisk : ℝ≥0∞} (oracle : CutOracle I q overlap cutRisk) (t : ℕ) :
    PMF (Option (ExitResult I)) :=
  let bounds := chosen_schedule_bounds hf0 hcurv hm hε0 hε1 hδ h
  let facts := linear_stageFacts hf0 hcurv w hlin hm hε0 hε1 hδ h
  startLaw bounds facts (linearActions hcurv hG hm w hlin hb bounds facts oracle t)

/-- The linear driver returns a feasible approximate solution with failure
risk bounded by the action count times the conditional risk. -/
-- Sketch: Instantiate the generic startLaw_almost with the linear actions
-- and the fully discharged stage facts.
theorem linearIpmLaw_almost {f0 : Fin I.m → ℝ} {L ε δ R q : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    (hb : Function.Bijective I.block) (h : DataBounds I f0 L ε δ R)
    {overlap : ℕ} {cutRisk : ℝ≥0∞} (oracle : CutOracle I q overlap cutRisk) (t : ℕ) :
    Almost (linearIpmLaw hf0 hcurv hG hm hε0 hε1 hδ w hlin hb h oracle t)
      (fun out => ∃ sol, out = some sol ∧ Solved ε δ sol)
      ((actionLimit (chosenSchedule I f0 L R) : ℝ≥0∞) *
        (cutRisk + ENNReal.ofReal ((1 / 4 : ℝ) ^ t))) := by
  let bounds := chosen_schedule_bounds hf0 hcurv hm hε0 hε1 hδ h
  let facts := linear_stageFacts hf0 hcurv w hlin hm hε0 hε1 hδ h
  exact startLaw_almost bounds facts (linearActions hcurv hG hm w hlin hb bounds facts oracle t)

/-- Every returned result of the linear driver, on its distribution's
support, satisfies the approximation guarantee. -/
-- Sketch: The exact acceptance test and the step invariant make the
-- returned state valid; apply runLaw_sound.
theorem linearIpmLaw_sound {f0 : Fin I.m → ℝ} {L ε δ R q : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    (hb : Function.Bijective I.block) (h : DataBounds I f0 L ε δ R)
    {overlap : ℕ} {cutRisk : ℝ≥0∞} (oracle : CutOracle I q overlap cutRisk) (t : ℕ)
    {out : ExitResult I}
    (hout : some out ∈
      (linearIpmLaw hf0 hcurv hG hm hε0 hε1 hδ w hlin hb h oracle t).support) :
    Solved ε δ out := by
  let bounds := chosen_schedule_bounds hf0 hcurv hm hε0 hε1 hδ h
  let facts := linear_stageFacts hf0 hcurv w hlin hm hε0 hε1 hδ h
  exact runLaw_sound bounds facts (linearActions hcurv hG hm w hlin hb bounds facts oracle t)
    ⟨initialState (chosenSchedule I f0 L R) (liftStart I f0), initial_inv bounds facts⟩ hout

/-- The linear IPM solves the approximation problem with probability at
least 1−R⁻ᶜ using the explicit logarithmic retry length, provided the
conditional cut oracle risk fits its half of the total budget. -/
-- Sketch: Use linearIpmLaw_almost; chosenRetries_failure_ennreal bounds
-- the sum of solver risks, and the supplied cut risk consumes the other half.
theorem linearIpmLaw_target {f0 : Fin I.m → ℝ} {L ε δ R q : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    (hb : Function.Bijective I.block) (h : DataBounds I f0 L ε δ R)
    {overlap : ℕ} {cutRisk : ℝ≥0∞} (oracle : CutOracle I q overlap cutRisk)
    (c : ℕ) (hRisk : (actionLimit (chosenSchedule I f0 L R) : ℝ≥0∞) * cutRisk ≤
      ENNReal.ofReal ((1 / R ^ c) / 2)) :
    Almost (linearIpmLaw hf0 hcurv hG hm hε0 hε1 hδ w hlin hb h oracle (chosenRetries R c))
      (fun out => ∃ sol, out = some sol ∧ Solved ε δ sol) (ENNReal.ofReal (1 / R ^ c)) := by
  have halmost := linearIpmLaw_almost hf0 hcurv hG hm hε0 hε1 hδ w hlin hb h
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
