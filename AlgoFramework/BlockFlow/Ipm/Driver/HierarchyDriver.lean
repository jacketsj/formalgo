import BlockFlow.Ipm.Driver.BoundedActions
import BlockFlow.Ipm.Driver.HierarchyOracle
import BlockFlow.Ipm.Driver.MarginRun

/-!
# L6: strict linear IPM law with an internal cut provider

Paper §6 with D26. The fixed schedule controls the range of every
cut request. Supply the hierarchy oracle to those requests and
charge the per-action risk of cut construction and solver retries.
-/

namespace BlockFlow.Ipm.Driver.LinearProblem

open Engine BlockFlow.Ipm.Start BlockFlow.Gen.Curvature
open scoped ENNReal

variable {I : BlockInstance} (d : LinearProblem I)

/-- The cut oracle is rebuilt for the current weighting at each
refinement, with common quality, overlap and error bounds. -/
noncomputable def actions (hs : (I.n + I.m : ℝ) ≤ d.R) (a : ℕ) :=
  d.boundedActions (hierarchyOracle d.data.two_le hs a) (chosenRetries d.R a)

/-- Model law from trimming, hierarchy construction, the scalar
solver and the margin-preserving exact exit service. -/
noncomputable def solve (hs : (I.n + I.m : ℝ) ≤ d.R) (a : ℕ) : PMF (Option (ExitResult I)) :=
  let service := chosen_marginService d.feasible d.curvature d.w d.linear d.edges d.delta_pos d.data
  startLaw d.bounds d.facts ((d.actions hs a).withMargin d.bounds service)

-- Sketch: Apply the path invariant and the margin-preserving
-- transition theorem to every returned solution in the support.
theorem solve_sound (hs : (I.n + I.m : ℝ) ≤ d.R) (a : ℕ) {out : ExitResult I}
    (ho : some out ∈ (d.solve hs a).support) :
    Solved d.ε d.δ out ∧ Margin (exitMargin d.R) out := by
  let service := chosen_marginService d.feasible d.curvature d.w d.linear d.edges d.delta_pos d.data
  let s : ValidState d.schedule (costGrad I.totalCost) d.ε d.δ :=
    ⟨initialState d.schedule (liftStart I d.f0), initial_inv d.bounds d.facts⟩
  exact ⟨runLaw_sound d.bounds d.facts ((d.actions hs a).withMargin d.bounds service) s ho,
    runLaw_margin d.bounds d.facts (d.actions hs a) service s trivial ho⟩

-- Sketch: The full cut-construction risk is at most half the
-- target. The explicit logarithmic retry count pays for the rest.
theorem solve_almost (hs : (I.n + I.m : ℝ) ≤ d.R) (a : ℕ) :
    Almost (d.solve hs a)
      (fun out => ∃ sol, out = some sol ∧ Solved d.ε d.δ sol ∧ Margin (exitMargin d.R) sol)
      (ENNReal.ofReal (1 / d.R ^ a)) := by
  let service := chosen_marginService d.feasible d.curvature d.w d.linear d.edges d.delta_pos d.data
  have h := startLaw_margin_almost d.bounds d.facts (d.actions hs a) service
  have he := cutRisk_total (f0 := d.f0) (L := d.L) d.data.two_le a
  have hr := chosenRetries_failure_ennreal (f0 := d.f0) (L := d.L) d.data.two_le a
  have hR : 0 < d.R := zero_lt_two.trans_le d.data.two_le
  apply h.trans
  rw [mul_add]
  apply (add_le_add he hr).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end BlockFlow.Ipm.Driver.LinearProblem
