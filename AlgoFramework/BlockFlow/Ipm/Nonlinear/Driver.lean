import BlockFlow.Ipm.Nonlinear.Call
import BlockFlow.Ipm.Driver.HierarchyOracle
import BlockFlow.Ipm.Driver.MarginRun

/-! # An adaptive block IPM driven by accepted saddle iterates

Paper §6. The hierarchy and retry budgets apply to every reachable
call independently of how earlier calls were answered.
-/

namespace BlockFlow.Ipm.Nonlinear

open Engine Driver Loop Start Gen.Curvature
open scoped ENNReal

variable {I : BlockInstance} (d : Problem I)

/-- A solver need only return iterates that pass the saddle residual test. -/
structure Solver (q : ℝ) (overlap t : ℕ) where
  draw : (c : Call d q overlap) → PMF (Option c.Accepted)
  almost : ∀ c, Almost (draw c) (fun out => out ≠ none) (ENNReal.ofReal ((1/4 : ℝ)^t))

namespace Problem

variable {q : ℝ} {L t : ℕ} {δ : ℝ≥0∞} (oracle : BoundedOracle I d.R q L δ)
  (solver : Solver d q L t)

/-- Conditional law of one refinement, together with the sum of
the cut-provider and solver retry risks. -/
noncomputable def boundedStep {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p r s) :
    {law : PMF (RefinementReply (costGrad I.totalCost) d.ε s) //
      Almost law (fun out => out ≠ none) (δ + ENNReal.ofReal ((1 / 4 : ℝ) ^ t))} := by
  let X := (trimState s (multipliers d.R s)).X
  have hx : InRange I d.R X := d.inRange hs (d.trim hs)
  let call (reply : SparseCutReply I X q L) : ActiveCall d q L :=
    ⟨p, r, s, hs, oracle.quality_nonneg, reply⟩
  let next (reply : SparseCutReply I X q L) :=
    (solver.draw (call reply).toCall).map (Option.map (call reply).update)
  have hn : ∀ reply, Almost (next reply) (fun out => out ≠ none)
      (ENNReal.ofReal ((1 / 4 : ℝ) ^ t)) := by
    intro reply
    apply Almost.map
    apply (solver.almost (call reply).toCall).monoOn
    intro x _ h
    cases x with
    | none => exact (h rfl).elim
    | some _ => exact Option.some_ne_none _
  exact ⟨_, refinement_with_preparation (gC := costGrad I.totalCost) (ε := d.ε)
    (s := s) (oracle.draw X hx) (oracle.almost X hx) next hn⟩

/-- The driver actions use conditional sparse replies at bounded points. -/
noncomputable def boundedActions :
    DriverActions d.schedule (costGrad I.totalCost) d.ε d.δ
      (δ + ENNReal.ofReal ((1 / 4 : ℝ) ^ t)) :=
  DriverActions.ofRefinement d.bounds d.facts
    (fun _ _ _ hs => (d.boundedStep oracle solver hs).val)
    (fun _ _ _ hs => (d.boundedStep oracle solver hs).property)

/-- Specialize the solver to the uniform cut quality and overlap. -/
noncomputable abbrev Backend (a : ℕ) :=
  Solver d (cutQuality d.R a) (cutOverlap d.R) (chosenRetries d.R a)

variable {a : ℕ} (b : d.Backend a)

noncomputable def actions :=
  d.boundedActions (hierarchyOracle d.data.two_le d.size a) b

/-- Rebuild the cut hierarchy at every refinement of the scheduled solve. -/
noncomputable def solve : PMF (Option (ExitResult I)) :=
  let service := d.margin
  startLaw d.bounds d.facts ((d.actions b).withMargin d.bounds service)

-- Sketch: Apply the path invariant and the margin-preserving
-- transition theorem to every returned solution in the support.
theorem solve_sound {out : ExitResult I}
    (ho : some out ∈ (d.solve b).support) :
    Solved d.ε d.δ out ∧ Margin (exitMargin d.R) out := by
  let service := d.margin
  let s : ValidState d.schedule (costGrad I.totalCost) d.ε d.δ :=
    ⟨initialState d.schedule (liftStart I d.f0), initial_inv d.bounds d.facts⟩
  exact ⟨runLaw_sound d.bounds d.facts ((d.actions b).withMargin d.bounds service) s ho,
    runLaw_margin d.bounds d.facts (d.actions b) service s trivial ho⟩

-- Sketch: The full cut-construction risk is at most half the
-- target. The explicit logarithmic retry count pays for the rest.
theorem solve_almost :
    Almost (d.solve b)
      (fun out => ∃ sol, out = some sol ∧ Solved d.ε d.δ sol ∧ Margin (exitMargin d.R) sol)
      (ENNReal.ofReal (1 / d.R ^ a)) := by
  let service := d.margin
  have h := startLaw_margin_almost d.bounds d.facts (d.actions b) service
  have he := cutRisk_total (f0 := d.f0) (L := d.L) d.data.two_le a
  have hr := chosenRetries_failure_ennreal (f0 := d.f0) (L := d.L) d.data.two_le a
  have hR : 0 < d.R := zero_lt_two.trans_le d.data.two_le
  apply h.trans
  rw [mul_add]
  apply (add_le_add he hr).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end Problem
end BlockFlow.Ipm.Nonlinear
