import BlockFlow.MaxFlow.GridStageEnd

/-!
# L6/L7: hierarchy law with a grid-represented output

The original refinement kernel is retained. The selected stage
end is the exact interpretation of the actual rounded grid
attempt, with its exact test. Supported outputs therefore
retain their common-grid representation.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.Curvature BlockFlow.Ipm.Start
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop

variable (P : Input)

open scoped ENNReal

/-- Use the hierarchy and scalar-solver refinement law with the
deterministic exact-grid stage end. -/
noncomputable def gridActions (F : ℕ) (hF : F ≤ P.capSum)
    (hcap : ∀ e, 0 < P.cap e) (data : P.ExactGridData) (ell : ℕ)
    (hell : ell = scaleBits P.decisionScale) (hd : ExactGridData.Rep P F (100 * ell) data)
    (a : ℕ) :
    DriverActions (P.thresholdProblem F hF hcap).schedule
      (costGrad (P.reduced F hcap).totalCost) 1 (1 / 4)
      (cutRisk P.decisionScale a + ENNReal.ofReal ((1 / 4 : ℝ) ^
        chosenRetries P.decisionScale a)) :=
  let d := P.thresholdProblem F hF hcap
  let base := d.actions (P.reduced_graphSize_le F hF hcap) a
  { refine := base.refine
    refine_almost := base.refine_almost
    stageEnd := fun p s hs =>
      let t := P.gridStageEnd F hF hcap data ell hell hd p s hs
      ⟨t.val, t.property.1⟩ }

/-- The selected stage end preserves the grid representation property. -/
-- Sketch: Extract the second proof in gridStageEnd's contract.
theorem gridActions_stageEnd (F : ℕ) (hF : F ≤ P.capSum)
    (hcap : ∀ e, 0 < P.cap e) (data : P.ExactGridData) (ell : ℕ)
    (hell : ell = scaleBits P.decisionScale) (hd : ExactGridData.Rep P F (100 * ell) data)
    (a : ℕ) (p : Phase) (s : IpmState (P.reduced F hcap))
    (hs : ActiveInv (P.thresholdProblem F hF hcap).schedule
      (costGrad (P.reduced F hcap).totalCost) 1 p 0 s) :
    P.StateGrid (100 * ell) ((P.gridActions F hF hcap data ell hell hd a).stageEnd p s hs).val :=
  (P.gridStageEnd F hF hcap data ell hell hd p s hs).property.2

/-- The exact-grid driver law at one threshold. -/
noncomputable def gridSolveLaw (F : ℕ) (hF : F ≤ P.capSum)
    (hcap : ∀ e, 0 < P.cap e) (data : P.ExactGridData) (ell : ℕ)
    (hell : ell = scaleBits P.decisionScale) (hd : ExactGridData.Rep P F (100 * ell) data)
    (a : ℕ) : PMF (Option (ExitResult (P.reduced F hcap))) :=
  let d := P.thresholdProblem F hF hcap
  startLaw d.bounds d.facts (P.gridActions F hF hcap data ell hell hd a)

/-- Every supported solution is certified, margin-preserving and
represented by an integer numerator on the chosen grid. -/
-- Sketch: Apply the Dynamics soundness theorem and the additional
-- support invariant to the same successful driver path.
theorem gridSolveLaw_sound (F : ℕ) (hF : F ≤ P.capSum)
    (hcap : ∀ e, 0 < P.cap e) (data : P.ExactGridData) (ell : ℕ)
    (hell : ell = scaleBits P.decisionScale) (hd : ExactGridData.Rep P F (100 * ell) data)
    (a : ℕ) {out : ExitResult (P.reduced F hcap)}
    (ho : some out ∈ (P.gridSolveLaw F hF hcap data ell hell hd a).support) :
    Solved 1 (1 / 4) out ∧ Margin (exitMargin P.decisionScale) out ∧
      P.GridRepresentation (100 * ell) out := by
  let d := P.thresholdProblem F hF hcap
  let actions := P.gridActions F hF hcap data ell hell hd a
  let s : ValidState d.schedule (costGrad (P.reduced F hcap).totalCost) 1 (1 / 4) :=
    ⟨initialState d.schedule (liftStart (P.reduced F hcap) d.f0), initial_inv d.bounds d.facts⟩
  exact ⟨runLaw_sound d.bounds d.facts actions s ho,
    runLaw_preserves d.bounds d.facts actions (P.StateGrid (100 * ell))
      (fun _ _ _ => trivial) (P.gridActions_stageEnd F hF hcap data ell hell hd a)
      s trivial ho⟩

/-- The exact-grid driver succeeds with the same common threshold
risk as the original strict hierarchy law. -/
-- Sketch: The deterministic grid stage end adds no failure risk.
-- The cut construction and solver retries each consume at most
-- half of the target allowance.
theorem gridSolveLaw_almost (F : ℕ) (hF : F ≤ P.capSum)
    (hcap : ∀ e, 0 < P.cap e) (data : P.ExactGridData) (ell : ℕ)
    (hell : ell = scaleBits P.decisionScale) (hd : ExactGridData.Rep P F (100 * ell) data)
    (a : ℕ) :
    Almost (P.gridSolveLaw F hF hcap data ell hell hd a)
      (fun out => ∃ sol, out = some sol ∧ Solved 1 (1 / 4) sol ∧
        Margin (exitMargin P.decisionScale) sol ∧ P.GridRepresentation (100 * ell) sol)
      (ENNReal.ofReal (1 / P.decisionScale ^ a)) := by
  let d := P.thresholdProblem F hF hcap
  have h := startLaw_preserves_almost d.bounds d.facts
    (P.gridActions F hF hcap data ell hell hd a) (P.StateGrid (100 * ell))
    (fun _ _ _ => trivial) (P.gridActions_stageEnd F hF hcap data ell hell hd a)
  have he := cutRisk_total (f0 := d.f0) (L := d.L) d.data.two_le a
  have hr := chosenRetries_failure_ennreal (f0 := d.f0) (L := d.L) d.data.two_le a
  have hR : 0 < d.R := zero_lt_two.trans_le d.data.two_le
  apply h.trans
  rw [mul_add]
  apply (add_le_add he hr).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by
    change 1 / d.R ^ a / 2 + 1 / d.R ^ a / 2 = 1 / d.R ^ a
    ring))

end BlockFlow.MaxFlow.Input
