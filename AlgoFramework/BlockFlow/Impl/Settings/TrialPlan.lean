import BlockFlow.Impl.Settings.TrialPrecision

/-!
# Full charged rational scalar-plan construction

Compose the actual geometry, range, gap, stopping-count, and final
precision plans. The numerical fields of the result are exactly
the existing public scalar-plan formulas at the represented parameters.
-/

namespace BlockFlow.Impl.Settings

open Engine BlockFlow.Gen BlockFlow.Algo BlockFlow.Rbcd BlockFlow.Rbcd.Budget

/-- Actual charged trial-plan computation from the retained
integer geometry and rational refinement parameters. -/
def trialPlan (g : TrialGeometry) (p : ParameterData) : Charged TrialCounts :=
  let r := rangePlan g p
  let ζ := gapPlan g p r.value
  let a := iterationPlan g p r.value ζ.value
  let t := finishTrialPlan g p r.value a.value
  ⟨t.value, r.cost + (ζ.cost + (a.cost + t.cost))⟩

/-- Assemble the public scalar plan from exact intermediate formulas. -/
-- Sketch: Substitute the exact range, gap and iteration certificates.
theorem assembledTrial_model (g : TrialGeometry) (p : ParameterData)
    (r : TrialRange) (ζ : Fraction) (a : TrialIteration)
    (hr : r.Rep g p) (ha : a.Rep g p r ζ) (hz : ζ.model = modelGap g p) :
    (finishTrialPlan g p r a).value.model g p =
      (g.publicData p).settings g.U g.mass p.eta.model g.lo.model g.hi.model := by
  rw [finishTrialPlan_model g p r a ζ hr ha, ha.error_eq, ha.K_eq, hr.up_eq, hr.down_eq]
  have hY : r.Y.model = 2 * (1 + (g.publicData p).bound g.cutoff) := by
    simp only [TrialRange.Y, Fraction.model_mul, Fraction.model_add, Fraction.model_nat,
      Nat.cast_ofNat, Nat.cast_one, hr.bound_eq]
  rw [hY, hz, g.cutoff_model, g.rate_model]
  simp only [modelGap, PublicPlan.settings, TrialGeometry.publicData, g.cutoff_model]

set_option maxHeartbeats 1200000 in
-- The result has a deeply nested integer-plan value.
/-- The actual trial planner returns the public scalar-plan values. -/
-- Sketch: Apply the mathematical assembly theorem to the actual
-- intermediate results of the charged computations.
theorem trialPlan_model (g : TrialGeometry) (p : ParameterData) :
    (trialPlan g p).value.model g p =
      (g.publicData p).settings g.U g.mass p.eta.model g.lo.model g.hi.model := by
  let r := (rangePlan g p).value
  let ζ := (gapPlan g p r).value
  let a := (iterationPlan g p r ζ).value
  have h : (finishTrialPlan g p r a).value.model g p =
      (g.publicData p).settings g.U g.mass p.eta.model g.lo.model g.hi.model :=
    assembledTrial_model g p r ζ a (rangePlan_rep g p)
      (iterationPlan_rep g p r ζ) (gapPlan_model g p r (rangePlan_rep g p))
  simpa only [trialPlan, r, ζ, a] using h

/-- Add the four abstract phase allowances. -/
private theorem trialWork_sum {A B C D up down halves bits bis : ℕ}
    (hA : A ≤ 64 + 4 * up + 6 * down)
    (hB : B = 80)
    (hC : C ≤ 62 + 2 * halves)
    (hD : D ≤ 77 + 2 * bits + 2 * bis) :
    A + (B + (C + D)) ≤ 283 + 4 * up + 6 * down +
      2 * halves + 2 * bits + 2 * bis := by omega

set_option maxHeartbeats 800000 in
-- The concrete plan contains fixed arithmetic blocks.
/-- The complete actual plan's work is linear in the five computed
logarithmic quantities, independently of its iteration count. -/
-- Sketch: Add the previously metered range, fixed gap arithmetic,
-- geometric count and final precision computations.
theorem trialPlan_cost (g : TrialGeometry) (p : ParameterData) :
    let t := (trialPlan g p).value
    (trialPlan g p).cost ≤ 283 + 4 * t.up + 6 * t.down +
      2 * t.halves + 2 * t.bits + 2 * t.bis := by
  let r := (rangePlan g p).value
  let ζ := (gapPlan g p r).value
  let a := (iterationPlan g p r ζ).value
  unfold trialPlan
  exact trialWork_sum (rangePlan_cost g p) (show (gapPlan g p r).cost = 80 from rfl)
    (iterationPlan_cost g p r ζ) (finishTrialPlan_cost g p r a)

end BlockFlow.Impl.Settings
