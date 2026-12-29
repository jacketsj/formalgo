import BlockFlow.Ipm.Driver.TotalWork
import BlockFlow.Ipm.Driver.CutDegree
import BlockFlow.Ipm.Driver.LinearProblem

/-!
# L6: aggregate core work with the hierarchy cut provider

The actual hierarchy requests have uniform quality q≤Q(a)·ℓ¹⁷
and overlap ≤112ℓ, where ℓ=scaleBits R. The polynomial envelopes
of CutDegree discharge the scalar precision estimates. Substitute
the polylogarithmic bounds into the sparse trim/solver budget:
the three overlap powers and the quality factor add twenty
powers of ℓ to its previous logarithmic exponent of nine.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Ipm.Loop BlockFlow.Ipm.PriceRep

variable {I : BlockInstance}

/-- Explicit constant in the hierarchy driver's core-work estimate. -/
noncomputable def hierarchyCoreConstant (a : ℕ) : ℝ :=
  4000 * (3120 + solveCostConstant (cutDegree a) * (a + 15)) *
    113 ^ 3 * ((qualityFactor a : ℝ) + 1)

/-- The numerical sparse solver factor is nonnegative. -/
-- Sketch: Every coefficient of the two formulas is nonnegative.
theorem solveCostConstant_nonneg (k : ℕ) : 0 ≤ solveCostConstant k := by
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hk115 : 0 ≤ (k : ℝ) + 115 := by linarith
  have hI : 0 ≤ iterationConstant k := by
    unfold iterationConstant
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hk115 4)) (by linarith)
  unfold solveCostConstant
  exact mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg (by norm_num) hk115)
      (mul_nonneg (by linarith) (by linarith)))

/-- The aggregate hierarchy core coefficient is nonnegative. -/
-- Sketch: The constituent solver and cut-quality factors are nonnegative.
theorem hierarchyCoreConstant_nonneg (a : ℕ) : 0 ≤ hierarchyCoreConstant a := by
  unfold hierarchyCoreConstant
  have hA : 0 ≤ (a : ℝ) + 15 := by positivity
  have hQ : 0 ≤ (qualityFactor a : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) (by norm_num)
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num)
      (add_nonneg (by norm_num) (mul_nonneg (solveCostConstant_nonneg _) hA)))
      (by norm_num)) hQ

/-- The actual prepared call uses the polynomial precision caps of
CutDegree and fits the uniform trim plus solver budget. -/
-- Sketch: Apply preparedLinearCall_cost_le to the fixed hierarchy quality
-- and overlap. Add the verified trimming budget.
theorem LinearProblem.prepared_hierarchy_core_le (d : LinearProblem I)
    (hsize : (I.n + I.m : ℝ) ≤ d.R) (a hCost : ℕ)
    {phase : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase r s)
    {lam : Fin I.J → ℝ} (hlam : TrimOK s lam)
    (cuts : List (Finset (Fin (I.n + I.m))))
    (hcuts : Gen.CutCoords.SparseGuarantee (splitGraph I.G)
      (splitWeights I (trimState s lam).X) cuts (cutQuality d.R a) (cutOverlap d.R)) :
    let c := prepareLinearCall d.curvature d.edges d.eps_pos d.eps_le d.w d.linear
      d.singleton hs hlam cuts (by linarith [cutQuality_one d.R a]) hcuts
    3120 * (I.m : ℝ) * scaleBits d.R + (c.solveCost (chosenRetries d.R a) hCost : ℝ) ≤
      coreActionBudget d.R (cutQuality d.R a) d.L d.ε (cutOverlap d.R) hCost a
        (cutDegree a) I := by
  let c := prepareLinearCall d.curvature d.edges d.eps_pos d.eps_le d.w d.linear
    d.singleton hs hlam cuts (by linarith [cutQuality_one d.R a]) hcuts
  have hsolve := preparedLinearCall_cost_le d.curvature d.edges d.eps_pos d.eps_le d.data hsize
    d.w d.linear d.singleton hs hlam cuts (by linarith [cutQuality_one d.R a]) hcuts
    (cutQuality_pow d.data.two_le a) (cutOverlap_pow d.data.two_le a)
    (chosenRetries d.R a) hCost
  unfold coreActionBudget
  exact add_le_add le_rfl hsolve

/-- The total hierarchy IPM core allowance is near-linear in size,
with explicit quality, overlap and scalar precision factors. -/
-- Sketch: total_core_budget gives ℓ⁹ before substituting q and overlap.
-- Since ℓ≥1, q+1≤(Q+1)ℓ¹⁷ and overlap+1≤113ℓ.
theorem hierarchy_core_budget {f0 : Fin I.m → ℝ} {L ε R : ℝ}
    (hR : 2 ≤ R) (hL : 1 ≤ L) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (a hCost : ℕ) :
    (actionLimit (chosenSchedule I f0 L R) : ℝ) *
        coreActionBudget R (cutQuality R a) L ε (cutOverlap R) hCost a (cutDegree a) I ≤
      hierarchyCoreConstant a * ((hCost : ℝ) + 1) * (I.n + I.m) *
        (L / Real.sqrt ε) * (scaleBits R : ℝ) ^ 29 := by
  let b : ℝ := scaleBits R
  let C := 4000 * (3120 + solveCostConstant (cutDegree a) * ((a : ℝ) + 15))
  have hb : 1 ≤ b := by
    change 1 ≤ (scaleBits R : ℝ)
    exact_mod_cast (show 1 ≤ scaleBits R from scaleBits_pos hR)
  have ho0 : (cutOverlap R : ℝ) ≤ 112 * b := by
    change (cutOverlap R : ℝ) ≤ 112 * (scaleBits R : ℝ)
    exact_mod_cast cutOverlap_le hR
  have ho : (cutOverlap R : ℝ) + 1 ≤ 113 * b := by linarith
  have hq0 := cutQuality_le hR a
  have hq : cutQuality R a + 1 ≤ ((qualityFactor a : ℝ) + 1) * b ^ 17 := by
    have hb17 := one_le_pow₀ hb (n := 17)
    nlinarith only [hq0, hb17]
  have hqPos : 0 ≤ cutQuality R a := by linarith [cutQuality_one R a]
  have hL0 : 0 ≤ L := by linarith
  have hC : 0 ≤ C := mul_nonneg (by norm_num)
    (add_nonneg (by norm_num) (mul_nonneg (solveCostConstant_nonneg _) (by positivity)))
  calc
    _ ≤ C * ((hCost : ℝ) + 1) * (I.n + I.m) * ((cutOverlap R : ℝ) + 1) ^ 3 *
        (cutQuality R a + 1) * (L / Real.sqrt ε) * b ^ 9 :=
      total_core_budget hR hqPos hL hε0 hε1 (cutOverlap R) hCost a (cutDegree a)
    _ ≤ C * ((hCost : ℝ) + 1) * (I.n + I.m) * (113 * b) ^ 3 *
        (((qualityFactor a : ℝ) + 1) * b ^ 17) * (L / Real.sqrt ε) * b ^ 9 := by
      have ho3 := pow_le_pow_left₀ (show 0 ≤ (cutOverlap R : ℝ) + 1 by positivity) ho 3
      have hs : 0 ≤ C * ((hCost : ℝ) + 1) * (I.n + I.m) :=
        mul_nonneg (mul_nonneg hC (by positivity)) (by positivity)
      have hh := mul_le_mul
        (mul_le_mul_of_nonneg_left ho3 hs) hq (by linarith)
        (mul_nonneg hs (pow_nonneg (mul_nonneg (by norm_num) (by linarith)) 3))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh (div_nonneg hL0 (Real.sqrt_nonneg _)))
        (pow_nonneg (by linarith) 9)
    _ = _ := by unfold hierarchyCoreConstant C b; ring

/-- The core allowance for a bundled hierarchy solve. -/
-- Sketch: Apply hierarchy_core_budget with the LinearProblem hypotheses.
theorem LinearProblem.hierarchy_core_budget (d : LinearProblem I) (a hCost : ℕ) :
    (actionLimit d.schedule : ℝ) *
        coreActionBudget d.R (cutQuality d.R a) d.L d.ε (cutOverlap d.R)
          hCost a (cutDegree a) I ≤
      hierarchyCoreConstant a * ((hCost : ℝ) + 1) * (I.n + I.m) *
        (d.L / Real.sqrt d.ε) * (scaleBits d.R : ℝ) ^ 29 :=
  BlockFlow.Ipm.Driver.hierarchy_core_budget d.data.two_le d.curvature.1 d.eps_pos d.eps_le a hCost

end BlockFlow.Ipm.Driver
