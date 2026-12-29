import BlockFlow.Ipm.Driver.DataBounds
import BlockFlow.Gen.Dyadic

/-!
# L6: explicit stage counts and accuracy

Paper §6 takes a sufficient number of penalty halvings, objective
scale doublings and accuracy refinements. For B the dyadic enlargement
of the input scale R, the following conservative choices use only
powers of B. Eight log₂ B halvings suffice for the uniform drop
condition; twelve log₂ B doublings reach the additive-error cap.
A common exit scale B^18 bounds reciprocal center coordinates.
Choose ξ=B⁻⁸² and enough refinements to reach Γ≤ξ².

The schedule remains adaptive in the objective phase: the first
passing certificate returns, and only a failed certificate can double τ.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Start BlockFlow.Gen.Curvature BlockFlow.Gen Finset

variable {I : BlockInstance}

/-- The uniform scale for the exit gap theorem. -/
noncomputable def exitScale (R : ℝ) : ℝ := dyadicScale R ^ 18

/-- Common end-of-stage accuracy parameter. -/
noncomputable def precision (R : ℝ) : ℝ := 1 / dyadicScale R ^ 82

/-- Explicit caps for the dyadically scheduled IPM. -/
noncomputable def chosenSchedule (I : BlockInstance) (f0 : Fin I.m → ℝ) (L R : ℝ) :
    Schedule I where
  initial := startStage I f0 L
  halvings := 8 * scaleBits R
  doublings := 12 * scaleBits R
  refinements := 169 * scaleBits R

/-- The chosen count of penalty halvings makes the penalty at most one
throughout the positive feasible slice. -/
-- Sketch: The old penalty has total ≤3B⁶, and the halving divisor is B⁸≥3B⁶.
theorem chosen_drop_bound {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (h : DataBounds I f0 L ε δ R)
    {X : I.Coord → ℝ} (hs : I.OnSlice X) (hp : I.Pos X) :
    let a := chosenSchedule I f0 L R
    ∑ i, (a.stage (.penalty a.halvings)).c i * X i ≤ 1 := by
  let B := dyadicScale R
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  let a := chosenSchedule I f0 L R
  change ∑ i, (a.stage (.penalty a.halvings)).c i * X i ≤ 1
  have heq : ∑ i, (a.stage (.penalty a.halvings)).c i * X i =
      (∑ i, a.initial.c i * X i) / B ^ 8 := by
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    change a.initial.c i / 2 ^ (8 * scaleBits R) * X i = _
    rw [← dyadicScale_pow R 8]
    ring
  rw [heq, div_le_iff₀ (pow_pos hB0 8), one_mul]
  have hsum := initial_penalty_le hf0 hB hs hp
  change (∑ i, a.initial.c i * X i) ≤ 3 * B ^ 6 at hsum
  apply hsum.trans
  have h3 : (3 : ℝ) ≤ B ^ 2 := by nlinarith [hB.two_le]
  calc
    3 * B ^ 6 ≤ B ^ 2 * B ^ 6 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hB0.le 6)
    _ = B ^ 8 := by ring

/-- At the additive-error cap the scale is large enough for the exit test. -/
-- Sketch: τ₀≥B⁻⁷, δ≥B⁻¹, and the final multiplier is B¹².
-- Their product is ≥B⁴≥8B≥8m.
theorem chosen_cap_scale {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hδ : 0 < δ) (h : DataBounds I f0 L ε δ R) :
    let a := chosenSchedule I f0 L R
    8 * I.m ≤ (a.stage (.objective a.doublings)).tau * δ := by
  let B := dyadicScale R
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hτ := (start_tau_bounds hf0 hcurv hB).1
  have hδinv := hB.inv_delta_le
  rw [← one_div, div_le_iff₀ hδ] at hδinv
  have hδlo : 1 / B ≤ δ := by
    rw [div_le_iff₀ hB0]
    linarith
  have h3 : (8 : ℝ) ≤ B ^ 3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 3
    norm_num at hh
    exact hh
  change 8 * I.m ≤ ((2 : ℝ) ^ (12 * scaleBits R) * (startStage I f0 L).tau) * δ
  rw [← dyadicScale_pow R 12]
  calc
    8 * I.m ≤ 8 * B := by linarith [hB.edges_le]
    _ ≤ B ^ 4 := by
      rw [show B ^ 4 = B ^ 3 * B by ring]
      exact mul_le_mul_of_nonneg_right h3 hB0.le
    _ = B ^ 12 * (1 / B ^ 7) * (1 / B) := by field_simp
    _ ≤ B ^ 12 * (startStage I f0 L).tau * δ := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hτ (pow_nonneg hB0.le 12)
      · exact hδlo
      · positivity
      · exact mul_nonneg (pow_nonneg hB0.le _) (start_scale_cost hcurv hf0).1.le

/-- The chosen refinement cap reaches Γ≤ξ². -/
-- Sketch: Divide 9m≤9B≤B⁵ by B¹⁶⁹ to get Γ≤B⁻¹⁶⁴.
theorem chosen_accuracy {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (h : DataBounds I f0 L ε δ R) :
    (chosenSchedule I f0 L R).gamma 0 ≤ precision R ^ 2 := by
  let B := dyadicScale R
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have h4 : (9 : ℝ) ≤ B ^ 4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 4
    norm_num at hh
    linarith
  change 9 * I.m / 2 ^ (169 * scaleBits R - 0) ≤ (1 / B ^ 82) ^ 2
  rw [Nat.sub_zero, ← dyadicScale_pow R 169, div_le_iff₀ (pow_pos hB0 169)]
  have heq : (1 / B ^ 82) ^ 2 * B ^ 169 = B ^ 5 := by field_simp
  rw [heq]
  calc
    9 * I.m ≤ 9 * B := by linarith [hB.edges_le]
    _ ≤ B ^ 5 := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right h4 hB0.le

/-- The common accuracy is positive and meets the exact-balance tolerance. -/
-- Sketch: B≥2 implies B⁸≥256; use m≤B and B+1≤2B to dominate
-- the denominator 100(m+1) by B⁹≤B⁸².
theorem chosen_precision_bounds {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (h : DataBounds I f0 L ε δ R) :
    0 < precision R ∧ precision R ≤ 1 / (100 * ((I.m : ℝ) + 1)) := by
  let B := dyadicScale R
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have h200 : (200 : ℝ) ≤ B ^ 8 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 8
    norm_num at hh
    linarith
  have hden : 100 * ((I.m : ℝ) + 1) ≤ B ^ 82 := calc
    100 * ((I.m : ℝ) + 1) ≤ 200 * B := by linarith [hB.edges_le, hB.two_le]
    _ ≤ B ^ 9 := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right h200 hB0.le
    _ ≤ B ^ 82 := pow_le_pow_right₀ (by linarith [hB.two_le]) (by decide)
  change 0 < 1 / B ^ 82 ∧ 1 / B ^ 82 ≤ 1 / (100 * ((I.m : ℝ) + 1))
  exact ⟨by positivity, one_div_le_one_div_of_le (by positivity) hden⟩

/-- The explicit schedule satisfies all numerical requirements of the driver. -/
-- Sketch: Combine the starting scale, additive cap, and refinement bounds.
theorem chosen_schedule_bounds {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (h : DataBounds I f0 L ε δ R) :
    ScheduleBounds (chosenSchedule I f0 L R) ε δ (precision R) := by
  exact ⟨hε0, hε1, hδ, (chosen_precision_bounds h).1,
    Nat.mul_pos (by decide) (scaleBits_pos h.two_le), chosen_accuracy h,
    scale_at_drop hcurv hf0 rfl hm hε0 hε1, chosen_cap_scale hf0 hcurv hδ h⟩

/-- Explicit logarithmic-square bound on the initial action count. -/
-- Sketch: For ℓ≥1, (20ℓ+2)(169ℓ+1)≤4000ℓ²; apply scaleBits_log.
theorem chosen_action_count {f0 : Fin I.m → ℝ} {L R : ℝ} (hR : 2 ≤ R) :
    let a := chosenSchedule I f0 L R
    ((a.halvings + a.doublings + 2) * (a.refinements + 1) : ℕ) ≤
      (4000 * (Real.logb 2 R + 1) ^ 2 : ℝ) := by
  have hp : (1 : ℝ) ≤ scaleBits R := by exact_mod_cast scaleBits_pos hR
  have hl := scaleBits_log hR
  have hq : 0 ≤ Real.logb 2 R + 1 := by linarith
  dsimp only [chosenSchedule]
  push_cast
  have hfac := mul_le_mul (show 8 * (scaleBits R : ℝ) + 12 * scaleBits R + 2 ≤
      22 * scaleBits R by linarith)
    (show 169 * (scaleBits R : ℝ) + 1 ≤ 170 * scaleBits R by linarith)
    (by positivity) (by positivity)
  have hsq : (scaleBits R : ℝ) ^ 2 ≤ (Real.logb 2 R + 1) ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) hl _
  nlinarith only [hfac, hsq, sq_nonneg (Real.logb 2 R + 1)]

end BlockFlow.Ipm.Driver
