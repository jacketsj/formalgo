import BlockFlow.Ipm.Driver.CostGradientSize
import BlockFlow.Ipm.Driver.ExitMargin

/-!
# L6: reserve precision for the rounded exit

The chosen stage accuracy permits a stronger center lower bound
B⁻¹⁶: G(X₀)+ν≤2B¹³≤B¹⁴. Retaining this sharper bound
allows the exact unrounded gap allowance to be reduced to
δ/32, leaving room for grid perturbations. A common precision
of 100·scaleBits R fractional bits covers both the price and
blend rounding errors and leaves the original exit margin intact.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Ipm.Loop BlockFlow.Ipm.Start Finset

variable {I : BlockInstance}

/-- Sharper center scale used to reserve room for exit rounding. -/
noncomputable def gridExitScale (R : ℝ) : ℝ := dyadicScale R ^ 16

/-- A common fractional precision for the blended flow and prices. -/
noncomputable def exitGridBits (R : ℝ) : ℕ := 100 * scaleBits R

/-- Uniform absolute error allowance for each input grid rounding. -/
noncomputable def exitGridError (R : ℝ) : ℝ := 1 / (2 : ℝ) ^ exitGridBits R

/-- The grid allowance is the reciprocal of B¹⁰⁰. -/
-- Sketch: Expand the common grid exponent using dyadicScale_pow.
theorem exitGridError_eq (R : ℝ) : exitGridError R = 1 / dyadicScale R ^ 100 := by
  unfold exitGridError exitGridBits
  rw [dyadicScale_pow]

/-- A sharper center lower bound, retaining the original schedule. -/
-- Sketch: Repeat the center-size estimate with G(X₀)+ν≤2B¹³≤B¹⁴.
-- The starting coordinate bound B⁻² then gives B⁻¹⁶.
theorem chosen_center_grid_lower {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R) (p : Phase)
    (hp : (chosenSchedule I f0 L R).Valid p) {Xs : I.Coord → ℝ}
    (hXs : Center.IsCenter I ((chosenSchedule I f0 L R).stage p) Xs) :
    ∀ i, 1 / gridExitScale R ≤ Xs i := by
  let B := dyadicScale R
  let a := chosenSchedule I f0 L R
  let st := a.stage p
  let X0 := liftStart I f0
  let D := I.Gval st X0 + I.nu
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hX0 : I.Pos X0 := liftStart_pos hf0
  have hok := scheduled_stageOK (a := a) hcurv hf0 rfl p
  have hτ := chosen_tau_bounds hf0 hcurv h p hp
  have hc0 : ∀ i, 0 ≤ a.initial.c i := fun i => div_nonneg (I.mult_pos i).le (hX0 i).le
  have hcle : ∀ i, st.c i ≤ a.initial.c i := by
    dsimp only [st]
    cases p with
    | penalty k => exact a.penalty_le_initial hc0 k
    | objective k => exact hc0
  have hsum : ∑ i, st.c i * X0 i ≤ I.nu := by
    rw [← I.sum_mult]
    apply sum_le_sum
    intro i _
    calc
      _ ≤ a.initial.c i * X0 i := mul_le_mul_of_nonneg_right (hcle i) (hX0 i).le
      _ = I.mult i := by
        change I.mult i / X0 i * X0 i = I.mult i
        exact div_mul_cancel₀ _ (hX0 i).ne'
  have hC0 := I.objective_nonneg (fun e => (hf0.1 e).1.le)
  have hcost : st.tau * I.objective f0 ≤ B ^ 13 := by
    rw [pow_succ]
    exact mul_le_mul hτ.2 hB.cost_le hC0 (pow_nonneg hB0.le 12)
  have hG : I.Gval st X0 ≤ B ^ 13 + I.nu := add_le_add hcost hsum
  have hD0 : 0 < D := by
    have hG0 := Center.Gval_nonneg I st hok.tau_pos hok.c_nonneg (fun i => (hX0 i).le)
    have hnu : I.nu = 3 * I.m := rfl
    dsimp only [D]
    linarith
  have hDle : D ≤ B ^ 14 := by
    have h6 : (6 : ℝ) ≤ B ^ 12 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 12
      norm_num at hh
      linarith
    have hnu : I.nu = 3 * I.m := rfl
    calc
      D ≤ B ^ 13 + 6 * B := by dsimp only [D]; linarith [hB.edges_le]
      _ ≤ 2 * B ^ 13 := by
        have hh := mul_le_mul_of_nonneg_right h6 hB0.le
        have hh' : 6 * B ≤ B ^ 13 := by simpa only [pow_succ] using hh
        linarith
      _ ≤ B ^ 14 := by
        rw [show B ^ 14 = B * B ^ 13 by ring]
        exact mul_le_mul_of_nonneg_right hB.two_le (pow_nonneg hB0.le 13)
  intro i
  have hlower := center_lower hcurv hf0 st hok.tau_pos.le hok.c_nonneg hok hXs i
  change 1 / B ^ 16 ≤ Xs i
  calc
    1 / B ^ 16 = (1 / B ^ 2) / B ^ 14 := by rw [div_div, ← pow_add]
    _ ≤ (1 / B ^ 2) / D := div_le_div_of_nonneg_left (by positivity) hD0 hDle
    _ ≤ X0 i / D := div_le_div_of_nonneg_right (liftStart_lower hf0 hB i) hD0.le
    _ ≤ Xs i := hlower


/-- The sharper exit scale still bounds the input capacities and coefficients. -/
-- Sketch: They are bounded by B, and B≤B¹⁶.
theorem grid_exit_scale_bounds {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (h : DataBounds I f0 L ε δ R) :
    1 ≤ gridExitScale R ∧ (∀ e, I.cap e ≤ gridExitScale R) ∧
      (∀ e, |I.coeff e| ≤ gridExitScale R) := by
  have hB := h.mono (le_dyadicScale R)
  have hb : 1 ≤ dyadicScale R := by linarith [hB.two_le]
  have hh : dyadicScale R ≤ gridExitScale R := by
    unfold gridExitScale
    simpa using pow_le_pow_right₀ hb (show (1 : ℕ) ≤ 16 by decide)
  exact ⟨hb.trans hh, fun e => (hB.cap_le e).trans hh,
    fun e => by rw [abs_of_pos (I.coeff_pos e)]; exact (hB.coeff_le e).trans hh⟩

/-- With the sharper center scale, the unrounded gap error fits δ/32. -/
-- Sketch: The polynomial error is at most 10000·B⁻³¹≤B⁻¹⁷,
-- while δτ/32≥B⁻¹³.
theorem chosen_grid_gap_precision {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hδ : 0 < δ) (h : DataBounds I f0 L ε δ R) (p : Phase)
    (hp : (chosenSchedule I f0 L R).Valid p) :
    10000 * (I.m : ℝ) ^ 3 * gridExitScale R ^ 3 * precision R ≤
      δ * ((chosenSchedule I f0 L R).stage p).tau / 32 := by
  let B := dyadicScale R
  let st := (chosenSchedule I f0 L R).stage p
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hτ := (chosen_tau_bounds hf0 hcurv h p hp).1
  have hδinv := hB.inv_delta_le
  rw [← one_div, div_le_iff₀ hδ] at hδinv
  have hδlo : 1 / B ≤ δ := by rw [div_le_iff₀ hB0]; linarith
  have hpow14 : (10000 : ℝ) ≤ B ^ 14 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 14
    norm_num at hh
    linarith
  have hpow5 : (32 : ℝ) ≤ B ^ 5 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 5
    norm_num at hh
    exact hh
  have hmul : 1 / B ^ 8 ≤ δ * st.tau := by
    rw [show 1 / B ^ 8 = (1 / B) * (1 / B ^ 7) by ring]
    exact mul_le_mul hδlo hτ (by positivity) hδ.le
  change 10000 * (I.m : ℝ) ^ 3 * (B ^ 16) ^ 3 * (1 / B ^ 82) ≤ δ * st.tau / 32
  calc
    _ ≤ 10000 * B ^ 3 * (B ^ 16) ^ 3 * (1 / B ^ 82) := by
      have hh := pow_le_pow_left₀ (Nat.cast_nonneg I.m) hB.edges_le 3
      gcongr
    _ = 10000 / B ^ 31 := by field_simp
    _ ≤ B ^ 14 / B ^ 31 := div_le_div_of_nonneg_right hpow14 (pow_nonneg hB0.le _)
    _ = 1 / B ^ 17 := by field_simp
    _ ≤ 1 / B ^ 13 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith [hB.two_le]) (by decide))
    _ ≤ (1 / B ^ 8) / 32 := by
      rw [div_div]
      apply one_div_le_one_div_of_le (by positivity)
      rw [show B ^ 13 = B ^ 8 * B ^ 5 by ring]
      exact mul_le_mul_of_nonneg_left hpow5 (pow_nonneg hB0.le 8)
    _ ≤ _ := div_le_div_of_nonneg_right hmul (by norm_num)

/-- The additional flow error and the original required exit margin
fit inside the half-center margin at scale B¹⁶. -/
-- Sketch: (m+1)η≤B⁻⁹⁸, and both this error and B⁻¹⁸/2
-- are at most 1/(4B¹⁶).
theorem grid_exit_margin_room {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (h : DataBounds I f0 L ε δ R) :
    exitMargin R + ((I.m : ℝ) + 1) * exitGridError R ≤ 1 / (2 * gridExitScale R) := by
  let B := dyadicScale R
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hm : (I.m : ℝ) + 1 ≤ B ^ 2 := by nlinarith [hB.edges_le, hB.two_le]
  have hsmall : exitMargin R ≤ 1 / (4 * B ^ 16) := by
    change 1 / (2 * B ^ 18) ≤ 1 / (4 * B ^ 16)
    apply one_div_le_one_div_of_le (by positivity)
    have hh : (4 : ℝ) ≤ 2 * B ^ 2 := by nlinarith [hB.two_le]
    calc
      _ ≤ (2 * B ^ 2) * B ^ 16 := mul_le_mul_of_nonneg_right hh (pow_nonneg hB0.le _)
      _ = _ := by ring
  have hpert : ((I.m : ℝ) + 1) * exitGridError R ≤ 1 / (4 * B ^ 16) := by
    rw [exitGridError_eq]
    change ((I.m : ℝ) + 1) * (1 / B ^ 100) ≤ _
    calc
      _ ≤ B ^ 2 * (1 / B ^ 100) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = 1 / B ^ 98 := by field_simp
      _ ≤ _ := by
        apply one_div_le_one_div_of_le (by positivity)
        have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 2
        norm_num at hh
        have hpow : (4 : ℝ) ≤ B ^ 82 := hh.trans
          (pow_le_pow_right₀ (by linarith [hB.two_le]) (by decide))
        rw [show B ^ 98 = B ^ 82 * B ^ 16 by ring]
        exact mul_le_mul_of_nonneg_right hpow (pow_nonneg hB0.le _)
  change exitMargin R + ((I.m : ℝ) + 1) * exitGridError R ≤ 1 / (2 * B ^ 16)
  calc
    _ ≤ 1 / (4 * B ^ 16) + 1 / (4 * B ^ 16) := add_le_add hsmall hpert
    _ = _ := by ring

/-- The total certificate perturbation from rounded blends and prices
fits the remaining δ/32 allowance. -/
-- Sketch: Substitute the bounds C=B, H=B⁴⁸ and η=B⁻¹⁰⁰.
-- The numerator factor m(2B+B⁴⁸(m+1)) is at most B⁵².
theorem grid_exit_gap_room {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hδ : 0 < δ) (h : DataBounds I f0 L ε δ R) :
    (I.m : ℝ) * (2 * exitGridError R * dyadicScale R +
      dyadicScale R ^ 48 * (((I.m : ℝ) + 1) * exitGridError R)) ≤ δ / 32 := by
  let B := dyadicScale R
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hB1 : 1 ≤ B := by linarith [hB.two_le]
  have hm : (I.m : ℝ) + 1 ≤ B ^ 2 := by nlinarith [hB.edges_le, hB.two_le]
  have h1 : 2 * B ≤ B ^ 50 := calc
    _ ≤ B ^ 2 := by nlinarith [hB.two_le]
    _ ≤ _ := pow_le_pow_right₀ hB1 (by decide)
  have h2 : B ^ 48 * ((I.m : ℝ) + 1) ≤ B ^ 50 := calc
    _ ≤ B ^ 48 * B ^ 2 := mul_le_mul_of_nonneg_left hm (pow_nonneg hB0.le _)
    _ = _ := by ring
  have hcoeff : (I.m : ℝ) * (2 * B + B ^ 48 * ((I.m : ℝ) + 1)) ≤ B ^ 52 := calc
    _ ≤ B * (2 * B ^ 50) := mul_le_mul hB.edges_le
      (by linarith only [h1, h2]) (by positivity) hB0.le
    _ ≤ B * (B * B ^ 50) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB.two_le
        (pow_nonneg hB0.le _)) hB0.le
    _ = _ := by ring
  have hδinv := hB.inv_delta_le
  rw [← one_div, div_le_iff₀ hδ] at hδinv
  have hδlo : 1 / B ≤ δ := by rw [div_le_iff₀ hB0]; linarith
  have hpow : (32 : ℝ) ≤ B ^ 47 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 5
    norm_num at hh
    exact hh.trans (pow_le_pow_right₀ hB1 (by decide))
  rw [exitGridError_eq]
  change (I.m : ℝ) * (2 * (1 / B ^ 100) * B +
    B ^ 48 * (((I.m : ℝ) + 1) * (1 / B ^ 100))) ≤ δ / 32
  calc
    _ = (I.m : ℝ) * (2 * B + B ^ 48 * ((I.m : ℝ) + 1)) * (1 / B ^ 100) := by ring
    _ ≤ B ^ 52 * (1 / B ^ 100) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = 1 / B ^ 48 := by field_simp
    _ ≤ (1 / B) / 32 := by
      rw [div_div]
      apply one_div_le_one_div_of_le (by positivity)
      rw [show B ^ 48 = B * B ^ 47 by ring]
      exact mul_le_mul_of_nonneg_left hpow hB0.le
    _ ≤ _ := div_le_div_of_nonneg_right hδlo (by norm_num)

end BlockFlow.Ipm.Driver
