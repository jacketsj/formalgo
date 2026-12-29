import BlockFlow.Ipm.Driver.ChosenSchedule

/-!
# L6: uniform stage sizes and exit precision

Paper §6, "Center costs" and "Precision". The capped scale schedule
bounds G(X⁰), including stages that the certificate test will bypass.
Lemma 2.1 then gives uniform reciprocal bounds on every center.
The dyadic precision is small enough for the explicit exit_gap
estimate of A3e3.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Start BlockFlow.Ipm.Loop BlockFlow.Gen.Curvature BlockFlow.Gen Finset

variable {I : BlockInstance}

/-- Scheduled scales range between B⁻⁷ and B¹². -/
-- Sketch: Use the initial scale bounds, the monotone objective multiplier,
-- and the objective doubling cap.
theorem chosen_tau_bounds {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (h : DataBounds I f0 L ε δ R) (p : Phase)
    (hp : (chosenSchedule I f0 L R).Valid p) :
    let B := dyadicScale R
    let a := chosenSchedule I f0 L R
    1 / B ^ 7 ≤ (a.stage p).tau ∧ (a.stage p).tau ≤ B ^ 12 := by
  let B := dyadicScale R
  let a := chosenSchedule I f0 L R
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hτ := start_tau_bounds hf0 hcurv hB
  have hτ0 : 0 ≤ a.initial.tau := (start_scale_cost hcurv hf0).1.le
  have hlo : 1 / B ^ 7 ≤ (a.stage p).tau := hτ.1.trans (a.tau_ge_initial hτ0 p)
  refine ⟨hlo, ?_⟩
  cases p with
  | penalty k =>
    exact hτ.2.trans (one_le_pow₀ (by linarith [hB.two_le]))
  | objective k =>
    change k ≤ 12 * scaleBits R at hp
    change 2 ^ k * a.initial.tau ≤ B ^ 12
    calc
      2 ^ k * a.initial.tau ≤ 2 ^ k * 1 :=
        mul_le_mul_of_nonneg_left hτ.2 (by positivity)
      _ ≤ B ^ 12 := by
        rw [mul_one, dyadicScale_pow]
        exact pow_le_pow_right₀ (by norm_num) hp

/-- Every center of a legal scheduled stage has each coordinate at least B⁻¹⁸. -/
-- Sketch: X⁰≥B⁻². The schedule gives G(X⁰)≤B¹³+ν, since τ≤B¹²
-- and c≤c⁰. Therefore G(X⁰)+ν≤B¹⁶ and center_lower applies.
theorem chosen_center_lower {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R) (p : Phase)
    (hp : (chosenSchedule I f0 L R).Valid p) {Xs : I.Coord → ℝ}
    (hXs : Center.IsCenter I ((chosenSchedule I f0 L R).stage p) Xs) :
    ∀ i, 1 / exitScale R ≤ Xs i := by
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
      st.c i * X0 i ≤ a.initial.c i * X0 i :=
        mul_le_mul_of_nonneg_right (hcle i) (hX0 i).le
      _ = I.mult i := by
        change I.mult i / X0 i * X0 i = _
        exact div_mul_cancel₀ _ (ne_of_gt (hX0 i))
  have hC0 := I.objective_nonneg (fun e => (hf0.1 e).1.le)
  have hcost : st.tau * I.objective f0 ≤ B ^ 13 := by
    rw [pow_succ]
    exact mul_le_mul hτ.2 hB.cost_le hC0 (pow_nonneg hB0.le 12)
  have hG : I.Gval st X0 ≤ B ^ 13 + I.nu := by
    exact add_le_add hcost hsum
  have hD0 : 0 < D := by
    have hG0 := Center.Gval_nonneg I st hok.tau_pos hok.c_nonneg (fun i => (hX0 i).le)
    have hnu : I.nu = 3 * I.m := rfl
    dsimp only [D]
    linarith
  have hDle : D ≤ B ^ 16 := by
    have h6 : (6 : ℝ) ≤ B ^ 12 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 12
      norm_num at hh
      linarith
    have h2 : (2 : ℝ) ≤ B ^ 3 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 3
      norm_num at hh
      linarith
    have hnu : I.nu = 3 * I.m := rfl
    calc
      D ≤ B ^ 13 + 6 * B := by dsimp only [D]; linarith [hB.edges_le]
      _ ≤ 2 * B ^ 13 := by
        have hh := mul_le_mul_of_nonneg_right h6 hB0.le
        have hh' : 6 * B ≤ B ^ 13 := by simpa only [pow_succ] using hh
        linarith only [hh']
      _ ≤ B ^ 16 := by
        rw [show B ^ 16 = B ^ 3 * B ^ 13 by ring]
        exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hB0.le 13)
  intro i
  have hlower := center_lower hcurv hf0 st hok.tau_pos.le hok.c_nonneg hok hXs i
  change 1 / B ^ 18 ≤ Xs i
  calc
    1 / B ^ 18 = (1 / B ^ 2) / B ^ 16 := by rw [div_div, ← pow_add]
    _ ≤ (1 / B ^ 2) / D := by
      exact div_le_div_of_nonneg_left (by positivity) hD0 hDle
    _ ≤ X0 i / D := div_le_div_of_nonneg_right (liftStart_lower hf0 hB i) hD0.le
    _ ≤ Xs i := hlower

/-- The exit precision makes the polynomial gap error at most δ/8
at every legal scheduled stage. -/
-- Sketch: 10000 m³(B¹⁸)³ ξ ≤10000/B²⁵ ≤B⁻¹¹, while
-- δ τ / 8 ≥ B⁻⁸ / 8 ≥ B⁻¹¹ by the initial scale and data bounds.
theorem chosen_gap_precision {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hδ : 0 < δ) (h : DataBounds I f0 L ε δ R) (p : Phase)
    (hp : (chosenSchedule I f0 L R).Valid p) :
    10000 * (I.m : ℝ) ^ 3 * exitScale R ^ 3 * precision R ≤
      δ * ((chosenSchedule I f0 L R).stage p).tau / 8 := by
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
  have hpow3 : (8 : ℝ) ≤ B ^ 3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 3
    norm_num at hh
    exact hh
  have hmul : 1 / B ^ 8 ≤ δ * st.tau := by
    rw [show 1 / B ^ 8 = (1 / B) * (1 / B ^ 7) by ring]
    exact mul_le_mul hδlo hτ (by positivity) hδ.le
  change 10000 * (I.m : ℝ) ^ 3 * (B ^ 18) ^ 3 * (1 / B ^ 82) ≤ δ * st.tau / 8
  calc
    10000 * (I.m : ℝ) ^ 3 * (B ^ 18) ^ 3 * (1 / B ^ 82) ≤
        10000 * B ^ 3 * (B ^ 18) ^ 3 * (1 / B ^ 82) := by
      have hh := pow_le_pow_left₀ (Nat.cast_nonneg I.m) hB.edges_le 3
      gcongr
    _ = 10000 / B ^ 25 := by field_simp
    _ ≤ B ^ 14 / B ^ 25 := div_le_div_of_nonneg_right hpow14 (pow_nonneg hB0.le 25)
    _ = 1 / B ^ 11 := by field_simp
    _ ≤ (1 / B ^ 8) / 8 := by
      rw [div_div]
      apply one_div_le_one_div_of_le (by positivity)
      rw [show B ^ 11 = B ^ 8 * B ^ 3 by ring]
      exact mul_le_mul_of_nonneg_left hpow3 (pow_nonneg hB0.le 8)
    _ ≤ δ * st.tau / 8 := div_le_div_of_nonneg_right hmul (by norm_num)

/-- The scale B¹⁸ bounds capacities, coefficients and one. -/
-- Sketch: All these data bounds are already at most B, and B≥2.
theorem chosen_exit_scale_bounds {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (h : DataBounds I f0 L ε δ R) :
    1 ≤ exitScale R ∧ (∀ e, I.cap e ≤ exitScale R) ∧
      (∀ e, |I.coeff e| ≤ exitScale R) := by
  have hB := h.mono (le_dyadicScale R)
  have hB1 : 1 ≤ dyadicScale R := by linarith [hB.two_le]
  have hle : dyadicScale R ≤ exitScale R := by
    unfold exitScale
    simpa using pow_le_pow_right₀ hB1 (show 1 ≤ 18 by decide)
  exact ⟨hB1.trans hle, fun e => (hB.cap_le e).trans hle,
    fun e => by rw [abs_of_pos (I.coeff_pos e)]; exact (hB.coeff_le e).trans hle⟩

end BlockFlow.Ipm.Driver
