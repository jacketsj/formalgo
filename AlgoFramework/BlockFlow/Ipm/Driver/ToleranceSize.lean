import BlockFlow.Ipm.Driver.StepSize

/-!
# L5: inverse-polynomial regularization and residual tolerance

Paper §5.2, "Stopping". At the chosen refinement parameters, α
and ℓ have polynomial upper bounds, so μ and each of the five
residual tolerances have inverse-polynomial lower bounds. The
large explicit exponents below enter logarithmic precision costs,
while the leading iteration factor retains the exact αℓ³/κ.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen BlockFlow.Ipm.Saddle

/-- Lower bound on the regularization coefficient at polynomially
bounded α and ℓ. -/
-- Sketch: α·ℓ³≤B^(4k+30) and κ=10⁻⁴≥B⁻¹⁴.
theorem refinement_mu_lower {p : RefineParameters} {B : ℝ} {k : ℕ}
    (hB : 2 ≤ B) (ha : 0 < p.alpha) (he : 0 < p.ell)
    (haB : p.alpha ≤ B ^ (k + 6)) (heB : p.ell ≤ B ^ (k + 8)) :
    1 / B ^ (4 * k + 44) ≤ p.mu := by
  have hB0 : 0 < B := by linarith
  have hkappa : 1 / B ^ 14 ≤ kappa := by
    unfold kappa
    exact one_div_le_one_div_of_le (by norm_num) (constant_le_power hB (by norm_num))
  have hE3 : p.ell ^ 3 ≤ B ^ (3 * k + 24) := calc
    _ ≤ (B ^ (k + 8)) ^ 3 := pow_le_pow_left₀ he.le heB _
    _ = _ := by rw [← pow_mul]; congr 1; omega
  have hd : p.alpha * p.ell ^ 3 ≤ B ^ (4 * k + 30) := by
    rw [show 4 * k + 30 = (k + 6) + (3 * k + 24) by omega]
    exact mul_le_power hB0.le haB hE3 (by positivity)
  unfold RefineParameters.mu
  rw [show 4 * k + 44 = 14 + (4 * k + 30) by omega]
  exact div_ge_inv_power hB0 (by positivity) hkappa hd

/-- Every threshold in the chosen residual tolerance is at least
B^(-5k-201) under the polynomial input bounds. -/
-- Sketch: Bound each positive denominator using the step, dimension,
-- quality and conditioning estimates. The lower bounds for Γ, sqrt(mΓ)
-- and μ supply the numerators; take the minimum of the five bounds.
theorem refinement_tolerance_lower {B m Γ L q N h α ell mu : ℝ} {k : ℕ}
    (hB : 2 ≤ B) (hm : 1 ≤ m) (hmB : m ≤ B) (hΓ : 1 / B ^ 169 ≤ Γ)
    (hL : 0 < L) (hLB : L ≤ B) (hq : 0 ≤ q) (hqB : q ≤ B ^ k)
    (hN : 0 ≤ N) (hNB : N ≤ B ^ (k + 4))
    (hh : 0 < h) (hhB : h ≤ 15) (ha : 0 < α) (haB : α ≤ B ^ (k + 6))
    (he : 0 < ell) (heB : ell ≤ B ^ (k + 8)) (hmu : 1 / B ^ (4 * k + 44) ≤ mu) :
    1 / B ^ (5 * k + 201) ≤ refinementTolerance m Γ L q N h α ell mu := by
  have hB0 : 0 < B := by linarith
  have hm0 : 0 < m := by linarith
  have hΓ0 := lt_of_lt_of_le (by positivity : 0 < 1 / B ^ 169) hΓ
  have hmu0 := lt_of_lt_of_le (by positivity : 0 < 1 / B ^ (4 * k + 44)) hmu
  have hh4 : h ≤ B ^ 4 := hhB.trans (constant_le_power hB (by norm_num))
  have hh8 : h ^ 2 ≤ B ^ 8 := calc
    _ ≤ (B ^ 4) ^ 2 := pow_le_pow_left₀ hh.le hh4 _
    _ = _ := by ring
  have hBk : 1 ≤ B ^ k := one_le_pow₀ (by linarith)
  have hm' : m ≤ B ^ (k + 4) := hmB.trans (by
    simpa using pow_le_pow_right₀ (show 1 ≤ B by linarith) (show 1 ≤ k + 4 by omega))
  have h301 : (301 : ℝ) ≤ B ^ 9 := constant_le_power hB (by norm_num)
  have hNtot : N + 300 * m ≤ B ^ (k + 13) := calc
    _ ≤ B ^ (k + 4) * 301 := by linarith only [hNB, hm']
    _ ≤ B ^ (k + 4) * B ^ 9 := mul_le_mul_of_nonneg_left h301 (by positivity)
    _ = _ := by rw [← pow_add]
  have h20 : (20 : ℝ) ≤ B ^ 5 := constant_le_power hB (by norm_num)
  have hJden : 20 * α * h ^ 2 * (N + 300 * m) ≤ B ^ (2 * k + 32) := by
    rw [show 2 * k + 32 = ((5 + (k + 6)) + 8) + (k + 13) by omega]
    exact mul_le_power hB0.le (mul_le_power hB0.le
      (mul_le_power hB0.le h20 haB ha.le) hh8 (by positivity)) hNtot (by positivity)
  have h1300 : (1300 : ℝ) ≤ B ^ 11 := constant_le_power hB (by norm_num)
  have hthree : 3 * m ≤ B ^ 3 := by
    rw [show (3 : ℕ) = 2 + 1 by decide]
    exact mul_le_power hB0.le (constant_le_power hB (by norm_num)) (by simpa using hmB) hm0.le
  have hRterm : h * (1300 * m * ell) ≤ B ^ (k + 24) := by
    rw [show k + 24 = 4 + ((11 + 1) + (k + 8)) by omega]
    exact mul_le_power hB0.le hh4 (mul_le_power hB0.le
      (mul_le_power (a := 11) (b := 1) hB0.le h1300 (by simpa using hmB) hm0.le)
      heB he.le) (by positivity)
  have hterm : 3 * m + h * (1300 * m * ell) ≤ B ^ (k + 25) :=
    add_le_power_succ hB (hthree.trans
      (pow_le_pow_right₀ (by linarith) (by omega))) hRterm
  have hRden : 8 * α * h * (3 * m + h * (1300 * m * ell)) ≤ B ^ (2 * k + 38) := by
    rw [show 2 * k + 38 = ((3 + (k + 6)) + 4) + (k + 25) by omega]
    exact mul_le_power hB0.le (mul_le_power hB0.le
      (mul_le_power hB0.le (constant_le_power hB (by norm_num)) haB ha.le)
      hh4 hh.le) hterm (by positivity)
  have hroot : 1 / B ^ 85 ≤ Real.sqrt (m * Γ) := by
    have hΓ' := (inv_power_le_of_le hB (show 169 ≤ 170 by decide)).trans hΓ
    calc
      1 / B ^ 85 = Real.sqrt (1 / B ^ 170) := by
        rw [show 1 / B ^ 170 = (1 / B ^ 85) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      _ ≤ _ := Real.sqrt_le_sqrt (hΓ'.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hm) hΓ0.le]))
  have hβ : 4 + 4 * q ≤ B ^ (k + 3) := calc
    _ ≤ B ^ k * 8 := by linarith only [hqB, hBk]
    _ ≤ B ^ k * B ^ 3 := mul_le_mul_of_nonneg_left (constant_le_power hB (by norm_num))
      (pow_nonneg hB0.le _)
    _ = _ := by rw [pow_add]
  have hPden : (4 + 4 * q) * L ≤ B ^ (k + 4) :=
    mul_le_power (a := k + 3) (b := 1) hB0.le hβ (by simpa using hLB) hL.le
  have hPnum : 1 / B ^ 20 ≤ 1 / 1000000 :=
    one_div_le_one_div_of_le (by norm_num) (constant_le_power hB (by norm_num))
  unfold refinementTolerance
  refine le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ ?_)))
  · exact (inv_power_le_of_le hB (show (4 * k + 44) + 1 ≤ 5 * k + 201 by omega)).trans
      (div_ge_inv_power (a := 4 * k + 44) (b := 1) hB0 (by norm_num) hmu
        (by simpa using hB))
  · exact (inv_power_le_of_le hB (show 169 + (2 * k + 32) ≤ 5 * k + 201 by omega)).trans
      (div_ge_inv_power hB0 (by positivity) hΓ hJden)
  · exact (inv_power_le_of_le hB (show (4 * k + 44) + (k + 13) ≤ 5 * k + 201 by omega)).trans
      (div_ge_inv_power hB0 (by positivity) hmu hNtot)
  · exact (inv_power_le_of_le hB (show 85 + (2 * k + 38) ≤ 5 * k + 201 by omega)).trans
      (div_ge_inv_power hB0 (by positivity) hroot hRden)
  · exact (inv_power_le_of_le hB (show 20 + (k + 4) ≤ 5 * k + 201 by omega)).trans
      (div_ge_inv_power hB0 (by positivity) hPnum hPden)

/-- Polynomial size bounds on the numerical parameters, used by the
scalar-plan precision estimates. The leading work estimates retain
α and ℓ themselves. -/
structure ParameterSizes (p : RefineParameters) (B : ℝ) (k : ℕ) : Prop where
  h_lower : 1 / B ^ 85 ≤ p.h
  h_upper : p.h ≤ 15
  alpha_lower : 1 ≤ p.alpha
  alpha_upper : p.alpha ≤ B ^ (k + 6)
  ell_lower : 100 ≤ p.ell
  ell_upper : p.ell ≤ B ^ (k + 8)
  mu_lower : 1 / B ^ (4 * k + 44) ≤ p.mu
  eta_lower : 1 / B ^ (5 * k + 201) ≤ p.eta

/-- The actual chosen numerical parameters satisfy all size bounds. -/
-- Sketch: Apply the verified Valid contract, StepSize, DimensionSize and
-- the preceding regularization and tolerance bounds.
theorem chosen_parameter_sizes {R m Γ L ε q N : ℝ} {k : ℕ}
    (hR : 2 ≤ R) (hm : 1 ≤ m) (hmB : m ≤ dyadicScale R)
    (hΓ : 1 / dyadicScale R ^ 169 ≤ Γ) (hΓhi : Γ ≤ 50 * m)
    (hL : 1 ≤ L) (hLB : L ≤ dyadicScale R)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hεB : ε⁻¹ ≤ dyadicScale R)
    (hq : 0 ≤ q) (hqB : q ≤ dyadicScale R ^ k)
    (hN : 0 ≤ N) (hNB : N ≤ dyadicScale R ^ (k + 4)) :
    ParameterSizes (chosenRefineParameters m Γ L ε q N) (dyadicScale R) k := by
  let B := dyadicScale R
  let p := chosenRefineParameters m Γ L ε q N
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hB0 : 0 < B := by linarith
  have hm0 : 0 < m := by linarith
  have hΓ0 : 0 < Γ := lt_of_lt_of_le (by positivity) hΓ
  have hp := chosen_refine_parameters_valid hm0 hΓ0 hL hε0 hq hN
  have hs := refinement_h_size hB hm0 hmB hΓ hΓhi hp
  have ha := refinement_alpha_size hB hL hLB hε0 hε1 hεB hq hqB hp
  have he : p.ell ≤ B ^ (k + 8) := refinementLog_power hR hmB hNB
  have hα0 : 0 < p.alpha := by linarith [ha.1]
  have he0 : 0 < p.ell := by linarith [hp.ell_lo]
  have hmu := refinement_mu_lower hB hα0 he0 ha.2 he
  refine ⟨hs.1, hs.2, ha.1, ha.2, hp.ell_lo, he, hmu, ?_⟩
  exact refinement_tolerance_lower hB hm hmB hΓ (by linarith : 0 < L) hLB hq hqB hN hNB
    (p.h_pos hp hm0 hΓ0) hs.2 hα0 ha.2 he0 he hmu

end BlockFlow.Ipm.Driver
