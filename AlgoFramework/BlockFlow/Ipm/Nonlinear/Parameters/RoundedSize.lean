import BlockFlow.Ipm.Nonlinear.Parameters.Rounded
import BlockFlow.Ipm.Driver.ToleranceSize

/-! # Polynomial sizes of the rounded refinement parameters

The dyadic enclosures preserve the full A3c contract. Only the
fourth threshold in the existing tolerance estimate changes.
Its numerator loses a factor at most two; the original precision
exponent has sufficient slack to cover it.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Saddle BlockFlow.Gen

-- Sketch: The existing minimum bound already bounds four of the
-- thresholds. For the changed threshold bound its denominator by
-- B^(2k+38), as before, and its smaller numerator by B^(-86).
theorem rounded_tolerance_lower {B m Γ L q N h α ell mu : ℝ} {k : ℕ}
    (hB : 2 ≤ B) (hm : 1 ≤ m) (hmB : m ≤ B) (hΓ : 1 / B ^ 169 ≤ Γ)
    (hL : 0 < L) (hLB : L ≤ B) (hq : 0 ≤ q) (hqB : q ≤ B ^ k)
    (hN : 0 ≤ N) (hNB : N ≤ B ^ (k + 4))
    (hh : 0 < h) (hhB : h ≤ 15) (ha : 0 < α) (haB : α ≤ B ^ (k + 6))
    (he : 0 < ell) (heB : ell ≤ B ^ (k + 8)) (hmu : 1 / B ^ (4 * k + 44) ≤ mu)
    (hhlo : Real.sqrt (Γ/m) ≤ h) :
    1 / B ^ (5 * k + 201) ≤ roundedTolerance m Γ L q N h α ell mu := by
  have hB0 : 0 < B := by linarith
  have hm0 : 0 < m := by linarith
  have hΓ0 := lt_of_lt_of_le (by positivity : 0 < 1 / B ^ 169) hΓ
  have hbase := refinement_tolerance_lower hB hm hmB hΓ hL hLB hq hqB hN hNB
    hh hhB ha haB he heB hmu
  unfold refinementTolerance at hbase
  simp only [le_min_iff] at hbase
  obtain ⟨h1,h2,h3,_,h5⟩ := hbase
  have hh4 : h ≤ B ^ 4 := hhB.trans (constant_le_power hB (by norm_num))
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
  have hn : 1 / B ^ 86 ≤ m*h/2 := by
    calc
      1 / B ^ 86 ≤ (1 / B ^ 85) / 2 :=
        div_ge_inv_power (a := 85) (b := 1) hB0 (by norm_num) le_rfl (by simpa using hB)
      _ ≤ Real.sqrt (m*Γ)/2 := div_le_div_of_nonneg_right hroot (by norm_num)
      _ ≤ m*h/2 := by
        rw [← sqrt_mul_step hm0 hΓ0.le]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhlo hm0.le) (by norm_num)
  unfold roundedTolerance
  refine le_min h1 (le_min h2 (le_min h3 (le_min ?_ h5)))
  exact (inv_power_le_of_le hB (show 86 + (2 * k + 38) ≤ 5 * k + 201 by omega)).trans
      (div_ge_inv_power hB0 (by positivity) hn hRden)

-- Sketch: The unchanged logarithm and the preserved step and
-- conditioning intervals allow all existing size lemmas. Replace
-- just the lower bound for the residual tolerance.
theorem rounded_parameter_sizes {R m Γ L ε q N : ℝ} {k : ℕ}
    (hR : 2 ≤ R) (hm : 1 ≤ m) (hmB : m ≤ dyadicScale R)
    (hΓ : 1 / dyadicScale R ^ 169 ≤ Γ) (hΓhi : Γ ≤ 50 * m)
    (hL : 1 ≤ L) (hLB : L ≤ dyadicScale R)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hεB : ε⁻¹ ≤ dyadicScale R)
    (hq : 0 ≤ q) (hqB : q ≤ dyadicScale R ^ k)
    (hN : 0 ≤ N) (hNB : N ≤ dyadicScale R ^ (k + 4)) :
    ParameterSizes (roundedRefineParameters m Γ L ε q N) (dyadicScale R) k := by
  let B := dyadicScale R
  let p := roundedRefineParameters m Γ L ε q N
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hB0 : 0 < B := by linarith
  have hm0 : 0 < m := by linarith
  have hΓ0 : 0 < Γ := lt_of_lt_of_le (by positivity) hΓ
  have hp := rounded_refine_parameters_valid hm0 hΓ0 hL hε0 hq hN
  have hs := refinement_h_size hB hm0 hmB hΓ hΓhi hp
  have ha := refinement_alpha_size hB hL hLB hε0 hε1 hεB hq hqB hp
  have he : p.ell ≤ B ^ (k + 8) := refinementLog_power hR hmB hNB
  have hα0 : 0 < p.alpha := by linarith [ha.1]
  have he0 : 0 < p.ell := by linarith [hp.ell_lo]
  have hmu := refinement_mu_lower hB hα0 he0 ha.2 he
  refine ⟨hs.1, hs.2, ha.1, ha.2, hp.ell_lo, he, hmu, ?_⟩
  exact rounded_tolerance_lower hB hm hmB hΓ (by linarith : 0 < L) hLB hq hqB hN hNB
    (p.h_pos hp hm0 hΓ0) hs.2 hα0 ha.2 he0 he hmu hp.h_lo

end BlockFlow.Ipm.Nonlinear.Parameters
