import BlockFlow.Ipm.Driver.BudgetSize
import BlockFlow.Rbcd.Scalar.Regularity
import BlockFlow.Rbcd.Scalar.Response

/-!
# L5: magnitude and neighborhood size in the scalar solver plan

Paper §5.2, "Size of local solutions" and "Stopping". The scalar
response bound, solution margin, local radius and derivative bound
are public numerical bounds defined by the L4 solver. This module
shows they are polynomial or inverse polynomial in B under the
size estimates of the chosen IPM parameters.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Gen

/-- A polynomial bound on the trial cutoff. -/
-- Sketch: 260≤B⁹ and U≤B^(k+20).
theorem cutoff_power {B U : ℝ} {k : ℕ} (hB : 2 ≤ B) (hU : 0 ≤ U)
    (hUB : U ≤ B ^ (k + 20)) : cutoff U ≤ B ^ (k + 29) := by
  unfold cutoff
  rw [show k + 29 = 9 + (k + 20) by omega]
  exact mul_le_power (by linarith) (constant_le_power hB (by norm_num)) hUB hU

/-- The top endpoint of the upward response search is polynomial. -/
-- Sketch: The upward cap is the ceiling logarithm of 1+cutoff U,
-- plus five. The ceiling-log power is less than 2(1+cutoff U).
theorem scalar_up_endpoint_power {B U : ℝ} {k : ℕ}
    (hB : 2 ≤ B) (hU : 1 ≤ U) (hUB : U ≤ B ^ (k + 20)) :
    (2 : ℝ) ^ ScalarData.upCap (cutoff U) ≤ B ^ (k + 36) := by
  have hB0 : 0 < B := by linarith
  have hcut := cutoff_power hB (show 0 ≤ U by linarith) hUB
  have hcut1 : 1 ≤ cutoff U := by unfold cutoff; linarith
  have hpow : 1 ≤ B ^ (k + 29) := one_le_pow₀ (by linarith)
  have harg : 1 + cutoff U ≤ B ^ (k + 30) := add_le_power_succ hB hpow hcut
  have hdy := dyadicScale_lt_twice (R := 1 + cutoff U) (by linarith)
  change (2 : ℝ) ^ scaleBits (1 + cutoff U) < 2 * (1 + cutoff U) at hdy
  unfold ScalarData.upCap halvingsFor
  rw [div_one, pow_add]
  change (2 : ℝ) ^ scaleBits (1 + cutoff U) * 2 ^ 5 ≤ _
  calc
    _ ≤ 64 * (1 + cutoff U) := by nlinarith only [hdy]
    _ ≤ B ^ (k + 36) := by
      rw [show k + 36 = 6 + (k + 30) by omega]
      exact mul_le_power hB0.le (constant_le_power hB (by norm_num)) harg (by linarith)

variable {S : SaddleSystem} (a : ScalarData S)

/-- The common trial price and response bound is at most B^(k+87). -/
-- Sketch: Bound each term in responseBound by B^(k+85), including the
-- reciprocal step and upward endpoint. The extra factor 2(1+·) costs two powers.
theorem scalar_priceBound_power {B U : ℝ} {k : ℕ}
    (hB : 2 ≤ B) (hU : 1 ≤ U) (hUB : U ≤ B ^ (k + 20))
    (hdim : (S.N : ℝ) + S.p ≤ U) (hh : 1 / B ^ 85 ≤ a.h) :
    a.priceBound (cutoff U) ≤ B ^ (k + 87) := by
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hcut := cutoff_power hB (show 0 ≤ U by linarith) hUB
  have hsum : (S.N : ℝ) + S.p + cutoff U ≤ B ^ (k + 30) :=
    add_le_power_succ hB
      ((hdim.trans hUB).trans (pow_le_pow_right₀ hB1 (by omega))) hcut
  have hseven : 7 * ((S.N : ℝ) + S.p + cutoff U) ≤ B ^ (k + 33) := by
    rw [show k + 33 = 3 + (k + 30) by omega]
    exact mul_le_power hB0.le (constant_le_power hB (by norm_num)) hsum
      (by unfold cutoff; positivity)
  have hresp : a.responseBound (cutoff U) ≤ B ^ (k + 85) := by
    unfold ScalarData.responseBound
    refine max_le (hcut.trans (pow_le_pow_right₀ hB1 (by omega)))
      (max_le (hseven.trans (pow_le_pow_right₀ hB1 (by omega))) (max_le ?_ ?_))
    · exact (inv_le_power hB0 hh).trans (pow_le_pow_right₀ hB1 (by omega))
    · exact (scalar_up_endpoint_power hB hU hUB).trans (pow_le_pow_right₀ hB1 (by omega))
  have hpow : 1 ≤ B ^ (k + 85) := one_le_pow₀ hB1
  unfold ScalarData.priceBound
  calc
    _ ≤ B ^ (k + 85) * 4 := by linarith only [hresp, hpow]
    _ ≤ B ^ (k + 85) * B ^ 2 := mul_le_mul_of_nonneg_left
      (constant_le_power hB (by norm_num)) (by positivity)
    _ = _ := by rw [← pow_add]

/-- The exact solution's rational denominator margin is at least
B^(-3k-100). -/
-- Sketch: The denominator U+Bmax+(s+1)U is at most B^(2k+90);
-- divide the lower bound Bmin≥B^(-k-10).
theorem scalar_margin_lower {B U s Bmin Bmax : ℝ} {k : ℕ}
    (hB : 2 ≤ B) (hU : 1 ≤ U) (hUB : U ≤ B ^ (k + 20))
    (hs : 0 ≤ s) (hsB : s ≤ B ^ (k + 2))
    (hmin : 1 / B ^ (k + 10) ≤ Bmin)
    (hmax : 0 ≤ Bmax) (hmaxB : Bmax ≤ B ^ 87) :
    1 / B ^ (3 * k + 100) ≤ ScalarData.margin U s Bmin Bmax := by
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hs1 : s + 1 ≤ B ^ (k + 3) := add_le_power_succ hB hsB (one_le_pow₀ hB1)
  have hprod : (s + 1) * U ≤ B ^ (2 * k + 23) := by
    rw [show 2 * k + 23 = (k + 3) + (k + 20) by omega]
    exact mul_le_power hB0.le hs1 hUB (by linarith)
  have hU' : U ≤ B ^ (2 * k + 88) := hUB.trans (pow_le_pow_right₀ hB1 (by omega))
  have hmax' := hmaxB.trans (pow_le_pow_right₀ hB1 (show 87 ≤ 2 * k + 88 by omega))
  have hprod' := hprod.trans (pow_le_pow_right₀ hB1 (show 2 * k + 23 ≤ 2 * k + 88 by omega))
  have hden : U + Bmax + (s + 1) * U ≤ B ^ (2 * k + 90) := calc
    _ ≤ B ^ (2 * k + 88) * 3 := by linarith only [hU', hmax', hprod']
    _ ≤ B ^ (2 * k + 88) * B ^ 2 := mul_le_mul_of_nonneg_left
      (constant_le_power hB (by norm_num)) (by positivity)
    _ = _ := by rw [← pow_add]
  unfold ScalarData.margin
  rw [show 3 * k + 100 = (k + 10) + (2 * k + 90) by omega]
  exact div_ge_inv_power hB0 (by positivity) hmin hden

/-- The local regularity radius is inverse polynomial and the
Lipschitz coefficient is polynomial. -/
-- Sketch: radius=margin/(2h), and h≤15≤B⁴.
-- For the Lipschitz coefficient, margin/2≥B^(-3k-101), so the
-- squared reciprocal contributes B^(6k+202).
theorem scalar_regularity_sizes {B U s Bmin Bmax : ℝ} {k : ℕ}
    (hB : 2 ≤ B) (hU : 1 ≤ U) (hUB : U ≤ B ^ (k + 20))
    (hs : 0 ≤ s) (hsB : s ≤ B ^ (k + 2))
    (hmin : 1 / B ^ (k + 10) ≤ Bmin)
    (hmax : 0 ≤ Bmax) (hmaxB : Bmax ≤ B ^ 87) (hh : a.h ≤ 15) :
    1 / B ^ (3 * k + 105) ≤ a.radius U s Bmin Bmax ∧
      a.lipschitz U s Bmin Bmax ≤ B ^ (6 * k + 293) := by
  have hB0 : 0 < B := by linarith
  have hmarg := scalar_margin_lower hB hU hUB hs hsB hmin hmax hmaxB
  have hh4 : a.h ≤ B ^ 4 := hh.trans (constant_le_power hB (by norm_num))
  have hh5 : 2 * a.h ≤ B ^ 5 :=
    mul_le_power (a := 1) (b := 4) hB0.le (by simpa using hB) hh4 a.h_pos.le
  constructor
  · unfold ScalarData.radius
    rw [show 3 * k + 105 = (3 * k + 100) + 5 by omega]
    exact div_ge_inv_power hB0 (mul_pos (by norm_num) a.h_pos) hmarg hh5
  · have hmargin2 : 1 / B ^ (3 * k + 101) ≤ ScalarData.margin U s Bmin Bmax / 2 := by
      rw [show 3 * k + 101 = (3 * k + 100) + 1 by omega]
      exact div_ge_inv_power hB0 (by norm_num) hmarg (by simpa using hB)
    have hrecip := inv_le_power hB0 hmargin2
    have hi2 : (1 / (ScalarData.margin U s Bmin Bmax / 2)) ^ 2 ≤ B ^ (6 * k + 202) := calc
      _ ≤ (B ^ (3 * k + 101)) ^ 2 := pow_le_pow_left₀
        (by have hh0 := lt_of_lt_of_le (by positivity : 0 < 1 / B ^ (3*k+101)) hmargin2
            positivity) hrecip _
      _ = _ := by rw [← pow_mul]; congr 1; omega
    have hnum : Bmax * a.h ≤ B ^ 91 :=
      mul_le_power (a := 87) (b := 4) hB0.le hmaxB hh4 a.h_pos.le
    unfold ScalarData.lipschitz
    rw [show Bmax * a.h / (ScalarData.margin U s Bmin Bmax / 2) ^ 2 =
      Bmax * a.h * (1 / (ScalarData.margin U s Bmin Bmax / 2)) ^ 2 by ring]
    rw [show 6 * k + 293 = 91 + (6 * k + 202) by omega]
    exact mul_le_power hB0.le hnum hi2 (sq_nonneg _)

end BlockFlow.Ipm.Driver
