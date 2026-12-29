import BlockFlow.Ipm.Driver.TrialSize
import BlockFlow.Rbcd.Budget.Noise

/-!
# L5: logarithmic sampling precision and local-error size

Paper §5.2, "Stopping". The gap tolerance, iteration count and
response bound determine the numerical allowance for sampling
and local response errors. These are inverse polynomial in B.
Consequently the uniform draw alphabet needs only O(log R) bits.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.Budget

/-- The per-iteration allowance is at least B^(-30k-1185). -/
-- Sketch: K+1≤B^(7k+98), so 64(K+1)≤B^(7k+104);
-- divide the lower bound on ζ.
theorem allowance_lower {B z : ℝ} {K k : ℕ} (hB : 2 ≤ B)
    (hz : 1 / B ^ (23 * k + 1081) ≤ z) (hK : (K : ℝ) ≤ B ^ (7 * k + 97)) :
    1 / B ^ (30 * k + 1185) ≤ allowance z K := by
  have hB0 : 0 < B := by linarith
  have hK' : (K : ℝ) + 1 ≤ B ^ (7 * k + 98) :=
    add_le_power_succ hB hK (one_le_pow₀ (by linarith))
  have hd : 64 * ((K : ℝ) + 1) ≤ B ^ (7 * k + 104) := by
    rw [show 7 * k + 104 = 6 + (7 * k + 98) by omega]
    exact mul_le_power hB0.le (constant_le_power hB (by norm_num)) hK' (by positivity)
  unfold allowance
  rw [show 30 * k + 1185 = (23 * k + 1081) + (7 * k + 104) by omega]
  exact div_ge_inv_power hB0 (by positivity) hz hd

/-- The perturbation factor 1+Λ has polynomial size B^(3k+181). -/
-- Sketch: 1+Y≤B^(k+88), multiply by s≤B^(k+2) and add one.
-- The remaining factors 4Y contribute B^(k+89).
theorem perturbation_denominator_power {B Y s : ℝ} {k : ℕ}
    (hB : 2 ≤ B) (hY : 0 ≤ Y) (hYB : Y ≤ B ^ (k + 87))
    (hs : 0 ≤ s) (hsB : s ≤ B ^ (k + 2)) :
    1 + SaddleSystem.lam Y s ≤ B ^ (3 * k + 181) := by
  have hB0 : 0 ≤ B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hY1 : 1 + Y ≤ B ^ (k + 88) := add_le_power_succ hB (one_le_pow₀ hB1) hYB
  have hprod : (1 + Y) * s ≤ B ^ (2 * k + 90) := by
    rw [show 2 * k + 90 = (k + 88) + (k + 2) by omega]
    exact mul_le_power hB0 hY1 hsB hs
  have hterm : 1 + (1 + Y) * s ≤ B ^ (2 * k + 91) :=
    add_le_power_succ hB (one_le_pow₀ hB1) hprod
  have h4Y : 4 * Y ≤ B ^ (k + 89) := by
    rw [show k + 89 = 2 + (k + 87) by omega]
    exact mul_le_power hB0 (constant_le_power hB (by norm_num)) hYB hY
  have hl : SaddleSystem.lam Y s ≤ B ^ (3 * k + 180) := by
    unfold SaddleSystem.lam
    rw [show 3 * k + 180 = (k + 89) + (2 * k + 91) by omega]
    exact mul_le_power hB0 h4Y hterm (by positivity)
  exact add_le_power_succ hB (one_le_pow₀ hB1) hl

/-- The permissible local response error is at least B^(-33k-1366). -/
-- Sketch: Divide the allowance lower bound by the perturbation denominator.
theorem localError_lower {B z Y s : ℝ} {K k : ℕ}
    (hB : 2 ≤ B) (hz : 1 / B ^ (23 * k + 1081) ≤ z)
    (hK : (K : ℝ) ≤ B ^ (7 * k + 97)) (hY : 0 ≤ Y) (hYB : Y ≤ B ^ (k + 87))
    (hs : 0 ≤ s) (hsB : s ≤ B ^ (k + 2)) :
    1 / B ^ (33 * k + 1366) ≤ localError z K (SaddleSystem.lam Y s) := by
  have hB0 : 0 < B := by linarith
  unfold localError
  rw [show 33 * k + 1366 = (30 * k + 1185) + (3 * k + 181) by omega]
  exact div_ge_inv_power hB0 (by unfold SaddleSystem.lam; positivity)
    (allowance_lower hB hz hK) (perturbation_denominator_power hB hY hYB hs hsB)

/-- The sampling numerator is at most B^(4k+87). -/
-- Sketch: Lc+2≤B^(k+3), p+q≤B^(k+20), and
-- (2048U)²≤B^(2k+62).
theorem sampling_numerator_power {B U : ℝ} {p q Lc k : ℕ}
    (hB : 2 ≤ B) (hU : 0 ≤ U) (hUB : U ≤ B ^ (k + 20))
    (hdim : (p + q : ℝ) ≤ U) (hLc : (Lc : ℝ) ≤ B ^ (k + 2)) :
    numerator U p q Lc ≤ B ^ (4 * k + 87) := by
  have hB0 : 0 ≤ B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have htwo : (2 : ℝ) ≤ B ^ (k + 2) :=
    hB.trans (by simpa using pow_le_pow_right₀ hB1 (show 1 ≤ k + 2 by omega))
  have hLc' : (Lc : ℝ) + 2 ≤ B ^ (k + 3) := add_le_power_succ hB hLc htwo
  have hprod : 2048 * U ≤ B ^ (k + 31) := by
    rw [show k + 31 = 11 + (k + 20) by omega]
    exact mul_le_power hB0 (constant_le_power hB (by norm_num)) hUB hU
  have hsq : (2048 * U) ^ 2 ≤ B ^ (2 * k + 62) := calc
    _ ≤ (B ^ (k + 31)) ^ 2 := pow_le_pow_left₀ (by positivity) hprod _
    _ = _ := by rw [← pow_mul, show (k + 31) * 2 = 2 * k + 62 by omega]
  unfold numerator
  rw [show 4 * k + 87 = ((2 + (k + 3)) + (k + 20)) + (2 * k + 62) by omega]
  exact mul_le_power hB0 (mul_le_power hB0
    (mul_le_power hB0 (constant_le_power hB (by norm_num)) hLc' (by positivity))
    (hdim.trans hUB) (by positivity)) hsq (sq_nonneg _)

/-- The scalar plan's draw-bit count is logarithmic. -/
-- Sketch: Divide the polynomial sampling numerator by the
-- inverse-polynomial allowance, then use the ceiling-log bound.
theorem drawBits_le_scale {R U z : ℝ} {K p q Lc k : ℕ}
    (hR : 2 ≤ R) (hU : 1 ≤ U) (hUB : U ≤ dyadicScale R ^ (k + 20))
    (hdim : (p + q : ℝ) ≤ U) (hLc : (Lc : ℝ) ≤ dyadicScale R ^ (k + 2))
    (hz : 1 / dyadicScale R ^ (23 * k + 1081) ≤ z)
    (hK : (K : ℝ) ≤ dyadicScale R ^ (7 * k + 97)) :
    drawBits U z p q Lc K ≤ (34 * k + 1272) * scaleBits R := by
  have hB := hR.trans (le_dyadicScale R)
  have hn := sampling_numerator_power hB (show 0 ≤ U by linarith) hUB hdim hLc
  have ha := allowance_lower hB hz hK
  change halvingsFor (numerator U p q Lc) (allowance z K) ≤ _
  rw [show 34 * k + 1272 = (4 * k + 87) + (30 * k + 1185) by omega]
  exact halvingsFor_le_scale hR hn ha

end BlockFlow.Ipm.Driver
