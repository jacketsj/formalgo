import BlockFlow.Ipm.Nonlinear.Exit.Envelope

/-! # Using the existing dyadic precision at nonlinear exits

The new error is at most 14,000,000 B²⁶ ξ. The existing schedule
has a larger allowance of 10,000 m³ B⁵⁴ ξ, even at m = 1.
-/
namespace BlockFlow.Ipm.Nonlinear.Exit

open Gen.Curvature Finset Loop Driver CenterGap Certificate Start

variable {I : BlockInstance}

variable {B L ξ m : ℝ}

-- Sketch: Use m,L ≤ B and B ≥ 2 to absorb the constant into B¹¹.
theorem gradient_small (hb : 2 ≤ B) (hm : 1 ≤ m) (hm' : m ≤ B)
    (hl' : L ≤ B) (hξ : ξ = 1 / B ^ 82) :
    24 * L * (30 * (m + 1) * ξ) ≤ 1 := by
  have hb' : 0 < B := by linarith
  have hm0 : 0 < m := by linarith
  have hm2 : m + 1 ≤ 2 * B := by linarith
  rw [hξ]
  calc
    _ ≤ 24 * B * (30 * (2 * B) * (1 / B ^ 82)) := by gcongr
    _ = 1440 / B ^ 80 := by field_simp; norm_num
    _ ≤ 1 := by
      rw [div_le_iff₀ (by positivity : 0 < B ^ 80), one_mul]
      exact le_trans (by norm_num : (1440 : ℝ) ≤ 2 ^ 80)
        (pow_le_pow_left₀ (by norm_num) hb _)

-- Sketch: Bound the barrier, residual and nonlinear terms separately
-- by monomials and compare their sum to the existing gap allowance.
theorem scaled_error (hb : 2 ≤ B) (hm : 1 ≤ m) (hm' : m ≤ B)
    (hl : 1 ≤ L) (hl' : L ≤ B) (hξ : 0 ≤ ξ) {τ C W : ℝ}
    (hw : W ≤ 2 * m * ξ) (hc : τ * C ≤ 200 * B ^ 2) :
    (1 + 30 * (m + 1) * ξ) * (3 * m) + 2 * B ^ 21 * W +
      τ * (2 * B ^ 21 * (576 * L ^ 2 * (30 * (m + 1) * ξ) * C)) ≤
        3 * m + 10000 * m ^ 3 * (B ^ 18) ^ 3 * ξ := by
  have hb' : 1 ≤ B := by linarith
  have hb0 : 0 < B := by linarith
  have hm0 : 0 < m := by linarith
  have hl0 : 0 < L := by linarith
  have hm2 : m + 1 ≤ 2 * B := by linarith
  have h₁ : 30 * (m + 1) * ξ * (3 * m) ≤ 30 * (2 * B) * ξ * (3 * B) := by gcongr
  have h₂ : 2 * B ^ 21 * W ≤ 2 * B ^ 21 * (2 * B * ξ) := by
    apply mul_le_mul_of_nonneg_left (hw.trans ?_) (by positivity)
    gcongr
  have h₃ : 2 * B ^ 21 * (576 * L ^ 2 * (30 * (m + 1) * ξ)) * (τ * C) ≤
      2 * B ^ 21 * (576 * B ^ 2 * (30 * (2 * B) * ξ)) * (200 * B ^ 2) := by
    apply (mul_le_mul_of_nonneg_left hc (by positivity :
      0 ≤ 2 * B ^ 21 * (576 * L ^ 2 * (30 * (m + 1) * ξ)))).trans
    gcongr
  have h₄ : 14000000 * B ^ 26 ≤ 10000 * m ^ 3 * (B ^ 18) ^ 3 := by
    have hn : (1400 : ℝ) ≤ B ^ 28 := (show (1400 : ℝ) ≤ 2 ^ 28 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) hb 28)
    have hm3 := one_le_pow₀ hm (n := 3)
    linarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ B ^ 26 by positivity),
      mul_le_mul_of_nonneg_right hm3 (show 0 ≤ B ^ 54 by positivity)]
  have h₅ := pow_le_pow_right₀ hb' (by decide : 2 ≤ 26)
  have h₆ := pow_le_pow_right₀ hb' (by decide : 22 ≤ 26)
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right h₄ hξ,
    mul_le_mul_of_nonneg_right h₅ hξ, mul_le_mul_of_nonneg_right h₆ hξ,
    mul_nonneg (pow_nonneg hb0.le 26) hξ]

end BlockFlow.Ipm.Nonlinear.Exit
