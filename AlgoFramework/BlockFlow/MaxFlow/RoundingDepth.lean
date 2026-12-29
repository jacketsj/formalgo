import BlockFlow.MaxFlow.ReductionSize
import BlockFlow.Ipm.Driver.ExitMargin

/-!
# L7: a single dyadic rounding depth for all thresholds

The exact-balance exit has absolute margin 1/(2 B¹⁸), where
B=2^ceil(log₂ R) and R is the uniform decision scale.
Choose b=24 ceil(log₂ R). With M≤R, the rounding error
(M+1)/2^b is at most B⁻²²; its total contribution to auxiliary
flow is at most B⁻²¹. These are the two bounds in decide_sound.
-/

namespace BlockFlow.MaxFlow.Input

open BlockFlow.Gen BlockFlow.Ipm.Driver

variable (P : Input)

/-- Uniform binary rounding depth. -/
noncomputable def decisionRoundBits : ℕ := 24 * scaleBits P.decisionScale

/-- The required rounding error fits the strict flow/slack margin,
and its auxiliary-flow sum is at most 1/8. -/
-- Sketch: Write the denominator as B²⁴, use M+1≤B², and compare powers.
theorem decisionRoundBits_bounds (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e) :
    ((((P.m + (2 * P.n + 2) : ℕ) : ℝ) + 1) / 2 ^ P.decisionRoundBits ≤
      exitMargin P.decisionScale) ∧
      (2 * (P.n : ℝ) + 2) * ((((P.m + (2 * P.n + 2) : ℕ) : ℝ) + 1) /
        2 ^ P.decisionRoundBits) ≤ 1 / 8 := by
  let B := dyadicScale P.decisionScale
  let M : ℝ := ((P.m + (2 * P.n + 2) : ℕ) : ℝ)
  have hB : 2 ≤ B := P.decisionScale_two_le.trans (le_dyadicScale _)
  have hB0 : 0 < B := by linarith
  have hsize := P.reduced_graphSize_le F hF hcap
  have hM : M ≤ B := by
    change (P.n : ℝ) + M ≤ P.decisionScale at hsize
    exact (show M ≤ P.decisionScale by linarith [Nat.cast_nonneg (α := ℝ) P.n]).trans
      (le_dyadicScale _)
  have hN : 2 * (P.n : ℝ) + 2 ≤ B := by
    have hh : 2 * (P.n : ℝ) + 2 ≤ M := by
      unfold M
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) P.m]
    exact hh.trans hM
  have hMb : M + 1 ≤ B ^ 2 := by nlinarith
  have hpow4 : (2 : ℝ) ≤ B ^ 4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB 4
    norm_num at hh
    linarith
  have hpow21 : (8 : ℝ) ≤ B ^ 21 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB 21
    norm_num at hh
    linarith
  have hD : (M + 1) / B ^ 24 ≤ 1 / B ^ 22 := calc
    _ ≤ B ^ 2 / B ^ 24 := div_le_div_of_nonneg_right hMb (pow_nonneg hB0.le _)
    _ = _ := by field_simp
  have hden : (2 : ℝ) ^ P.decisionRoundBits = B ^ 24 := by
    unfold B decisionRoundBits
    rw [dyadicScale_pow]
  change (M + 1) / 2 ^ P.decisionRoundBits ≤ exitMargin P.decisionScale ∧
    (2 * (P.n : ℝ) + 2) * ((M + 1) / 2 ^ P.decisionRoundBits) ≤ 1 / 8
  rw [hden]
  constructor
  · apply hD.trans
    change 1 / B ^ 22 ≤ 1 / (2 * B ^ 18)
    apply one_div_le_one_div_of_le (by positivity)
    rw [show B ^ 22 = B ^ 4 * B ^ 18 by ring]
    exact mul_le_mul_of_nonneg_right hpow4 (pow_nonneg hB0.le _)
  · calc
      _ ≤ B * (1 / B ^ 22) := mul_le_mul hN hD (by positivity) hB0.le
      _ = 1 / B ^ 21 := by field_simp
      _ ≤ _ := one_div_le_one_div_of_le (by norm_num) hpow21

/-- The rounding bit count is logarithmic in size and capacity. -/
-- Sketch: Substitute decisionScale_bits.
theorem decisionRoundBits_log :
    (P.decisionRoundBits : ℝ) ≤ 24 *
      (5 + 3 * Real.logb 2 ((P.n : ℝ) + P.m + 2) + Real.logb 2 ((P.capMax : ℝ) + 2)) := by
  unfold decisionRoundBits
  push_cast
  exact mul_le_mul_of_nonneg_left P.decisionScale_bits (by norm_num)

end BlockFlow.MaxFlow.Input
