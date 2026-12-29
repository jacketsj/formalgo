import BlockFlow.Ipm.Driver.StepSize

/-! Numeric margins at the sharpened grid's relative perturbation scale.
They are chosen independently of the current refinement index. -/

namespace BlockFlow.Ipm.GridTrim

/-- The relative perturbation is below one twenty-fourth, sufficient for
the strict group-load margin and the linear progress transfer. -/
theorem eta_small {B : ℝ} (hB : 2 ≤ B) : 1 / B ^ 202 ≤ 1 / 24 := by
  have hpow : 24 ≤ B ^ 202 := calc
    _ ≤ B ^ 5 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hB 5
      norm_num at h
      linarith
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hpow

/-- Even on the last scheduled refinement, the additive perturbation
margin is much smaller than the uninflated progress budget. -/
theorem eta_budget {B m Γ : ℝ} (hB : 2 ≤ B) (hm : m ≤ B) (hΓ : 1 / B ^ 169 ≤ Γ) :
    (1 / B ^ 202) * (3 * m) ≤ Γ / 32 := by
  have hBpos : 0 < B := by linarith
  have h96 : 96 ≤ B ^ 32 := calc
    _ ≤ B ^ 7 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hB 7
      norm_num at h
      linarith
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have hpow : 96 * B ^ 169 ≤ B ^ 201 := calc
    _ ≤ B ^ 32 * B ^ 169 := mul_le_mul_of_nonneg_right h96 (pow_nonneg hBpos.le _)
    _ = _ := by ring
  calc
    _ ≤ (1 / B ^ 202) * (3 * B) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 3 / B ^ 201 := by field_simp
    _ ≤ 3 / (96 * B ^ 169) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
    _ = (1 / B ^ 169) / 32 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hΓ (by norm_num)

end BlockFlow.Ipm.GridTrim
