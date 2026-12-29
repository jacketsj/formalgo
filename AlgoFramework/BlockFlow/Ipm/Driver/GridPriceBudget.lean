import BlockFlow.Ipm.Driver.BlockGridSettings
import BlockFlow.Gen.BregGrid.CorrectionPrecision
import BlockFlow.Rbcd.Budget.Noise

/-! Numerical headroom for rounding the price step. The working grid
already used by the nested block solver is sufficient. The stronger
local perturbation bound includes every price coordinate (even if only
a sparse subset is changed) and the Bregman Lipschitz factor. -/

namespace BlockFlow.Ipm.Driver
open BlockFlow.Gen BlockFlow.Gen.BregGrid BlockFlow.Rbcd.Budget

noncomputable def priceGridError (R : ℝ) (k : Nat) : ℝ :=
  64 * (blockMagnitude R k) ^ 3 * scalarGridError R k

noncomputable def priceLyapError (R : ℝ) (k : Nat) : ℝ :=
  512 * (blockMagnitude R k) ^ 5 * scalarGridError R k

/-- These previously chosen scalar settings also pay the correction's
input/exponent error; no stronger physical grid is needed. -/
theorem priceGrid_bounds {R : ℝ} (hR : 2 ≤ R) (k : Nat) :
    0 ≤ scalarGridError R k ∧ scalarGridError R k ≤ 1 ∧
    predictedError R k ≤ scalarGridError R k ∧
    16 * (blockMagnitude R k) ^ 2 * scalarGridError R k ≤ 1 / 4 ∧
    0 ≤ priceGridError R k ∧ priceGridError R k ≤ 1 := by
  let B := dyadicScale R
  let M := blockMagnitude R k
  let q := scalarGridError R k
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hB0 : 0 < B := by linarith
  have hM : 1 ≤ M := blockMagnitude_ge hR k
  have hM0 : 0 ≤ M := by linarith
  have hq : 0 ≤ q := by unfold q scalarGridError; positivity
  have hq1 : q ≤ 1 := (div_le_one (pow_pos hB0 _)).2 (one_le_pow₀ (by linarith))
  have hy0 : 0 ≤ predictedError R k := by unfold predictedError blockGridError blockMagnitude; positivity
  have hp5 : 1 ≤ M ^ 5 := one_le_pow₀ hM
  have hy : predictedError R k ≤ q := by
    apply le_trans _ (blockGrid_budget hR k).1
    unfold blockCoeffsError
    change predictedError R k ≤ 4096 * M ^ 5 * predictedError R k
    nlinarith [mul_le_mul_of_nonneg_right hp5 hy0]
  have he : 64 * M ^ 3 * q ≤ 1 := by
    have hden : 64 * M ^ 3 ≤ B ^ (62 * k + 2160) := calc
      _ ≤ B ^ 6 * M ^ 3 := mul_le_mul_of_nonneg_right (constant_le_power hB (by norm_num))
        (pow_nonneg hM0 _)
      _ = B ^ (12 * k + 306) := by
        unfold M blockMagnitude B
        rw [← pow_mul,← pow_add,show 6 + (4*k+100)*3 = 12*k+306 by omega]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
    change 64 * M ^ 3 * (1 / B ^ (62*k+2160)) ≤ 1
    rw [mul_one_div]
    exact (div_le_one (by positivity)).2 hden
  have hm23 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by decide)
  have hs := mul_le_mul_of_nonneg_right hm23 hq
  exact ⟨hq,hq1,hy,by linarith,by unfold priceGridError; positivity,he⟩

/-- Rounded prices use at most one half of the original per-step
allowance, even at the smallest admissible local tolerance. -/
theorem priceLyapError_le {R : ℝ} (hR : 2 ≤ R) {k K : Nat} {ζ Λ : ℝ}
    (hΛ : 0 ≤ Λ) (he : 1 / dyadicScale R ^ (33 * k + 1366) ≤ localError ζ K Λ) :
    priceLyapError R k ≤ allowance ζ K / 2 := by
  let B := dyadicScale R
  let M := blockMagnitude R k
  let q := scalarGridError R k
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hB0 : 0 < B := by linarith
  have hq0 : 0 ≤ q := by unfold q scalarGridError; positivity
  have hk : 0 ≤ M ^ 5 := by unfold M blockMagnitude; positivity
  have hnoise : priceLyapError R k ≤ 1 / B ^ (42 * k + 1651) := by
    change 512 * M ^ 5 * q ≤ _
    calc
      _ ≤ B ^ 9 * M ^ 5 * q := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (constant_le_power hB (by norm_num)) hk) hq0
      _ = _ := by
        have hpow : B ^ 9 * M ^ 5 = B ^ (20*k+509) := by
          unfold M blockMagnitude B
          rw [← pow_mul,← pow_add,show 9+(4*k+100)*5=20*k+509 by omega]
        rw [hpow]
        change B ^ (20*k+509) * (1 / B ^ (62*k+2160)) = 1 / B ^ (42*k+1651)
        rw [show B ^ (62*k+2160) = B ^ (20*k+509) * B ^ (42*k+1651) by
          rw [← pow_add,show 62*k+2160=(20*k+509)+(42*k+1651) by omega]]
        field_simp
  have hhalf : 1 / B ^ (42*k+1651) ≤ (1 / B ^ (33*k+1366)) / 2 := by
    rw [div_div]
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    calc
      _ ≤ B ^ (33*k+1366) * B := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = B ^ (33*k+1367) := by rw [← pow_succ]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have hE0 : 0 ≤ localError ζ K Λ := (by positivity : 0 ≤ 1 / B ^ (33*k+1366)).trans he
  have hE : localError ζ K Λ ≤ allowance ζ K := by
    calc
      _ ≤ (1+Λ) * localError ζ K Λ := by nlinarith [mul_nonneg hΛ hE0]
      _ = _ := mul_div_cancel₀ _ (by positivity : 1+Λ ≠ 0)
  exact hnoise.trans (hhalf.trans (div_le_div_of_nonneg_right (he.trans hE) (by norm_num)))

end BlockFlow.Ipm.Driver
