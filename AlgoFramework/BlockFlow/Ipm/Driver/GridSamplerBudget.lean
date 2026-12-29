import BlockFlow.Ipm.Driver.GridPriceBudget
import BlockFlow.Rbcd.Scalar.GridSampler.Count
import BlockFlow.Rbcd.Scalar.GridTrial

/-! The same working grid pays the second source of finite stochastic
error, namely the rounded sampler's actual distribution. No increase
in the original trial's draw bits or iteration count is needed. -/

namespace BlockFlow.Ipm.Driver
open BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.Budget Finset

noncomputable def gridRateError (R : ℝ) (k : Nat) : ℝ :=
  1024 * (blockMagnitude R k)^4 * blockGridError R k

noncomputable def gridSamplerError (R : ℝ) (k : Nat) : ℝ :=
  (2 : ℝ)^36 * (blockMagnitude R k)^7 * blockGridError R k

/-- Conservative bound for the extra option-count error after it is
weighted by the original trial's potential bound. -/
theorem gridSamplerError_bound {S : SaddleSystem} {R U : ℝ} {k : Nat} (hR : 2 ≤ R)
    (hU : 0 ≤ U) (hUM : U ≤ blockMagnitude R k) (hp : (S.p : ℝ) ≤ blockMagnitude R k)
    (hq : (S.q : ℝ) ≤ blockMagnitude R k) :
    (gridRateError R k + blockGridError R k) * (S.p + S.q : ℝ) * (2 * (2048*U)^2) ≤
      gridSamplerError R k := by
  let M := blockMagnitude R k
  let q := blockGridError R k
  have hM := blockMagnitude_ge hR k
  have hM0 : 0 ≤ M := by linarith
  have hB0 : 0 ≤ dyadicScale R := by linarith [le_dyadicScale R]
  have hq0 : 0 ≤ q := div_nonneg zero_le_one (pow_nonneg hB0 _)
  have hpow : 1 ≤ M^4 := one_le_pow₀ hM
  have hE : gridRateError R k + q ≤ 4096 * M^4*q := by
    change 1024*M^4*q+q ≤ _
    have hh : q ≤ M^4*q := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow hq0
    linarith [mul_nonneg (pow_nonneg hM0 4) hq0]
  have hsq : 2 * (2048*U)^2 ≤ 2 * (2048*M)^2 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hUM (by norm_num)) 2) (by norm_num)
  calc
    _ ≤ (4096*M^4*q) * (2*M) * (2*(2048*M)^2) :=
      mul_le_mul (mul_le_mul hE (by linarith) (by positivity) (by positivity)) hsq (by positivity)
        (by positivity)
    _ = _ := by unfold gridSamplerError; change _ = (2 : ℝ)^36*M^7*q; ring

/-- The additional sampler error uses at most half of the original
local allowance at the public working precision. -/
theorem gridSamplerError_le {R : ℝ} (hR : 2 ≤ R) {k K : Nat} {ζ Λ : ℝ}
    (hΛ : 0 ≤ Λ) (he : 1 / dyadicScale R ^ (33*k+1366) ≤ localError ζ K Λ) :
    gridSamplerError R k ≤ allowance ζ K / 2 := by
  let B := dyadicScale R
  let M := blockMagnitude R k
  let q := blockGridError R k
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hB0 : 0 < B := by linarith
  have hq0 : 0 ≤ q := div_nonneg zero_le_one (pow_nonneg hB0.le _)
  have hM0 : 0 ≤ M := by unfold M blockMagnitude; positivity
  have hnoise : gridSamplerError R k ≤ 1 / B ^ (78*k+2550) := by
    change (2 : ℝ)^36*M^7*q ≤ _
    calc
      _ ≤ B^36*M^7*q := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hB _) (by positivity)) hq0
      _ ≤ _ := by
        have hpow : B^36*M^7 = B^(28*k+736) := by
          unfold M blockMagnitude B
          rw [← pow_mul,← pow_add,show 36+(4*k+100)*7=28*k+736 by omega]
        rw [hpow]
        change B^(28*k+736)*(1/B^(106*k+3286)) ≤ 1/B^(78*k+2550)
        rw [show B^(106*k+3286) = B^(28*k+736)*B^(78*k+2550) by
          rw [← pow_add,show 106*k+3286=(28*k+736)+(78*k+2550) by omega]]
        field_simp
        exact le_rfl
  have hhalf : 1 / B^(78*k+2550) ≤ (1/B^(33*k+1366))/2 := by
    rw [div_div]
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    calc
      _ ≤ B^(33*k+1366)*B := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = B^(33*k+1367) := by rw [← pow_succ]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have hE0 : 0 ≤ localError ζ K Λ := (by positivity : 0 ≤ 1/B^(33*k+1366)).trans he
  have hE : localError ζ K Λ ≤ allowance ζ K := calc
    _ ≤ (1+Λ)*localError ζ K Λ := by nlinarith [mul_nonneg hΛ hE0]
    _ = _ := mul_div_cancel₀ _ (by positivity : 1+Λ ≠ 0)
  exact hnoise.trans (hhalf.trans (div_le_div_of_nonneg_right (he.trans hE) (by norm_num)))

end BlockFlow.Ipm.Driver
