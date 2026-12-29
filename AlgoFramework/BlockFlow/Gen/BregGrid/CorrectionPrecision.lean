import BlockFlow.Gen.BregGrid.PriceCorrection

/-! Uniform polynomial envelopes for the finite corrected price.
The response is held fixed, so only the finite product, quotient and
regularizer computations contribute to this error. -/

namespace BlockFlow.Gen.BregGrid.CorrectionParams

theorem exponentError_le {q M : ℝ} (hM : 1 ≤ M) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    exponentError q M ≤ 16 * M ^ 2 * q := by
  have hm2 : M ≤ M ^ 2 := by simpa using pow_le_pow_right₀ hM (show 1 ≤ 2 by decide)
  have h1 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hsq : q * q ≤ q := by nlinarith
  have hq2 : q ≤ M ^ 2 * q := by nlinarith
  have hMq : M * q ≤ M ^ 2 * q := mul_le_mul_of_nonneg_right hm2 hq
  unfold exponentError
  linarith

open Engine.FixedGrid Engine.FixedGrid.Price

theorem correct_price_error_le {p : CorrectionParams} {x : CorrectionInput} {q M : ℝ}
    (h : p.Approx x q M) (hM : 1 ≤ M) (hq1 : q ≤ 1)
    (hsmall : 16 * M ^ 2 * q ≤ 1 / 4) (hbound : |p.result| ≤ M)
    (hcap : 2 * (1 + M) ≤ (x.2.1 : ℝ)) :
    |value x.1 (correctPrice x) - p.result| ≤ 64 * M ^ 3 * q := by
  have hq : 0 ≤ q := (abs_nonneg _).trans h.price
  have he := exponentError_le hM hq hq1
  have hres := correct_price_approx h (he.trans hsmall)
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hbound) (by norm_num)).trans hcap)
  exact hres.trans (calc
    _ ≤ 2 * (1 + |p.result|) * (16 * M ^ 2 * q) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ 4 * M * (16 * M ^ 2 * q) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring)

end BlockFlow.Gen.BregGrid.CorrectionParams
