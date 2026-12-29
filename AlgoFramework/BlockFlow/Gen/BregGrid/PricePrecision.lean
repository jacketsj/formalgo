import BlockFlow.Gen.BregGrid.LocalPrice
import BlockFlow.Gen.BregGrid.PriceCorrection

/-! Conservative polynomial error envelopes for sparse predictor and
right-side arithmetic. A common magnitude M bounds row counts and
all scalar magnitudes. This leaves explicit precision headroom for
nested predicted-price calculations. -/

namespace BlockFlow.Gen.BregGrid

/-- The exact dot and weighted sums accumulate only data errors. -/
theorem dotErrors_le {N M q : ℝ} (hM : 1 ≤ M) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hN : 0 ≤ N) (hNM : N ≤ M) :
    N * (q * q + 2 * M * q) ≤ 3 * M ^ 2 * q ∧ N * (q * q + (1 + 2 * M) * q) ≤ 4 * M ^ 2 * q := by
  have hM0 : 0 ≤ M := by linarith
  have hsq : q * q ≤ q := by nlinarith
  have hqm : q ≤ M * q := by nlinarith
  have hdot : q * q + 2 * M * q ≤ 3 * M * q := by linarith
  have hweight : q * q + (1 + 2 * M) * q ≤ 4 * M * q := by nlinarith
  constructor
  · calc
      _ ≤ N * (3 * M * q) := mul_le_mul_of_nonneg_left hdot hN
      _ ≤ M * (3 * M * q) := mul_le_mul_of_nonneg_right hNM (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ N * (4 * M * q) := mul_le_mul_of_nonneg_left hweight hN
      _ ≤ M * (4 * M * q) := mul_le_mul_of_nonneg_right hNM (by positivity)
      _ = _ := by ring

namespace PriceParams

/-- A public per-parameter error scale controls both the rounded rate
and the exponent after a sparse dot and weighted reduction. -/
theorem error_le_power {q ed ew M D : ℝ} (hM : 1 ≤ M) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hd : ed ≤ 3 * M ^ 2 * q) (hw : ew ≤ 4 * M ^ 2 * q) (hw0 : 0 ≤ ew) (hD : D ≤ M ^ 3) :
    exponentError q ed ew M D ≤ 4096 * M ^ 5 * q ∧ q + rateError q ew ≤ 4096 * M ^ 5 * q := by
  have hM0 : 0 ≤ M := by linarith
  have h2 : M ≤ M ^ 2 := by simpa using pow_le_pow_right₀ hM (show 1 ≤ 2 by decide)
  have h1 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hq2 : q ≤ M ^ 2 * q := by nlinarith
  have hMq : M * q ≤ M ^ 2 * q := mul_le_mul_of_nonneg_right h2 hq
  have hsq : q * q ≤ q := by nlinarith
  have hnum : numError q ed M ≤ 12 * M ^ 2 * q := by unfold numError; linarith
  have hrate : rateError q ew ≤ 1200 * M ^ 2 * q := by unfold rateError; linarith
  have hM3 : M + D + M * M ≤ 3 * M ^ 3 := by
    have h23 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by decide)
    nlinarith [h2.trans h23]
  have hprod : (M + D + M * M) * rateError q ew ≤ 3600 * M ^ 5 * q := by
    refine (mul_le_mul hM3 hrate ?_ (by positivity)).trans_eq (by ring)
    unfold rateError
    positivity
  have h25 : M ^ 2 * q ≤ M ^ 5 * q := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by decide)) hq
  constructor
  · unfold exponentError
    linarith [show q ≤ M ^ 5 * q from hq2.trans h25, hnum, hprod]
  · linarith [show q ≤ M ^ 5 * q from hq2.trans h25, hrate]

end PriceParams
end BlockFlow.Gen.BregGrid
