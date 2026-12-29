import BlockFlow.Gen.BregGrid.Regularizer
import Engine.FixedGridPriceError
import Engine.RealQuotientBounds

/-! The finite block - price correction for a single supported matrix
entry. It makes one exact signed product of the coefficient and primal
difference, one rounded quotient, then the capped inverse. The error
is measured relative to the exact correction at the same approximate
block response. -/

namespace BlockFlow.Gen.BregGrid
open Engine.FixedGrid Engine.FixedGrid.Price

structure CorrectionParams where
  price : ℝ
  coeff : ℝ
  old : ℝ
  new : ℝ
  rate : ℝ

namespace CorrectionParams

noncomputable def numerator (p : CorrectionParams) : ℝ := p.coeff * (p.new - p.old)
noncomputable def exponent (p : CorrectionParams) : ℝ := H p.price - p.numerator / p.rate
noncomputable def result (p : CorrectionParams) : ℝ := Hinv p.exponent

structure Approx (p : CorrectionParams) (x : CorrectionInput) (q M : ℝ) : Prop where
  scale_pos : 0 < x.1
  unit_le : 1 / (x.1 : ℝ) ≤ q
  price : |value x.1 x.2.2.1 - p.price| ≤ q
  coeff : |value x.1 x.2.2.2.1 - p.coeff| ≤ q
  old : |value x.1 x.2.2.2.2.1 - p.old| ≤ q
  new : |value x.1 x.2.2.2.2.2.1 - p.new| ≤ q
  rate : |value x.1 x.2.2.2.2.2.2 - p.rate| ≤ q
  rate_lower : 200 ≤ p.rate
  rate_repr_lower : 100 ≤ value x.1 x.2.2.2.2.2.2
  coeff_bound : |p.coeff| ≤ M
  old_bound : |p.old| ≤ M
  new_bound : |p.new| ≤ M

noncomputable def exponentError (q M : ℝ) : ℝ :=
  3 * q + (4 * q * q + 6 * M * q) / 100 + 2 * M * M * q / (200 * 100)

variable {p : CorrectionParams} {x : CorrectionInput} {q M : ℝ}

theorem Approx.exponent_error (h : p.Approx x q M) :
    |value x.1 (correctionExponent x) - p.exponent| ≤ exponentError q M := by
  let n := value x.1 x.2.2.2.1 * (value x.1 x.2.2.2.2.2.1 - value x.1 x.2.2.2.2.1)
  let r := value x.1 x.2.2.2.2.2.2
  let y := value x.1 (Dyadic.forward x.1 x.2.2.1)
  have hq : 0 ≤ q := (abs_nonneg _).trans h.price
  have hM : 0 ≤ M := (abs_nonneg _).trans h.coeff_bound
  have hdiff : |(value x.1 x.2.2.2.2.2.1 - value x.1 x.2.2.2.2.1) - (p.new - p.old)| ≤ 2 * q := by
    rw [show (value x.1 x.2.2.2.2.2.1 - value x.1 x.2.2.2.2.1) - (p.new - p.old) =
      (value x.1 x.2.2.2.2.2.1 - p.new) - (value x.1 x.2.2.2.2.1 - p.old) by ring]
    exact ((abs_sub _ _).trans (add_le_add h.new h.old)).trans_eq (by ring)
  have hdiffB : |p.new - p.old| ≤ 2 * M :=
    ((abs_sub _ _).trans (add_le_add h.new_bound h.old_bound)).trans_eq (by ring)
  have hn : |n - p.numerator| ≤ 4 * q * q + 6 * M * q := by
    unfold n numerator
    exact (Dot.product_error (h.coeff.trans (by linarith : q ≤ 2 * q)) hdiff
      h.coeff_bound hdiffB).trans_eq (by ring)
  have hnum : |p.numerator| ≤ 2 * M * M := by
    unfold numerator
    rw [abs_mul]
    exact (mul_le_mul h.coeff_bound hdiffB (abs_nonneg _) hM).trans_eq (by ring)
  have hratio : |n / r - p.numerator / p.rate| ≤
      (4 * q * q + 6 * M * q) / 100 + 2 * M * M * q / (200 * 100) := by
    refine (Engine.RealQuotientBounds.error hn h.rate (by norm_num) (by norm_num)
      h.rate_lower h.rate_repr_lower).trans (add_le_add le_rfl ?_)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum hq) (by norm_num)
  have hH : |y - H p.price| ≤ 2 * q :=
    (forward_approx h.scale_pos h.price).trans (by linarith [h.unit_le])
  have hc : |y - n / r - p.exponent| ≤
      2 * q + (4 * q * q + 6 * M * q) / 100 + 2 * M * M * q / (200 * 100) := by
    unfold exponent
    rw [show y - n / r - (H p.price - p.numerator / p.rate) =
      (y - H p.price) - (n / r - p.numerator / p.rate) by ring]
    exact ((abs_sub _ _).trans (add_le_add hH hratio)).trans_eq (by ring)
  have he : |value x.1 (correctionExponent x) - (y - n / r)| ≤ q :=
    (correctionExponent_error x h.scale_pos).le.trans h.unit_le
  exact ((abs_sub_le _ (y - n / r) _).trans (add_le_add he hc)).trans_eq
    (by unfold exponentError; ring)

/-- The finite output is an approximate actual correction under an
adequate inverse cap and small exponent error. -/
theorem correct_price_approx (h : p.Approx x q M)
    (he : exponentError q M ≤ 1 / 4) (hc : 2 * (1 + |p.result|) ≤ (x.2.1 : ℝ)) :
    |value x.1 (correctPrice x) - p.result| ≤ 2 * (1 + |p.result|) * exponentError q M := by
  have herr := h.exponent_error
  have hh : H p.result = p.exponent := H_Hinv _
  rw [← hh] at herr
  exact inverse_approx h.scale_pos herr he hc

end CorrectionParams
end BlockFlow.Gen.BregGrid
