import BlockFlow.Gen.BregGrid.Regularizer
import Engine.FixedGridPriceError
import Engine.FixedGridPriceCached
import Engine.RealQuotientBounds

/-! Common scalar error accounting for a predicted price or a block
right side. The base value, offset, and µ are rounded on the common
grid; the dot product and weighted sum may be cached exact integer
reductions or newly evaluated sparse reductions. Their errors are
explicitly retained. -/

namespace BlockFlow.Gen.BregGrid
open Engine.FixedGrid Engine.FixedGrid.Price

structure PriceParams where
  base : ℝ
  offset : ℝ
  mu : ℝ
  dot : ℝ
  weight : ℝ

namespace PriceParams

noncomputable def rate (p : PriceParams) : ℝ := 200 * (1 + |p.base| + |p.offset| + p.weight)
noncomputable def predNum (p : PriceParams) : ℝ := p.offset + p.dot + p.mu * H p.base
noncomputable def rhsNum (p : PriceParams) : ℝ := p.dot - p.mu * H p.base
noncomputable def predExponent (p : PriceParams) : ℝ := H p.base - p.predNum / p.rate
noncomputable def rhs (p : PriceParams) : ℝ := H p.base + p.rhsNum / p.rate
noncomputable def prediction (p : PriceParams) : ℝ := Hinv p.predExponent

/-- Uniform input / header error q, separate dot and weighted - summary
errors, and magnitude caps on the true data. -/
structure Approx (p : PriceParams) (z : Prepared) (q ed ew M D : ℝ) : Prop where
  scale_pos : 0 < z.1.1
  unit_le : 1 / (z.1.1 : ℝ) ≤ q
  base : |value z.1.1 z.1.2.1 - p.base| ≤ q
  offset : |value z.1.1 z.1.2.2.1 - p.offset| ≤ q
  mu : |value z.1.1 z.1.2.2.2 - p.mu| ≤ q
  h_forward : z.2.2 = Dyadic.forward z.1.1 z.1.2.1
  dot : |Dot.dotValue z.1.1 z.2.1 - p.dot| ≤ ed
  weight : |Dot.weightValue z.1.1 z.2.1 - p.weight| ≤ ew
  base_bound : |p.base| ≤ M
  offset_bound : |p.offset| ≤ M
  mu_bound : |p.mu| ≤ M
  dot_bound : |p.dot| ≤ D
  weight_nonneg : 0 ≤ p.weight

noncomputable def rateError (q ew : ℝ) : ℝ := 200 * (2 * q + ew)
noncomputable def numError (q ed M : ℝ) : ℝ := q + ed + 4 * q * q + 4 * M * q
noncomputable def exponentError (q ed ew M D : ℝ) : ℝ :=
  3 * q + numError q ed M / 200 + (M + D + M * M) * rateError q ew / (200 * 200)

variable {p : PriceParams} {z : Prepared} {q ed ew M D : ℝ}

theorem Approx.q_nonneg (h : p.Approx z q ed ew M D) : 0 ≤ q := (abs_nonneg _).trans h.base

theorem Approx.rate_ge (h : p.Approx z q ed ew M D) : 200 ≤ p.rate := by
  unfold rate
  linarith [abs_nonneg p.base,abs_nonneg p.offset,h.weight_nonneg]

theorem Approx.H_error (h : p.Approx z q ed ew M D) : |value z.1.1 z.2.2 - H p.base| ≤ 2 * q := by
  rw [h.h_forward]
  exact (forward_approx h.scale_pos h.base).trans (by linarith [h.unit_le])

theorem Approx.rate_error (h : p.Approx z q ed ew M D) :
    |rateValue z.1 z.2.1 - p.rate| ≤ rateError q ew := by
  have ha := (abs_abs_sub_abs_le_abs_sub _ _).trans h.base
  have hb := (abs_abs_sub_abs_le_abs_sub _ _).trans h.offset
  unfold rateValue rate rateError
  rw [show 200 * (1 + |value z.1.1 z.1.2.1| + |value z.1.1 z.1.2.2.1| +
      Dot.weightValue z.1.1 z.2.1) -
    200 * (1 + |p.base| + |p.offset| + p.weight) =
    200 * ((|value z.1.1 z.1.2.1| - |p.base|) + (|value z.1.1 z.1.2.2.1| - |p.offset|) +
      (Dot.weightValue z.1.1 z.2.1 - p.weight)) by ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 200)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith [h.weight]

theorem Approx.muH_error (h : p.Approx z q ed ew M D) :
    |value z.1.1 z.1.2.2.2 * value z.1.1 z.2.2 - p.mu * H p.base| ≤ 4 * q * q + 4 * M * q := by
  have hμ := h.mu.trans (by linarith [h.q_nonneg] : q ≤ 2 * q)
  have hH := (abs_H_le_abs p.base).trans h.base_bound
  exact (Dot.product_error hμ h.H_error h.mu_bound hH).trans_eq (by ring)

theorem Approx.predNum_error (h : p.Approx z q ed ew M D) :
    |predNumValue z - p.predNum| ≤ numError q ed M := by
  unfold predNumValue predNum numError
  rw [show value z.1.1 z.1.2.2.1 + Dot.dotValue z.1.1 z.2.1 +
    value z.1.1 z.1.2.2.2 * value z.1.1 z.2.2 - (p.offset + p.dot + p.mu * H p.base) =
    (value z.1.1 z.1.2.2.1 - p.offset) + (Dot.dotValue z.1.1 z.2.1 - p.dot)+
      (value z.1.1 z.1.2.2.2 * value z.1.1 z.2.2 - p.mu * H p.base) by ring]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add h.offset h.dot) h.muH_error).trans_eq (by ring))

theorem Approx.rhsNum_error (h : p.Approx z q ed ew M D) :
    |rhsNumValue z - p.rhsNum| ≤ numError q ed M := by
  unfold rhsNumValue rhsNum numError
  rw [show Dot.dotValue z.1.1 z.2.1 - value z.1.1 z.1.2.2.2 * value z.1.1 z.2.2 -
    (p.dot - p.mu * H p.base) = (Dot.dotValue z.1.1 z.2.1 - p.dot)-
      (value z.1.1 z.1.2.2.2 * value z.1.1 z.2.2 - p.mu * H p.base) by ring]
  exact (abs_sub _ _).trans ((add_le_add h.dot h.muH_error).trans (by linarith [h.q_nonneg]))

theorem Approx.predNum_abs (h : p.Approx z q ed ew M D) : |p.predNum| ≤ M + D + M * M := by
  have hM := (abs_nonneg _).trans h.base_bound
  unfold predNum
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul]
  exact add_le_add (add_le_add h.offset_bound h.dot_bound)
    (mul_le_mul h.mu_bound ((abs_H_le_abs _).trans h.base_bound) (abs_nonneg _) hM)

theorem Approx.rhsNum_abs (h : p.Approx z q ed ew M D) : |p.rhsNum| ≤ M + D + M * M := by
  have hM := (abs_nonneg _).trans h.base_bound
  unfold rhsNum
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  linarith [add_le_add h.dot_bound
    (mul_le_mul h.mu_bound ((abs_H_le_abs _).trans h.base_bound) (abs_nonneg _) hM)]

private theorem ratio_bound (h : p.Approx z q ed ew M D) {u v : ℝ}
    (he : |u - v| ≤ numError q ed M) (hv : |v| ≤ M + D + M * M) :
    |u / rateValue z.1 z.2.1 - v / p.rate| ≤
      numError q ed M / 200 + (M + D + M * M) * rateError q ew / (200 * 200) := by
  have h₁ := Engine.RealQuotientBounds.error he h.rate_error (by norm_num) (by norm_num)
    h.rate_ge (rateValue_ge _ _)
  refine h₁.trans (add_le_add le_rfl ?_)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv
    ((abs_nonneg _).trans h.rate_error)) (by norm_num)

/-- Finite prediction exponent error, before applying Hinv. -/
theorem Approx.pred_error (h : p.Approx z q ed ew M D) :
    |value z.1.1 (predictionExponent z) - p.predExponent| ≤ exponentError q ed ew M D := by
  have he := (predictionExponent_error z h.scale_pos).le.trans h.unit_le
  have hq := ratio_bound h h.predNum_error h.predNum_abs
  have hH := h.H_error
  let mid := value z.1.1 z.2.2 - predNumValue z / rateValue z.1 z.2.1
  have hc : |mid - p.predExponent| ≤
      2 * q + numError q ed M / 200 + (M + D + M * M) * rateError q ew / (200 * 200) := by
    unfold mid predExponent
    rw [show value z.1.1 z.2.2 - predNumValue z / rateValue z.1 z.2.1 -
      (H p.base - p.predNum / p.rate) = (value z.1.1 z.2.2 - H p.base)-
        (predNumValue z / rateValue z.1 z.2.1 - p.predNum / p.rate) by ring]
    exact (abs_sub _ _).trans ((add_le_add hH hq).trans_eq (by ring))
  exact ((abs_sub_le _ mid _).trans (add_le_add he hc)).trans_eq (by unfold exponentError; ring)

/-- Finite block right - side error and final rounded rate error. -/
theorem Approx.rhs_error (h : p.Approx z q ed ew M D) :
    |value z.1.1 (rhsExponent z) - p.rhs| ≤ exponentError q ed ew M D := by
  have he := (rhsExponent_error z h.scale_pos).le.trans h.unit_le
  have hq := ratio_bound h h.rhsNum_error h.rhsNum_abs
  have hH := h.H_error
  let mid := value z.1.1 z.2.2 + rhsNumValue z / rateValue z.1 z.2.1
  have hc : |mid - p.rhs| ≤
      2 * q + numError q ed M / 200 + (M + D + M * M) * rateError q ew / (200 * 200) := by
    unfold mid rhs
    rw [show value z.1.1 z.2.2 + rhsNumValue z / rateValue z.1 z.2.1 -
      (H p.base + p.rhsNum / p.rate) = (value z.1.1 z.2.2 - H p.base)+
        (rhsNumValue z / rateValue z.1 z.2.1 - p.rhsNum / p.rate) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hH hq).trans_eq (by ring))
  exact ((abs_sub_le _ mid _).trans (add_le_add he hc)).trans_eq (by unfold exponentError; ring)

theorem Approx.rate_grid_error (h : p.Approx z q ed ew M D) :
    |value z.1.1 (Price.rate z) - p.rate| ≤ q + rateError q ew :=
  (abs_sub_le _ (rateValue z.1 z.2.1) _).trans
    (add_le_add ((Price.rate_error z h.scale_pos).le.trans h.unit_le) h.rate_error)

/-- The actual inverse calculation in the cached predictor. This uses
its mathematical output cap, and the exponent error controls the
returned price error. -/
theorem cached_predict_approx {x : CachedInput} (h : p.Approx (cachedPrepare x) q ed ew M D)
    (he : exponentError q ed ew M D ≤ 1 / 4) (hc : 2 * (1 + |p.prediction|) ≤ (x.1 : ℝ)) :
    |value x.2.1.1 (cachedPredict x) - p.prediction| ≤
      2 * (1 + |p.prediction|) * exponentError q ed ew M D := by
  have herr := h.pred_error
  have hh : H p.prediction = p.predExponent := H_Hinv _
  rw [← hh] at herr
  exact inverse_approx h.scale_pos herr he hc

end PriceParams
end BlockFlow.Gen.BregGrid
