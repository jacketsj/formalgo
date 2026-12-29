import Mathlib.Tactic

/-! Error propagation for a pair of real quotients with explicit
positive denominator margins. It applies equally to exact rational
interpretations of finite grid data and to analytical perturbations. -/

namespace Engine.RealQuotientBounds

/-- Both denominators may vary, with separate lower bounds. -/
theorem error {x y u v ex ey D D' : ℝ}
    (hx : |u - x| ≤ ex) (hy : |v - y| ≤ ey)
    (hD : 0 < D) (hD' : 0 < D') (hd : D ≤ y) (hd' : D' ≤ v) :
    |u / v - x / y| ≤ ex / D' + |x| * ey / (D * D') := by
  have hv : 0 < v := hD'.trans_le hd'
  have hypos : 0 < y := hD.trans_le hd
  have hex := (abs_nonneg _).trans hx
  have hey := (abs_nonneg _).trans hy
  have h₁ : |u - x| / v ≤ ex / D' :=
    (div_le_div_of_nonneg_right hx hv.le).trans (div_le_div_of_nonneg_left hex hD' hd')
  have h₂ : |x| * |y - v| / (y * v) ≤ |x| * ey / (D * D') := by
    rw [abs_sub_comm y v]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      (mul_nonneg hypos.le hv.le)).trans ?_
    exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) hey) (mul_pos hD hD')
      (mul_le_mul hd hd' hD'.le hypos.le)
  rw [show u / v - x / y = (u - x) / v + x * (y - v) / (y * v) by field_simp; ring]
  exact (abs_add_le _ _).trans (by
    simpa only [abs_div, abs_mul, abs_of_pos hv, abs_of_pos hypos] using add_le_add h₁ h₂)

/-- The rational barrier part has a uniform parameter error on any range
where the original and represented barrier denominators are at least d
and the rates are at least r. The t argument is held fixed. -/
theorem barrier_error {A B R h A' B' R' h' t errA errB errR errh d r : ℝ}
    (hA : |A' - A| ≤ errA) (hB : |B' - B| ≤ errB)
    (hR : |R' - R| ≤ errR) (hh : |h' - h| ≤ errh)
    (hd : 0 < d) (hr : 0 < r)
    (hD : d ≤ 1 + h * t) (hD' : d ≤ 1 + h' * t) (hRate : r ≤ R) (hRate' : r ≤ R') :
    |(A' - B' / (1 + h' * t)) / R' - (A - B / (1 + h * t)) / R| ≤
      (errA + errB / d + |B| * errh * |t| / (d * d)) / r + (|A| + |B| / d) * errR / (r * r) := by
  have hdiff : |(1 + h' * t) - (1 + h * t)| ≤ errh * |t| := by
    rw [show (1 + h' * t) - (1 + h * t) = (h' - h) * t by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
  have hq := error hB hdiff hd hd hD hD'
  have hN : |(A' - B' / (1 + h' * t)) - (A - B / (1 + h * t))| ≤
      errA + errB / d + |B| * errh * |t| / (d * d) := by
    rw [show (A' - B' / (1 + h' * t)) - (A - B / (1 + h * t)) =
      (A' - A) + -(B' / (1 + h' * t) - B / (1 + h * t)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith only [hA,hq,show |B| * (errh * |t|) / (d * d) = |B| * errh * |t| / (d * d) by ring]
  have hmag : |A - B / (1 + h * t)| ≤ |A| + |B| / d := by
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_div, abs_of_pos (hd.trans_le hD)]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (abs_nonneg _) hd hD)
  have hq' := error hN hR hr hr hRate hRate'
  refine hq'.trans (add_le_add le_rfl ?_)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmag
    ((abs_nonneg _).trans hR)) (mul_nonneg hr.le hr.le)

end Engine.RealQuotientBounds
