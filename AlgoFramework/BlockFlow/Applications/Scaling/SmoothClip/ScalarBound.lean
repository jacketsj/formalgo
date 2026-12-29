import BlockFlow.Applications.Scaling.SmoothClip.Calculus

/-! # Relative curvature inequality for the quadratic continuation

Above one, the quadratic extension dominates the square, and
its logarithmic slope is at most the original exponent. Together
these inequalities preserve the curvature bound of the power
whenever the inner function is convex.
-/
namespace BlockFlow.Applications.Scaling.SmoothClip

theorem coef_two_le {p : ℕ} (hp : 2 ≤ p) : 2 ≤ coef p := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp
  rw [coef_eq]
  nlinarith only [h,mul_nonneg (by linarith : 0 ≤ (p : ℝ)-2)
    (by linarith : 0 ≤ (p : ℝ)-1)]

theorem sq_le_top {p : ℕ} (hp : 2 ≤ p) {t : ℝ} (ht : 1 ≤ t) : t^2 ≤ top p t := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 := mul_le_mul_of_nonneg_right hp' (sub_nonneg.mpr ht)
  have h2 := mul_le_mul_of_nonneg_right
    (show (1 : ℝ) ≤ coef p/2 from by linarith [coef_two_le hp]) (sq_nonneg (t-1))
  unfold top
  nlinarith only [h1,h2]

-- This is the exact slope comparison t H'(t) ≤ p H(t).
theorem slope_le {p : ℕ} (hp : 2 ≤ p) {t : ℝ} :
    t*((p : ℝ)+coef p*(t-1)) ≤ (p : ℝ)*top p t := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h := mul_nonneg (coef_nonneg p)
    (mul_nonneg (by linarith : 0 ≤ (p : ℝ)-2) (sq_nonneg (t-1)))
  unfold top
  rw [coef_eq] at h ⊢
  nlinarith only [h]

-- Sketch: Normalize the original power's second-derivative bound
-- by t^(p-2). Multiply by the new value and compare its two
-- nonnegative derivative contributions using the preceding lemmas.
theorem preserve {p : ℕ} (hp : 1 ≤ p) {L t d e : ℝ}
    (ht : 0 ≤ t) (he : 0 ≤ e)
    (hpow : (p : ℝ) * t ^ (p - 1) * e + coef p * t ^ (p - 2) * d ^ 2 ≤ L ^ 2 * t ^ p) :
    first p t*e + second p t*d^2 ≤ L^2*clip p t := by
  by_cases hle : t ≤ 1
  · simpa only [first,second,clip,splice,if_pos hle] using hpow
  have hgt : 1 < t := lt_of_not_ge hle
  by_cases hp1 : p = 1
  · subst p
    simpa [first,second,clip,splice,coef,top,hle] using hpow
  have hp2 : 2 ≤ p := by omega
  have htpos : 0 < t := by linarith
  have ht1 : t^(p-1) = t^(p-2)*t := by
    rw [← pow_succ]
    congr 1
    omega
  have ht2 : t^p = t^(p-2)*t^2 := by
    rw [← pow_add]
    congr 1
    omega
  rw [ht1,ht2] at hpow
  have hn : (p : ℝ)*t*e + coef p*d^2 ≤ L^2*t^2 := by
    apply le_of_mul_le_mul_right _ (pow_pos htpos (p-2))
    calc
      _ = (p : ℝ)*(t^(p-2)*t)*e + coef p*t^(p-2)*d^2 := by ring
      _ ≤ L^2*(t^(p-2)*t^2) := hpow
      _ = _ := by ring
  have htop := sq_le_top hp2 hgt.le
  have htop0 : 0 ≤ top p t := (sq_nonneg _).trans htop
  have hs := mul_le_mul_of_nonneg_right (slope_le (t := t) hp2) (mul_nonneg ht he)
  have hq := mul_le_mul_of_nonneg_right htop (mul_nonneg (coef_nonneg p) (sq_nonneg d))
  have hm := mul_le_mul_of_nonneg_right hn htop0
  simp only [first,second,clip,splice,if_neg hle]
  apply le_of_mul_le_mul_right _ (pow_pos htpos 2)
  nlinarith only [hs,hq,hm]

end BlockFlow.Applications.Scaling.SmoothClip
