import Mathlib

/-! # Multiplicative error over nonnegative arithmetic

A zero reference has exactly zero approximation. Positive
references remain positive, which is sufficient to guarantee
that all safe denominator gates can be evaluated on rounded
predecessor values.
-/
namespace BlockFlow.Applications.Circuit.Precision

structure Rel (e x y : ℝ) : Prop where
  nonneg : 0 ≤ x
  lower : Real.exp (-e)*x ≤ y
  upper : y ≤ Real.exp e*x

namespace Rel

variable {e f x y a b : ℝ}

theorem approx_nonneg (h : Rel e x y) : 0 ≤ y :=
  (mul_nonneg (Real.exp_pos _).le h.nonneg).trans h.lower

theorem approx_pos (h : Rel e x y) (hx : 0 < x) : 0 < y :=
  (mul_pos (Real.exp_pos _) hx).trans_le h.lower

theorem zero_iff (h : Rel e x y) : y = 0 ↔ x = 0 := by
  constructor
  · intro hy
    by_contra hx
    exact (h.approx_pos (lt_of_le_of_ne h.nonneg (Ne.symm hx))).ne' hy
  · intro hx
    exact le_antisymm (by simpa [hx] using h.upper) h.approx_nonneg

theorem refl (hx : 0 ≤ x) : Rel 0 x x := by
  exact ⟨hx,by simp,by simp⟩

theorem mono (h : Rel e x y) (hef : e ≤ f) : Rel f x y :=
  ⟨h.nonneg,
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) h.nonneg).trans h.lower,
    h.upper.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hef) h.nonneg)⟩

theorem trans {z : ℝ} (h : Rel e x y) (h' : Rel f y z) : Rel (e+f) x z := by
  refine ⟨h.nonneg,?_,?_⟩
  · calc
      Real.exp (-(e+f))*x = Real.exp (-f)*(Real.exp (-e)*x) := by
        rw [show -(e+f) = -f + -e by ring,Real.exp_add]; ring
      _ ≤ Real.exp (-f)*y := mul_le_mul_of_nonneg_left h.lower (Real.exp_pos _).le
      _ ≤ z := h'.lower
  · calc
      z ≤ Real.exp f*y := h'.upper
      _ ≤ Real.exp f*(Real.exp e*x) := mul_le_mul_of_nonneg_left h.upper (Real.exp_pos _).le
      _ = Real.exp (e+f)*x := by rw [Real.exp_add]; ring

theorem add_same (h : Rel e x y) (h' : Rel e a b) : Rel e (x+a) (y+b) :=
  ⟨add_nonneg h.nonneg h'.nonneg,by rw [mul_add]; exact add_le_add h.lower h'.lower,
    by rw [mul_add]; exact add_le_add h.upper h'.upper⟩

theorem add (h : Rel e x y) (h' : Rel f a b) : Rel (max e f) (x+a) (y+b) :=
  (h.mono (le_max_left _ _)).add_same (h'.mono (le_max_right _ _))

theorem mul (h : Rel e x y) (h' : Rel f a b) : Rel (e+f) (x*a) (y*b) := by
  refine ⟨mul_nonneg h.nonneg h'.nonneg,?_,?_⟩
  · rw [show -(e+f) = -e + -f by ring,Real.exp_add,
      show Real.exp (-e)*Real.exp (-f)*(x*a) =
        (Real.exp (-e)*x)*(Real.exp (-f)*a) by ring]
    exact mul_le_mul h.lower h'.lower (mul_nonneg (Real.exp_pos _).le h'.nonneg) h.approx_nonneg
  · rw [Real.exp_add,show Real.exp e*Real.exp f*(x*a) =
        (Real.exp e*x)*(Real.exp f*a) by ring]
    exact mul_le_mul h.upper h'.upper h'.approx_nonneg (mul_nonneg (Real.exp_pos _).le h.nonneg)

theorem div (h : Rel e x y) (h' : Rel f a b) (ha : 0 < a) :
    Rel (e+f) (x/a) (y/b) := by
  refine ⟨div_nonneg h.nonneg ha.le,?_,?_⟩
  · calc
      Real.exp (-(e+f))*(x/a) = (Real.exp (-e)*x)/(Real.exp f*a) := by
        rw [show -(e+f) = -e + -f by ring,Real.exp_add,Real.exp_neg f]
        field_simp [(Real.exp_pos f).ne',ha.ne']
      _ ≤ y/b := div_le_div₀ h.approx_nonneg h.lower (h'.approx_pos ha) h'.upper
  · calc
      y/b ≤ (Real.exp e*x)/(Real.exp (-f)*a) :=
        div_le_div₀ (mul_nonneg (Real.exp_pos _).le h.nonneg) h.upper
          (mul_pos (Real.exp_pos _) ha) h'.lower
      _ = Real.exp (e+f)*(x/a) := by
        rw [Real.exp_add,Real.exp_neg f]
        field_simp [(Real.exp_pos f).ne',ha.ne']

/-- A symmetric logarithmic interval for positive values. -/
theorem log_error (h : Rel e x y) (hx : 0 < x) :
    |Real.log y - Real.log x| ≤ e := by
  have hy := h.approx_pos hx
  rw [abs_le]
  constructor
  · have hl : Real.log x-e ≤ Real.log y := (Real.le_log_iff_exp_le hy).mpr (by
      rw [show Real.log x-e = -e+Real.log x by ring,Real.exp_add,Real.exp_log hx]
      exact h.lower)
    linarith
  · have hu : Real.log y ≤ e+Real.log x := (Real.log_le_iff_le_exp hy).mpr (by
      rw [Real.exp_add,Real.exp_log hx]
      exact h.upper)
    linarith

/-- For a small cumulative exponent the interval implies an
ordinary relative-error bound, including the zero case. -/
theorem abs_error (h : Rel e x y) (he : 0 ≤ e) (he1 : e ≤ 1) :
    |y-x| ≤ 3*e*x := by
  have hbound := Real.exp_bound (x := e) (by simpa [abs_of_nonneg he] using he1)
    (n := 2) (by decide)
  have hexp : Real.exp e ≤ 1+3*e := by
    have hh := (abs_le.mp hbound).2
    norm_num [Finset.sum_range_succ,abs_of_nonneg he] at hh
    nlinarith [mul_nonneg he (sub_nonneg.mpr he1)]
  have hlo := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-e)) h.nonneg
  have hhi := mul_le_mul_of_nonneg_right hexp h.nonneg
  rw [abs_le]
  constructor <;> nlinarith [h.lower,h.upper,mul_nonneg he h.nonneg]

end Rel
end BlockFlow.Applications.Circuit.Precision
