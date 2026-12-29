import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Barycentric coordinates in an oriented complex wedge

Two complex vectors with positive oriented area form a real basis.  The
determinant formulas below express every point between their rays as a
nonnegative barycentric combination and give a uniform radial bound placing
that combination in their triangle with the origin.
-/

namespace SdpBounds
namespace ComplexWedgeBarycentric

/-- The real oriented area of the ordered pair `(z,w)`. -/
def orientedCross (z w : ℂ) : ℝ :=
  z.re * w.im - z.im * w.re

theorem orientedCross_self (z : ℂ) :
    orientedCross z z = 0 := by
  unfold orientedCross
  ring

theorem orientedCross_swap (z w : ℂ) :
    orientedCross w z = -orientedCross z w := by
  unfold orientedCross
  ring

theorem orientedCross_add_left (x y z : ℂ) :
    orientedCross (x + y) z =
      orientedCross x z + orientedCross y z := by
  unfold orientedCross
  simp only [Complex.add_re, Complex.add_im]
  ring

theorem orientedCross_add_right (x y z : ℂ) :
    orientedCross x (y + z) =
      orientedCross x y + orientedCross x z := by
  unfold orientedCross
  simp only [Complex.add_re, Complex.add_im]
  ring

theorem orientedCross_real_smul_left
    (a : ℝ) (x y : ℂ) :
    orientedCross (a • x) y =
      a * orientedCross x y := by
  unfold orientedCross
  simp only [Complex.smul_re, Complex.smul_im]
  ring

theorem orientedCross_real_smul_right
    (a : ℝ) (x y : ℂ) :
    orientedCross x (a • y) =
      a * orientedCross x y := by
  unfold orientedCross
  simp only [Complex.smul_re, Complex.smul_im]
  ring

theorem orientedCross_eq_conj_mul_im (z w : ℂ) :
    orientedCross z w = (starRingEnd ℂ z * w).im := by
  simp [orientedCross, Complex.mul_im]
  ring

theorem orientedCross_polar
    (r s φ ψ : ℝ) :
    orientedCross
        ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
        ((s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) =
      r * s * Real.sin (ψ - φ) := by
  unfold orientedCross
  simp only [Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_one,
    add_zero, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  rw [Real.sin_sub]
  ring

theorem orientedCross_polar_nonneg
    {r s φ ψ : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hφψ : 0 ≤ ψ - φ)
    (hwidth : ψ - φ ≤ Real.pi) :
    0 ≤
      orientedCross
        ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
        ((s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) := by
  rw [orientedCross_polar]
  exact mul_nonneg (mul_nonneg hr hs)
    (Real.sin_nonneg_of_nonneg_of_le_pi hφψ hwidth)

theorem orientedCross_polar_pos
    {r s φ ψ : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hφψ : 0 < ψ - φ)
    (hwidth : ψ - φ < Real.pi) :
    0 <
      orientedCross
        ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
        ((s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) := by
  rw [orientedCross_polar]
  exact mul_pos (mul_pos hr hs)
    (Real.sin_pos_of_pos_of_lt_pi hφψ hwidth)

theorem abs_orientedCross_le_norm_mul (z w : ℂ) :
    |orientedCross z w| ≤ ‖z‖ * ‖w‖ := by
  rw [orientedCross_eq_conj_mul_im]
  calc
    |(starRingEnd ℂ z * w).im| ≤
        ‖starRingEnd ℂ z * w‖ :=
      Complex.abs_im_le_norm _
    _ = ‖z‖ * ‖w‖ := by simp [norm_mul]

/-- Coefficient of the first boundary vector. -/
noncomputable def leftCoeff (a b z : ℂ) : ℝ :=
  orientedCross z b / orientedCross a b

/-- Coefficient of the second boundary vector. -/
noncomputable def rightCoeff (a b z : ℂ) : ℝ :=
  orientedCross a z / orientedCross a b

theorem leftCoeff_nonneg
    {a b z : ℂ}
    (hab : 0 < orientedCross a b)
    (hzb : 0 ≤ orientedCross z b) :
    0 ≤ leftCoeff a b z :=
  div_nonneg hzb hab.le

theorem rightCoeff_nonneg
    {a b z : ℂ}
    (hab : 0 < orientedCross a b)
    (haz : 0 ≤ orientedCross a z) :
    0 ≤ rightCoeff a b z :=
  div_nonneg haz hab.le

/-- Cramer's rule in the real plane underlying `ℂ`. -/
theorem left_smul_add_right_smul
    {a b z : ℂ}
    (hab : orientedCross a b ≠ 0) :
    leftCoeff a b z • a + rightCoeff a b z • b = z := by
  have hab₁ :
      a.re * b.im - b.re * a.im ≠ 0 := by
    simpa [orientedCross, mul_comm] using hab
  have hab₂ :
      -(a.im * b.re) + b.im * a.re ≠ 0 := by
    rw [show
      -(a.im * b.re) + b.im * a.re =
        orientedCross a b by
      unfold orientedCross
      ring]
    exact hab
  unfold leftCoeff rightCoeff
  apply Complex.ext <;>
    simp only [Complex.add_re,
      Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul, div_eq_mul_inv]
  · unfold orientedCross
    rw [show
      (z.re * b.im - z.im * b.re) *
            (a.re * b.im - a.im * b.re)⁻¹ * a.re +
          (a.re * z.im - a.im * z.re) *
            (a.re * b.im - a.im * b.re)⁻¹ * b.re =
        z.re *
          ((a.re * b.im - a.im * b.re) *
            (a.re * b.im - a.im * b.re)⁻¹) by ring,
      mul_inv_cancel₀ (by
        simpa [orientedCross] using hab),
      mul_one]
  · unfold orientedCross
    rw [show
      (z.re * b.im - z.im * b.re) *
            (a.re * b.im - a.im * b.re)⁻¹ * a.im +
          (a.re * z.im - a.im * z.re) *
            (a.re * b.im - a.im * b.re)⁻¹ * b.im =
        z.im *
          ((a.re * b.im - a.im * b.re) *
            (a.re * b.im - a.im * b.re)⁻¹) by ring,
      mul_inv_cancel₀ (by
        simpa [orientedCross] using hab),
      mul_one]

theorem leftCoeff_le
    {a b z : ℂ}
    (hab : 0 < orientedCross a b)
    (hzb : 0 ≤ orientedCross z b) :
    leftCoeff a b z ≤
      ‖z‖ * ‖b‖ / orientedCross a b := by
  apply (div_le_div_iff_of_pos_right hab).mpr
  exact
    (le_abs_self _).trans
      (abs_orientedCross_le_norm_mul z b)

theorem rightCoeff_le
    {a b z : ℂ}
    (hab : 0 < orientedCross a b)
    (haz : 0 ≤ orientedCross a z) :
    rightCoeff a b z ≤
      ‖a‖ * ‖z‖ / orientedCross a b := by
  apply (div_le_div_iff_of_pos_right hab).mpr
  exact
    (le_abs_self _).trans
      (abs_orientedCross_le_norm_mul a z)

/-- A radial condition guaranteeing that the two nonnegative coefficients
sum to less than one. -/
theorem coeff_sum_lt_one
    {a b z : ℂ}
    (hab : 0 < orientedCross a b)
    (hzb : 0 ≤ orientedCross z b)
    (haz : 0 ≤ orientedCross a z)
    (hz :
      ‖z‖ <
        orientedCross a b / (‖a‖ + ‖b‖)) :
    leftCoeff a b z + rightCoeff a b z < 1 := by
  have ha : 0 < ‖a‖ := by
    by_contra h
    have ha0 : a = 0 := norm_eq_zero.mp (le_antisymm (le_of_not_gt h) (norm_nonneg a))
    subst a
    simp [orientedCross] at hab
  have hb : 0 < ‖b‖ := by
    by_contra h
    have hb0 : b = 0 := norm_eq_zero.mp (le_antisymm (le_of_not_gt h) (norm_nonneg b))
    subst b
    simp [orientedCross] at hab
  have hden : 0 < ‖a‖ + ‖b‖ := add_pos ha hb
  have hleft := leftCoeff_le hab hzb
  have hright := rightCoeff_le hab haz
  have hbound :
      leftCoeff a b z + rightCoeff a b z ≤
        ‖z‖ * (‖a‖ + ‖b‖) /
          orientedCross a b := by
    calc
      leftCoeff a b z + rightCoeff a b z ≤
          ‖z‖ * ‖b‖ / orientedCross a b +
            ‖a‖ * ‖z‖ / orientedCross a b :=
        add_le_add hleft hright
      _ =
          ‖z‖ * (‖a‖ + ‖b‖) /
            orientedCross a b := by ring
  have hmul :
      ‖z‖ * (‖a‖ + ‖b‖) <
        orientedCross a b := by
    exact (lt_div_iff₀ hden).mp hz
  have hratio :
      ‖z‖ * (‖a‖ + ‖b‖) /
          orientedCross a b < 1 := by
    exact (div_lt_one hab).mpr hmul
  exact hbound.trans_lt hratio

theorem wedgeRadius_pos
    {a b : ℂ} (hab : 0 < orientedCross a b) :
    0 < orientedCross a b / (‖a‖ + ‖b‖) := by
  have ha : 0 < ‖a‖ := by
    by_contra h
    have ha0 : a = 0 := norm_eq_zero.mp (le_antisymm (le_of_not_gt h) (norm_nonneg a))
    subst a
    simp [orientedCross] at hab
  have hb : 0 < ‖b‖ := by
    by_contra h
    have hb0 : b = 0 := norm_eq_zero.mp (le_antisymm (le_of_not_gt h) (norm_nonneg b))
    subst b
    simp [orientedCross] at hab
  exact div_pos hab (add_pos ha hb)

end ComplexWedgeBarycentric
end SdpBounds
