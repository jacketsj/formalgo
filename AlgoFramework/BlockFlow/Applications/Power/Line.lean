import BlockFlow.Applications.Power.Basic
import BlockFlow.Gen.Curvature

/-! # Relative second derivative bound for power costs

Along a line the weighted load is affine. A coordinatewise relative
direction bound implies the analogous scalar bound on the weighted
direction. The iterated derivative of a natural power then gives a
uniform curvature estimate, including vanishing weighted loads.
-/
namespace BlockFlow.Applications.Power

open scoped BigOperators
open BlockFlow.Gen.Curvature

variable {J : ℕ}

-- Sketch: The triangle inequality and nonnegative weights preserve
-- the relative coordinatewise direction bound.
theorem weighted_direction (w x h : Fin J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hh : ∀ j, |h j| ≤ x j) :
    |∑ j, w j * h j| ≤ ∑ j, w j * x j := by
  calc
    _ ≤ ∑ j, |w j * h j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, w j * |h j| := by
      exact Finset.sum_congr rfl (fun j _ => by rw [abs_mul,abs_of_nonneg (hw j)])
    _ ≤ _ := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hh j) (hw j))

-- Sketch: Weighted load along a line is the affine scalar argument
-- of the power function.
theorem line_eq (w : Fin J → ℝ) (p : ℕ) (x h : Fin J → ℝ) :
    (fun t : ℝ => cost w p (x+t • h)) =
      fun t : ℝ => ((∑ j, w j*x j)+t*(∑ j, w j*h j))^p := by
  funext t
  have he := weighted_combo w x h 1 t
  simp only [one_smul,one_mul] at he
  rw [cost,he]

-- Sketch: Apply the existing second derivative rule for affine
-- composition and the natural-power iterated derivative formula.
theorem affine_second (p : ℕ) (a b : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => (a+t*b)^p) 0 =
      b^2*(p.descFactorial 2 : ℝ)*a^(p-2) := by
  have he : (fun t : ℝ => (a+t*b)^p) = fun t : ℝ => (a+b*t)^p := by
    funext t
    rw [mul_comm t b]
  rw [he,iteratedDeriv_two_comp_affine (fun x : ℝ => x^p) a b,iteratedDeriv_pow]
  ring

-- Sketch: The squared direction is dominated by the squared load.
-- The descending factorial is at most the square of the exponent.
-- For exponents zero and one the second derivative vanishes.
theorem affine_bound (p : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : |b| ≤ a) :
    iteratedDeriv 2 (fun t : ℝ => (a+t*b)^p) 0 ≤ (p : ℝ)^2*a^p := by
  rw [affine_second]
  by_cases hp : 2 ≤ p
  · have hb2 : b^2 ≤ a^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) hb 2
    have hd : (p.descFactorial 2 : ℝ) ≤ (p : ℝ)^2 := by
      exact_mod_cast Nat.descFactorial_le_pow p 2
    have hdn : 0 ≤ (p.descFactorial 2 : ℝ) := by positivity
    have hap : 0 ≤ a^(p-2) := pow_nonneg ha _
    calc
      _ ≤ a^2*(p.descFactorial 2 : ℝ)*a^(p-2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb2 hdn) hap
      _ ≤ a^2*(p : ℝ)^2*a^(p-2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (sq_nonneg a)) hap
      _ = (p : ℝ)^2*(a^2*a^(p-2)) := by ring
      _ = _ := by rw [←pow_add, show 2+(p-2)=p by omega]
  · have hd : p.descFactorial 2=0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hd,Nat.cast_zero,mul_zero,zero_mul]
    exact mul_nonneg (sq_nonneg _) (pow_nonneg ha _)

-- Sketch: Both scalar hypotheses of affine_bound follow from the
-- original coordinatewise relative direction bound.
theorem line_bound (w : Fin J → ℝ) (p : ℕ) (hw : ∀ j, 0 ≤ w j)
    (x h : Fin J → ℝ) (hx : ∀ j, 0 ≤ x j) (hh : ∀ j, |h j| ≤ x j) :
    iteratedDeriv 2 (fun t : ℝ => cost w p (x+t • h)) 0 ≤
      (p : ℝ)^2*cost w p x := by
  rw [line_eq]
  exact affine_bound p (weighted_nonneg w x hw hx) (weighted_direction w x h hw hh)

end BlockFlow.Applications.Power
