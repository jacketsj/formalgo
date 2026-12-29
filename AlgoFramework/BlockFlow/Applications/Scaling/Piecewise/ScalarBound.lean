import BlockFlow.Applications.Scaling.Piecewise.Calculus
import BlockFlow.Gen.Curvature.General

/-! # Curvature of the linear extension on an upper branch

The original power's second derivative has a nonnegative
squared-velocity contribution. Dropping it bounds the acceleration
of the linear continuation, whose value dominates the inner
argument above one.
-/
namespace BlockFlow.Applications.Scaling.Piecewise

open Gen.Curvature

theorem upper_value_ge {p : ℕ} (hp : 1 ≤ p) {u : ℝ} (hu : 1 ≤ u) :
    u ≤ 1+(p : ℝ)*(u-1) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hu)]

theorem power_acceleration {p : ℕ} (hp : 1 ≤ p) {u d e M : ℝ} (hu : 0 < u)
    (hpow : (p : ℝ)*u^(p-1)*e + SmoothClip.coef p*u^(p-2)*d^2 ≤ M*u^p) :
    (p : ℝ)*e ≤ M*u := by
  have hlow := (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (SmoothClip.coef_nonneg p) (pow_nonneg hu.le _)) (sq_nonneg d))).trans
    hpow
  have he : u^p = u^(p-1)*u := by rw [← pow_succ,Nat.sub_add_cancel hp]
  rw [he] at hlow
  apply le_of_mul_le_mul_left _ (pow_pos hu (p-1))
  calc
    _ = (p : ℝ)*u^(p-1)*e := by ring
    _ ≤ M*(u^(p-1)*u) := hlow
    _ = _ := by ring

theorem power_second (u : ℝ → ℝ) (t : ℝ) (hu : ContDiffAt ℝ 2 u t) (p : ℕ) :
    iteratedDeriv 2 (fun s => u s ^ p) t =
      (p : ℝ)*(u t)^(p-1)*iteratedDeriv 2 u t +
        SmoothClip.coef p*(u t)^(p-2)*(deriv u t)^2 := by
  have hf : ContDiffAt ℝ 2 (fun q : ℝ => q^p) (u t) := by fun_prop
  simpa only [Function.comp_def,iteratedDeriv_pow,deriv_pow_field,Nat.cast_descFactorial_two,
    ← SmoothClip.coef_eq,add_comm] using iteratedDeriv_comp_two hf hu

theorem upper_second (u : ℝ → ℝ) (t : ℝ) (p : ℕ) :
    iteratedDeriv 2 (fun s => 1+(p : ℝ)*(u s-1)) t =
      (p : ℝ)*iteratedDeriv 2 u t := by
  have he : (fun s => 1+(p : ℝ)*(u s-1)) =
      (fun s => (1-(p : ℝ))+(p : ℝ)*u s) := by funext s; ring
  rw [he,iteratedDeriv_const_add (by decide),iteratedDeriv_const_mul_field]

end BlockFlow.Applications.Scaling.Piecewise
