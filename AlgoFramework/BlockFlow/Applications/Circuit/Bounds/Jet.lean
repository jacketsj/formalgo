import Mathlib

/-! # Paired derivative bounds

A scalar jet records its value and first two derivatives at one
point. The reciprocal second derivative bound is stored after
clearing the positive denominator. This polynomial inequality
also makes sense at a zero vertex, where the first and second
derivatives must vanish.
-/
namespace BlockFlow.Applications.Circuit.Bounds

structure Jet where
  value : ℝ
  first : ℝ
  second : ℝ

namespace Jet

noncomputable def add (u v : Jet) : Jet :=
  ⟨u.value+v.value,u.first+v.first,u.second+v.second⟩

noncomputable def mul (u v : Jet) : Jet :=
  ⟨u.value*v.value,u.first*v.value+u.value*v.first,
    u.second*v.value+2*u.first*v.first+u.value*v.second⟩

noncomputable def inv (u : Jet) : Jet :=
  ⟨u.value⁻¹,-u.first/u.value^2,(2*u.first^2-u.value*u.second)/u.value^3⟩

end Jet

/-- Relative derivative estimates of degree a, both for a
vertex value and its reciprocal when the value is positive. -/
structure Bound (a : ℝ) (u : Jet) : Prop where
  degree_nonneg : 0 ≤ a
  value_nonneg : 0 ≤ u.value
  first_le : |u.first| ≤ a*u.value
  second_le : |u.second| ≤ 2*a^2*u.value
  reflected_le : |2*u.first^2-u.value*u.second| ≤ 2*a^2*u.value^2

namespace Bound

-- Sketch: All coefficients are monotone in the nonnegative degree.
theorem mono {a b : ℝ} {u : Jet} (h : Bound a u) (hab : a ≤ b) : Bound b u := by
  have hsq : a^2 ≤ b^2 := pow_le_pow_left₀ h.degree_nonneg hab 2
  have hs := mul_le_mul_of_nonneg_left hsq (by norm_num : 0 ≤ (2 : ℝ))
  exact ⟨h.degree_nonneg.trans hab,h.value_nonneg,
    h.first_le.trans (mul_le_mul_of_nonneg_right hab h.value_nonneg),
    h.second_le.trans (mul_le_mul_of_nonneg_right hs h.value_nonneg),
    h.reflected_le.trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))⟩

-- Sketch: An affine source has zero second derivative. Its first
-- derivative bound immediately yields the reflected estimate.
theorem affine {u d : ℝ} (hu : 0 ≤ u) (hd : |d| ≤ u) :
    Bound 1 ⟨u,d,0⟩ := by
  have hsq : d^2 ≤ u^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg d) hd 2
  refine ⟨by norm_num,hu,?_,?_,?_⟩
  · simpa only [one_mul] using hd
  · change |(0 : ℝ)| ≤ 2*(1 : ℝ)^2*u
    simp [hu]
  · change |2*d^2-u*0| ≤ 2*(1 : ℝ)^2*u^2
    have h := mul_le_mul_of_nonneg_left hsq (by norm_num : 0 ≤ (2 : ℝ))
    simpa [abs_of_nonneg (by positivity : 0 ≤ 2*d^2)] using h

-- A zero value cannot carry a nonzero derivative under the
-- relative bounds.
theorem zero_fields {a : ℝ} {u : Jet} (h : Bound a u) (hz : u.value = 0) :
    u.first = 0 ∧ u.second = 0 := by
  have h₁ := h.first_le
  have h₂ := h.second_le
  rw [hz,mul_zero] at h₁ h₂
  exact ⟨abs_eq_zero.mp (le_antisymm h₁ (abs_nonneg _)),
    abs_eq_zero.mp (le_antisymm h₂ (abs_nonneg _))⟩

-- Sketch: The reflected lower bound already follows from the
-- ordinary second-derivative upper bound.
theorem reflected_lower {a : ℝ} {u : Jet} (hu : 0 ≤ u.value)
    (hsecond : |u.second| ≤ 2 * a ^ 2 * u.value) :
    -(2*a^2*u.value^2) ≤ 2*u.first^2-u.value*u.second := by
  have hm := mul_le_mul_of_nonneg_left (abs_le.mp hsecond).2 hu
  nlinarith only [hm,sq_nonneg u.first]

end Bound
end BlockFlow.Applications.Circuit.Bounds
