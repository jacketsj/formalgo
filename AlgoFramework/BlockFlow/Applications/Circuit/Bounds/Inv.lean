import BlockFlow.Applications.Circuit.Bounds.Jet

/-! # Reciprocals of paired derivative bounds

The reflected second derivative expression is the numerator of the
second derivative of a reciprocal. The reflected expression for the
reciprocal is the original second derivative divided by the cube of
the original value, so the two bounds exchange roles.
-/
namespace BlockFlow.Applications.Circuit.Bounds

namespace Bound

-- Sketch: Clear positive powers of the value. Each second-derivative
-- inequality for the inverse is exactly one of the two original bounds.
theorem inv {a : ℝ} {u : Jet} (hu : Bound a u) (hp : 0 < u.value) :
    Bound a u.inv := by
  refine ⟨hu.degree_nonneg,inv_nonneg.mpr hp.le,?_,?_,?_⟩
  · change |(-u.first)/u.value^2| ≤ a*u.value⁻¹
    rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg u.value)]
    calc
      _ ≤ (a*u.value)/u.value^2 := div_le_div_of_nonneg_right hu.first_le (sq_nonneg _)
      _ = _ := by field_simp [hp.ne']
  · change |(2*u.first^2-u.value*u.second)/u.value^3| ≤ 2*a^2*u.value⁻¹
    rw [abs_div,abs_of_nonneg (pow_nonneg hp.le _)]
    calc
      _ ≤ (2*a^2*u.value^2)/u.value^3 :=
        div_le_div_of_nonneg_right hu.reflected_le (pow_nonneg hp.le _)
      _ = _ := by field_simp [hp.ne']
  · change |2*((-u.first)/u.value^2)^2-
      u.value⁻¹*((2*u.first^2-u.value*u.second)/u.value^3)| ≤ 2*a^2*(u.value⁻¹)^2
    have he : 2*((-u.first)/u.value^2)^2-
        u.value⁻¹*((2*u.first^2-u.value*u.second)/u.value^3) =
          u.second/u.value^3 := by field_simp [hp.ne']; ring
    rw [he,abs_div,abs_of_nonneg (pow_nonneg hp.le _)]
    calc
      _ ≤ (2*a^2*u.value)/u.value^3 :=
        div_le_div_of_nonneg_right hu.second_le (pow_nonneg hp.le _)
      _ = _ := by field_simp [hp.ne']

end Bound
end BlockFlow.Applications.Circuit.Bounds
