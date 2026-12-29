import BlockFlow.Applications.Circuit.Bounds.Jet

/-! # Addition of paired derivative bounds

The reciprocal upper bound for a sum follows by the scalar
weighted Cauchy inequality. Clearing denominators reduces that
inequality to the square of the difference of two cross-products.
The zero summands are handled by their zero derivative fields.
-/
namespace BlockFlow.Applications.Circuit.Bounds

-- Sketch: Multiply by the positive product u*v. The difference
-- between the weighted individual estimates and the desired
-- summed expression is twice (v*d-u*e)^2.
private theorem reflected_add_upper {a u v d e dd ee : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h₁ : 2 * d ^ 2 - u * dd ≤ 2 * a ^ 2 * u ^ 2)
    (h₂ : 2 * e ^ 2 - v * ee ≤ 2 * a ^ 2 * v ^ 2) :
    2*(d+e)^2-(u+v)*(dd+ee) ≤ 2*a^2*(u+v)^2 := by
  have hs := add_le_add (mul_le_mul_of_nonneg_left h₁ hv.le)
    (mul_le_mul_of_nonneg_left h₂ hu.le)
  refine le_of_mul_le_mul_left ?_ (mul_pos hu hv)
  calc
    _ ≤ (u+v)*(v*(2*d^2-u*dd)+u*(2*e^2-v*ee)) := by
      nlinarith only [sq_nonneg (v*d-u*e)]
    _ ≤ (u+v)*(v*(2*a^2*u^2)+u*(2*a^2*v^2)) :=
      mul_le_mul_of_nonneg_left hs (add_nonneg hu.le hv.le)
    _ = _ := by ring

namespace Bound

-- Sketch: The ordinary estimates are additive at a common degree.
-- The reflected estimate uses the paired bounds of both summands.
theorem add_same {a : ℝ} {u v : Jet} (hu : Bound a u) (hv : Bound a v) :
    Bound a (u.add v) := by
  by_cases hz : u.value = 0
  · obtain ⟨hd,he⟩ := hu.zero_fields hz
    have eq : u.add v = v := by
      cases u
      cases v
      simp_all [Jet.add]
    rw [eq]
    exact hv
  by_cases hz' : v.value = 0
  · obtain ⟨hd,he⟩ := hv.zero_fields hz'
    have eq : u.add v = u := by
      cases u
      cases v
      simp_all [Jet.add]
    rw [eq]
    exact hu
  have hval : 0 ≤ (u.add v).value := add_nonneg hu.value_nonneg hv.value_nonneg
  have hfirst : |(u.add v).first| ≤ a*(u.add v).value := by
    change |u.first+v.first| ≤ a*(u.value+v.value)
    calc
      _ ≤ |u.first|+|v.first| := abs_add_le _ _
      _ ≤ a*u.value+a*v.value := add_le_add hu.first_le hv.first_le
      _ = _ := by ring
  have hsecond : |(u.add v).second| ≤ 2*a^2*(u.add v).value := by
    change |u.second+v.second| ≤ 2*a^2*(u.value+v.value)
    calc
      _ ≤ |u.second|+|v.second| := abs_add_le _ _
      _ ≤ 2*a^2*u.value+2*a^2*v.value := add_le_add hu.second_le hv.second_le
      _ = _ := by ring
  refine ⟨hu.degree_nonneg,hval,hfirst,hsecond,abs_le.mpr ⟨reflected_lower hval hsecond,?_⟩⟩
  exact reflected_add_upper (lt_of_le_of_ne hu.value_nonneg (Ne.symm hz))
    (lt_of_le_of_ne hv.value_nonneg (Ne.symm hz'))
    (abs_le.mp hu.reflected_le).2 (abs_le.mp hv.reflected_le).2

-- Addition takes the maximum of the two formal degrees.
theorem add {a b : ℝ} {u v : Jet} (hu : Bound a u) (hv : Bound b v) :
    Bound (max a b) (u.add v) :=
  add_same (hu.mono (le_max_left _ _)) (hv.mono (le_max_right _ _))

end Bound
end BlockFlow.Applications.Circuit.Bounds
