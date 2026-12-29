import BlockFlow.Applications.Circuit.Bounds.Jet

/-! # Multiplication of paired derivative bounds

The derivative of a product contains one cross term. The reflected
second expression has the same cross term after multiplying it by
the two values, while the two other terms are the individual
reflected expressions. The sum of the formal degrees pays all
three terms.
-/
namespace BlockFlow.Applications.Circuit.Bounds

private theorem abs_three (x y z : ℝ) : |x+y+z| ≤ |x| + |y| + |z| :=
  (abs_add_le _ _).trans (add_le_add_left (abs_add_le x y) _)

private theorem degree_sum_bound {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) :
    2*a^2*z+2*a*b*z+2*b^2*z ≤ 2*(a+b)^2*z := by
  nlinarith only [mul_nonneg (mul_nonneg ha hb) hz]

namespace Bound

-- Sketch: The product rule and the first-derivative bounds pay
-- the ordinary and reflected second-derivative cross terms.
theorem mul {a b : ℝ} {u v : Jet} (hu : Bound a u) (hv : Bound b v) :
    Bound (a+b) (u.mul v) := by
  have hval : 0 ≤ u.value*v.value := mul_nonneg hu.value_nonneg hv.value_nonneg
  have hcross₀ : |u.first| * |v.first| ≤ (a*u.value)*(b*v.value) :=
    mul_le_mul hu.first_le hv.first_le (abs_nonneg _)
      (mul_nonneg hu.degree_nonneg hu.value_nonneg)
  have hcross : |2*u.first*v.first| ≤ 2*a*b*u.value*v.value := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    calc
      _ = 2*(|u.first| * |v.first|) := by ring
      _ ≤ 2*((a*u.value)*(b*v.value)) := mul_le_mul_of_nonneg_left hcross₀ (by norm_num)
      _ = _ := by ring
  refine ⟨add_nonneg hu.degree_nonneg hv.degree_nonneg,hval,?_,?_,?_⟩
  · change |u.first*v.value+u.value*v.first| ≤ (a+b)*(u.value*v.value)
    calc
      _ ≤ |u.first*v.value| + |u.value*v.first| := abs_add_le _ _
      _ = |u.first| * v.value+u.value * |v.first| := by
        rw [abs_mul,abs_mul,abs_of_nonneg hu.value_nonneg,abs_of_nonneg hv.value_nonneg]
      _ ≤ (a*u.value)*v.value+u.value*(b*v.value) :=
        add_le_add (mul_le_mul_of_nonneg_right hu.first_le hv.value_nonneg)
          (mul_le_mul_of_nonneg_left hv.first_le hu.value_nonneg)
      _ = _ := by ring
  · change |u.second*v.value+2*u.first*v.first+u.value*v.second| ≤
      2*(a+b)^2*(u.value*v.value)
    calc
      _ ≤ |u.second*v.value| + |2*u.first*v.first| + |u.value*v.second| :=
        abs_three _ _ _
      _ = |u.second| * v.value+ |2*u.first*v.first| + u.value * |v.second| := by
        simp only [abs_mul,abs_of_nonneg hv.value_nonneg,abs_of_nonneg hu.value_nonneg]
      _ ≤ (2*a^2*u.value)*v.value+2*a*b*u.value*v.value+u.value*(2*b^2*v.value) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hu.second_le hv.value_nonneg) hcross)
          (mul_le_mul_of_nonneg_left hv.second_le hu.value_nonneg)
      _ = 2*a^2*(u.value*v.value)+2*a*b*(u.value*v.value)+2*b^2*(u.value*v.value) := by ring
      _ ≤ _ := degree_sum_bound hu.degree_nonneg hv.degree_nonneg hval
  · change |2*(u.first*v.value+u.value*v.first)^2-u.value*v.value*
      (u.second*v.value+2*u.first*v.first+u.value*v.second)| ≤
        2*(a+b)^2*(u.value*v.value)^2
    have he : 2*(u.first*v.value+u.value*v.first)^2-u.value*v.value*
        (u.second*v.value+2*u.first*v.first+u.value*v.second) =
        v.value^2*(2*u.first^2-u.value*u.second)+
        (u.value*v.value)*(2*u.first*v.first)+
        u.value^2*(2*v.first^2-v.value*v.second) := by ring
    rw [he]
    calc
      _ ≤ |v.value^2*(2*u.first^2-u.value*u.second)| +
        |(u.value*v.value)*(2*u.first*v.first)| +
        |u.value^2*(2*v.first^2-v.value*v.second)| := abs_three _ _ _
      _ = v.value^2 * |2*u.first^2-u.value*u.second| +
        (u.value*v.value) * |2*u.first*v.first| +
        u.value^2 * |2*v.first^2-v.value*v.second| := by
          simp only [abs_mul,abs_of_nonneg (sq_nonneg v.value),abs_of_nonneg (sq_nonneg u.value),
            abs_of_nonneg hu.value_nonneg,abs_of_nonneg hv.value_nonneg]
      _ ≤ v.value^2*(2*a^2*u.value^2)+(u.value*v.value)*(2*a*b*u.value*v.value)+
        u.value^2*(2*b^2*v.value^2) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hu.reflected_le (sq_nonneg _))
            (mul_le_mul_of_nonneg_left hcross hval))
            (mul_le_mul_of_nonneg_left hv.reflected_le (sq_nonneg _))
      _ = 2*a^2*(u.value*v.value)^2+2*a*b*(u.value*v.value)^2+
        2*b^2*(u.value*v.value)^2 := by ring
      _ ≤ _ := degree_sum_bound hu.degree_nonneg hv.degree_nonneg (sq_nonneg _)

end Bound
end BlockFlow.Applications.Circuit.Bounds
