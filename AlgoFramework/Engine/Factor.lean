import Mathlib.Algebra.Order.Field.Rat
import Engine.Library.FactorBounds

/-! Multiplicative estimates for nonnegative rational quantities, including zero. -/

namespace Engine

open scoped BigOperators

/-- Two nonnegative quantities agree within a factor `k ≥ 1` in both directions. -/
structure Factor (k x y : ℚ) : Prop where
  one_le : 1 ≤ k
  nonneg : 0 ≤ x
  left : x ≤ k * y
  right : y ≤ k * x

namespace Factor

variable {k l x y z u v : ℚ}

/-- Pass the rational interface to an ordered-field argument. -/
theorem bounds (h : Factor k x y) : FactorBounds k x y :=
  ⟨h.one_le, h.nonneg, h.left, h.right⟩

/-- Reuse an ordered-field estimate in a rational probability proof. -/
theorem ofBounds (h : FactorBounds k x y) : Factor k x y :=
  ⟨h.one_le, h.nonneg, h.left, h.right⟩

theorem factor_pos (h : Factor k x y) : 0 < k :=
  h.bounds.factor_pos

theorem factor_nonneg (h : Factor k x y) : 0 ≤ k :=
  h.bounds.factor_nonneg

theorem nonneg_right (h : Factor k x y) : 0 ≤ y :=
  h.bounds.nonneg_right

theorem symm (h : Factor k x y) : Factor k y x :=
  ofBounds h.bounds.symm

theorem refl (hk : 1 ≤ k) (hx : 0 ≤ x) : Factor k x x :=
  ofBounds (FactorBounds.refl hk hx)

/-- Increasing the allowed factor preserves an estimate. -/
theorem weaken (h : Factor k x y) (hkl : k ≤ l) : Factor l x y :=
  ofBounds (h.bounds.weaken hkl)

/-- Successive approximations multiply their factors. -/
theorem trans (h : Factor k x y) (h' : Factor l y z) : Factor (k * l) x z :=
  ofBounds (h.bounds.trans h'.bounds)

theorem eq_zero_iff (h : Factor k x y) : x = 0 ↔ y = 0 :=
  h.bounds.eq_zero_iff

/-- Adding two quantities with a common approximation factor preserves that factor. -/
theorem add (h : Factor k x y) (h' : Factor k u v) :
    Factor k (x + u) (y + v) :=
  ofBounds (h.bounds.add h'.bounds)

/-- A common factor for every summand also bounds the sums. -/
theorem sum {ι : Type*} (s : Finset ι) {f g : ι → ℚ} (hk : 1 ≤ k)
    (h : ∀ i ∈ s, Factor k (f i) (g i)) :
    Factor k (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  ofBounds (FactorBounds.sum s hk (fun i hi => (h i hi).bounds))

/-- The approximation factors for a product multiply. -/
theorem mul (h : Factor k x y) (h' : Factor l u v) :
    Factor (k * l) (x * u) (y * v) :=
  ofBounds (h.bounds.mul h'.bounds)

/-- Reciprocation preserves the factor, with the field convention `0⁻¹ = 0`. -/
theorem inv (h : Factor k x y) : Factor k x⁻¹ y⁻¹ :=
  ofBounds h.bounds.inv

/-- Quotients multiply their approximation factors, including zero denominators. -/
theorem div (h : Factor k x y) (h' : Factor l u v) :
    Factor (k * l) (x / u) (y / v) :=
  ofBounds (h.bounds.div h'.bounds)

theorem pow (h : Factor k x y) (n : Nat) : Factor (k ^ n) (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using (Factor.refl (le_refl (1 : ℚ)) (zero_le_one : (0 : ℚ) ≤ 1))
  | succ n ih => simpa only [pow_succ] using ih.mul h

/-- A factor estimate gives an additive error bounded by `k - 1` if one
of the compared quantities is at most one. -/
theorem abs_sub_le (h : Factor k x y) (hx : x ≤ 1) :
    |x - y| ≤ k - 1 := by
  have hk : 0 ≤ k - 1 := sub_nonneg.mpr h.one_le
  rw [abs_le]
  constructor
  · have hprod := mul_le_mul_of_nonneg_left hx hk
    linarith [h.right]
  · by_cases hy : y ≤ 1
    · have hprod := mul_le_mul_of_nonneg_left hy hk
      linarith [h.left]
    · linarith

end Factor
end Engine
