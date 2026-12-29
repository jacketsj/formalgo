import BlockFlow.Gen.RationalWidth

/-!
# Sparse sums of different rational denominators

When a vertex belongs to several fixed MWU rows, its potential sums
coefficients with possibly different denominators. Their product
bounds the combined denominator and thus bit width in terms of the
actual membership count. This is the only sum of unrelated row
normalizations in the residual primitive.
-/

namespace BlockFlow.Gen

-- Sketch: The common denominator divides each successive product.
-- Add a term on its own grid after enlarging both grid witnesses;
-- the final product counts exactly the visited denominators.
theorem denom_list_product {A : Type*} (xs : List A) (f : A → ℚ) (D : A → ℕ)
    (h : ∀ a ∈ xs, Denom (D a) (f a)) : Denom ((xs.map D).prod) ((xs.map f).sum) := by
  induction xs with
  | nil => exact Denom.zero _
  | cons a xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (Denom.mono (h a (by simp)) (dvd_mul_right _ _)).add
      (Denom.mono (ih fun b hb => h b (List.mem_cons_of_mem a hb)) (dvd_mul_left _ _))

-- Sketch: Bound each factor by a common power of two, and sum
-- the bit counts over the actual list length.
theorem denom_product_bound {A : Type*} (xs : List A) (D : A → ℕ) (k : ℕ)
    (h : ∀ a ∈ xs, D a ≤ 2 ^ k) : (xs.map D).prod ≤ 2 ^ (k * xs.length) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.mul_succ, pow_add]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun b hb => h b (List.mem_cons_of_mem a hb)) |>.trans_eq (Nat.mul_comm _ _)

-- Sketch: A nonzero rational's reciprocal denominator is its
-- canonical numerator magnitude. Lean's total reciprocal of zero
-- is zero and has denominator one.
theorem reciprocal_den_bound (q : ℚ) (D M : ℕ) (hD : 0 < D)
    (hd : Denom D q) (hm : |q| ≤ M) : (q⁻¹).den ≤ max 1 (M * D) := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [Rat.den_inv_of_ne_zero hq]
    exact (hd.num_le hD hm).trans (le_max_right _ _)

end BlockFlow.Gen
