import Engine.UniformInterval

/-! Convert the favorable cardinality of a uniform interval event into
an expected count over any fixed number of opportunities. -/

namespace Engine.Independent.Law

open scoped BigOperators

variable {n D : Nat} [NeZero n] [NeZero D]

/-- Multiplying the interval probability by the number of possible first
draws removes that factor from the denominator. -/
theorem uniform_interval_rate (f : Fin n → Nat) (h : ∀ x, f x ≤ D) :
    (n : ℚ) * ((uniform (Fin n)).product (uniform (Fin D))).event
      (fun z => z.2.val < f z.1) = (∑ i, (f i : ℚ)) / D := by
  rw [uniform_product_interval f h, div_eq_mul_inv, div_eq_mul_inv]
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp [mul_assoc, mul_comm, hn]

/-- An upper bound on the sum of interval lengths bounds the expected
count in any fixed number of blocks of `n` opportunities. -/
theorem uniform_interval_rate_le (f : Fin n → Nat) (h : ∀ x, f x ≤ D)
    {k : Nat} (bound : (∑ i, f i) ≤ k * D) (l : Nat) :
    ((n * l : Nat) : ℚ) * ((uniform (Fin n)).product (uniform (Fin D))).event
      (fun z => z.2.val < f z.1) ≤ ((k * l : Nat) : ℚ) := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have hrate := uniform_interval_rate f h
  rw [Nat.cast_mul, Nat.cast_mul, mul_right_comm, hrate]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast bound

/-- A lower bound transfers to arbitrary blocks in the same way. -/
theorem le_uniform_interval_rate_mul (f : Fin n → Nat) (h : ∀ x, f x ≤ D)
    {k : Nat} (bound : k * D ≤ ∑ i, f i) (l : Nat) :
    ((k * l : Nat) : ℚ) ≤ ((n * l : Nat) : ℚ) *
      ((uniform (Fin n)).product (uniform (Fin D))).event (fun z => z.2.val < f z.1) := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have hrate := uniform_interval_rate f h
  rw [Nat.cast_mul, Nat.cast_mul, mul_right_comm (n : ℚ), hrate]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast bound

/-- If the combined interval lengths cover at least one full interval,
`n` opportunities have expected count at least one. -/
theorem le_uniform_interval_rate (f : Fin n → Nat) (h : ∀ x, f x ≤ D)
    (bound : D ≤ ∑ i, f i) :
    1 ≤ (n : ℚ) * ((uniform (Fin n)).product (uniform (Fin D))).event
      (fun z => z.2.val < f z.1) := by
  simpa using le_uniform_interval_rate_mul f h (k := 1) (by simpa using bound) 1

end Engine.Independent.Law
