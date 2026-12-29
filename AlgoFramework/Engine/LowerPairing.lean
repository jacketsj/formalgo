import Engine.ScaledFamily

/-! Lower row bounds and upper column bounds give the reverse comparison
of weighted totals. -/

namespace Engine.FinitePairing

open scoped BigOperators

variable {I J R : Type*} [Fintype I] [Fintype J]

section Ordered

variable [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Row lower bounds and transposed column upper bounds compare the
weighted totals after interchanging the two sums. -/
theorem interchange_ge (a : I → J → R) (x : J → R) (w : I → R) (b c : R)
    (hx : ∀ j, 0 ≤ x j) (hw : ∀ i, 0 ≤ w i)
    (lower : ∀ i, b ≤ mulVec a x i) (upper : ∀ j, mulVec (transpose a) w j ≤ c) :
    total w * b ≤ total x * c :=
  (le_pair w _ b hw lower).trans ((adjoint a x w).le.trans (pair_le x _ c hx upper))

/-- Compare row lower bounds of a lifted family with natural upper
bounds on its weighted columns. -/
theorem interchange_ge_cast (a : I → J → Nat) (x : J → R) (w : I → Nat)
    (b : R) (c : Nat) (hx : ∀ j, 0 ≤ x j)
    (lower : ∀ i, b ≤ mulVec (liftMatrix R a) x i)
    (upper : ∀ j, pair w (fun i => a i j) ≤ c) :
    ((total w : Nat) : R) * b ≤ total x * (c : R) := by
  have hhigh : ∀ j, mulVec (transpose (liftMatrix R a)) (fun i => (w i : R)) j ≤ (c : R) := by
    intro j
    have hcast : ((pair w (fun i => a i j) : Nat) : R) ≤ (c : R) := Nat.cast_le.mpr (upper j)
    simpa [cast_pair, mulVec, transpose, liftMatrix, pair, mul_comm] using hcast
  have h := interchange_ge (liftMatrix R a) x (fun i => (w i : R)) b (c : R)
    hx (fun _ => Nat.cast_nonneg _) lower hhigh
  rwa [cast_total]

/-- Unit row lower bounds and a uniform upper bound on weighted columns
bound the natural weight total by the mass allowance times the column bound. -/
theorem bound_total (a : I → J → Nat) (x : J → R) (w : I → Nat) (k c : Nat)
    (hx : ∀ j, 0 ≤ x j) (mass : total x ≤ (k : R))
    (lower : ∀ i, 1 ≤ mulVec (liftMatrix R a) x i)
    (upper : ∀ j, pair w (fun i => a i j) ≤ c) :
    total w ≤ k * c := by
  have h := interchange_ge_cast a x w (1 : R) c hx lower upper
  rw [mul_one] at h
  have hm := mul_le_mul_of_nonneg_right mass (Nat.cast_nonneg (α := R) c)
  exact_mod_cast h.trans hm

end Ordered

/-- A pointwise additive decomposition yields an additive decomposition
of the total. -/
theorem total_eq_add [AddCommMonoid R] (x y z : I → R)
    (h : ∀ i, x i = y i + z i) : total x = total y + total z := by
  simp only [total, h, Finset.sum_add_distrib]

/-- A natural total is zero exactly when every entry is zero. -/
theorem total_eq_zero_iff (x : I → Nat) : total x = 0 ↔ ∀ i, x i = 0 := by
  simp [total, Finset.sum_eq_zero_iff]

end Engine.FinitePairing

