import Engine.ScaledFamily

/-! Uniform column lower bounds and row upper bounds control the total
of a nonnegative finite vector. -/

namespace Engine.FinitePairing

open scoped BigOperators

variable {I J R : Type*} [Fintype I] [Fintype J]

section Ordered

variable [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A common lower bound on the column totals bounds the scaled vector
total by the sum of uniform row upper bounds. -/
theorem column_totals (a : I → J → Nat) (x : J → R) (b : R) (c : Nat)
    (hx : ∀ j, 0 ≤ x j)
    (upper : ∀ i, mulVec (liftMatrix R a) x i ≤ b)
    (lower : ∀ j, c ≤ ∑ i, a i j) :
    (c : R) * total x ≤ (Fintype.card I : R) * b := by
  have h := interchange_cast a x (fun _ : I => (1 : Nat)) b c hx upper
    (fun j => by simpa [pair] using lower j)
  simpa [total] using h

/-- Equal positive row and column bounds imply that the vector total
is at most the number of rows. -/
theorem total_le_card (a : I → J → Nat) (x : J → R) {c : Nat} (hc : 0 < c)
    (hx : ∀ j, 0 ≤ x j)
    (upper : ∀ i, mulVec (liftMatrix R a) x i ≤ (c : R))
    (lower : ∀ j, c ≤ ∑ i, a i j) : total x ≤ (Fintype.card I : R) := by
  have h := column_totals a x (c : R) c hx upper lower
  rw [mul_comm (Fintype.card I : R)] at h
  exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr hc : 0 < (c : R))

end Ordered

/-- Positive column totals and positive vector total force a positive
uniform upper bound on the natural row products. -/
theorem positive_upper (a : I → J → Nat) (v : J → Nat) {b c : Nat}
    (hc : 0 < c) (hv : 0 < total v)
    (upper : ∀ i, mulVec a v i ≤ b) (lower : ∀ j, c ≤ ∑ i, a i j) : 0 < b := by
  have h := column_totals a v b c (fun _ => Nat.zero_le _) upper lower
  exact Nat.pos_of_mul_pos_left ((Nat.mul_pos hc hv).trans_le h)

end Engine.FinitePairing

