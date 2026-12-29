import Engine.Rescale
import Engine.WeightedAverage

/-! Natural finite families can be lifted to a scalar field and rescaled
without changing the algebraic meaning of their sums and products. -/

namespace Engine.FinitePairing

open scoped BigOperators

variable {ι κ : Type*}

/-- Scale each natural coordinate by a common quotient. -/
def scaled (R : Type*) [Field R] (v : ι → Nat) (k d : Nat) (i : ι) : R :=
  (v i : R) * k / d

/-- Lift a rectangular natural family through the natural cast. -/
def liftMatrix (R : Type*) [Semiring R] (a : ι → κ → Nat) (i : ι) (j : κ) : R := a i j

section Field

variable {R : Type*} [Field R]

theorem scaled_nonneg [LinearOrder R] [IsStrictOrderedRing R] (v : ι → Nat) (k d : Nat) :
    ∀ i, 0 ≤ scaled R v k d i :=
  fun _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- The common scale factors out of the total. -/
theorem total_scaled [Fintype ι] (v : ι → Nat) (k d : Nat) :
    total (scaled R v k d) = ((total v : Nat) : R) * k / d := by
  unfold scaled
  rw [total_div, cast_total]
  simp only [total, Finset.sum_mul]

/-- Each row product factors out the same common scale. -/
theorem mulVec_scaled [Fintype κ] (a : ι → κ → Nat) (v : κ → Nat) (k d : Nat) (i : ι) :
    mulVec (liftMatrix R a) (scaled R v k d) i = ((mulVec a v i : Nat) : R) * k / d := by
  unfold scaled
  rw [mulVec_div, cast_mulVec]
  simp only [mulVec, liftMatrix, Finset.sum_mul, mul_assoc]

/-- If every natural row product is at most a positive denominator,
scaling by a common quotient bounds the lifted row products by its numerator. -/
theorem mulVec_scaled_le [Fintype κ] [LinearOrder R] [IsStrictOrderedRing R]
    (a : ι → κ → Nat) (v : κ → Nat) (k : Nat) {d : Nat} (hd : 0 < d)
    (upper : ∀ i, mulVec a v i ≤ d) :
    ∀ i, mulVec (liftMatrix R a) (scaled R v k d) i ≤ (k : R) := by
  intro i
  rw [mulVec_scaled, div_le_iff₀ (Nat.cast_pos.mpr hd : 0 < (d : R)), mul_comm (k : R)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (upper i)) (Nat.cast_nonneg _)

end Field

/-- Compare row upper bounds for a lifted family with natural lower
bounds for its weighted columns. -/
theorem interchange_cast {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [Fintype ι] [Fintype κ] (a : ι → κ → Nat) (x : κ → R) (w : ι → Nat)
    (b : R) (c : Nat) (hx : ∀ j, 0 ≤ x j)
    (upper : ∀ i, mulVec (liftMatrix R a) x i ≤ b)
    (lower : ∀ j, c ≤ pair w (fun i => a i j)) :
    (c : R) * total x ≤ ((total w : Nat) : R) * b := by
  have hlow : ∀ j, (c : R) ≤ mulVec (transpose (liftMatrix R a)) (fun i => (w i : R)) j := by
    intro j
    have hcast : (c : R) ≤ ((pair w (fun i => a i j) : Nat) : R) := Nat.cast_le.mpr (lower j)
    simpa [cast_pair, mulVec, transpose, liftMatrix, pair, mul_comm] using hcast
  have h := interchange_le (liftMatrix R a) x (fun i => (w i : R)) b (c : R)
    hx (fun _ => Nat.cast_nonneg _) upper hlow
  rwa [cast_total, mul_comm (c : R)]

end Engine.FinitePairing
