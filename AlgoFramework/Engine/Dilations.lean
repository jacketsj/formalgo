import Engine.ScaledFamily
import Engine.Relative

/-! Change units of a finite family, including when coefficients live on
a discrete grid and the comparison is made over an ordered field. -/

namespace Engine.FinitePairing

variable {I J R : Type*} [Fintype J]

/-- Change the unit of measurement separately in each row. -/
def scaleRows [Mul R] (k : I → R) (a : I → J → R) (i : I) (j : J) := k i * a i j

theorem mulVec_scaleRows [Semiring R] (k : I → R) (a : I → J → R)
    (x : J → R) (i : I) :
    mulVec (scaleRows k a) x i = k i * mulVec a x i := by
  simp only [mulVec, scaleRows, Finset.mul_sum, mul_assoc]

section
variable [CommSemiring R]

theorem mulVec_scaleRows_cast (k : I → Nat) (a : I → J → Nat) (x : J → R) (i : I) :
    mulVec (liftMatrix R (scaleRows k a)) x i = (k i : R) * mulVec (liftMatrix R a) x i := by
  simp only [mulVec, liftMatrix, scaleRows, Nat.cast_mul, Finset.mul_sum, mul_assoc]

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- Positive row scales preserve and reflect every weak upper constraint. -/
theorem row_scale_iff (a : I → J → Nat) (x : J → R) {k : I → Nat} (i : I) (b : R)
    (hk : 0 < k i) :
    mulVec (liftMatrix R (scaleRows k a)) x i ≤ (k i : R) * b ↔
      mulVec (liftMatrix R a) x i ≤ b := by
  rw [mulVec_scaleRows_cast]
  exact mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hk)

/-- Common integral scaling keeps the right-hand side integral. -/
theorem scale_iff (a : I → J → Nat) (x : J → R) {k : Nat} (hk : 0 < k)
    (b : Nat) (i : I) :
    mulVec (liftMatrix R (fun i j => k * a i j)) x i ≤ ((k * b : Nat) : R) ↔
      mulVec (liftMatrix R a) x i ≤ (b : R) := by
  rw [Nat.cast_mul]
  exact row_scale_iff a x (k := fun _ => k) i b hk

end

end Engine.FinitePairing

namespace Engine.Relative

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {v t b d ε e y : R}

/-- Use a specified tolerance directly. The only condition on the
additive error is that it fits the allotted fraction of the scale. -/
theorem upper_of_error (hd : 0 < d) (ht : 0 ≤ t)
    (bound : d * v ≤ t * y) (localBound : y ≤ b + e) (error : e ≤ ε * b) :
    v ≤ (1 + ε) * (t * b / d) := by
  rw [← mul_div_assoc, le_div_iff₀ hd, mul_comm v d]
  calc
    _ ≤ t * (b + ε * b) :=
      bound.trans (mul_le_mul_of_nonneg_left
        (localBound.trans (add_le_add_right error b)) ht)
    _ = _ := by ring

theorem lower_of_error (hd : 0 < d) (ht : 0 ≤ t)
    (bound : t * y ≤ d * v) (localBound : b - e ≤ y) (error : e ≤ ε * b) :
    (1 - ε) * (t * b / d) ≤ v := by
  rw [← mul_div_assoc, div_le_iff₀ hd, mul_comm v d]
  calc
    _ = t * (b - ε * b) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      ((sub_le_sub_left error b).trans localBound) ht).trans bound

end Engine.Relative

namespace Engine.FinitePairing

variable {R J : Type*} [Fintype J] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {v ε e y : R} {k d t : Nat} {c : J → Nat}

/-- Compare a value with the rescaled total using data from before
the normalization. The total and denominator can be computed independently. -/
theorem upper_total (mass : total c = t) (positive : 0 < d)
    (bound : (d : R) * v ≤ (t : R) * y) (error : e ≤ ε * (k : R))
    (localBound : y ≤ (k : R) + e) :
    v ≤ (1 + ε) * total (scaled R c k d) := by
  rw [total_scaled, mass]
  exact Relative.upper_of_error (Nat.cast_pos.mpr positive) (Nat.cast_nonneg _)
    bound localBound error

theorem lower_total (mass : total c = t) (positive : 0 < d)
    (bound : (t : R) * y ≤ (d : R) * v) (error : e ≤ ε * (k : R))
    (localBound : (k : R) - e ≤ y) :
    (1 - ε) * total (scaled R c k d) ≤ v := by
  rw [total_scaled, mass]
  exact Relative.lower_of_error (Nat.cast_pos.mpr positive) (Nat.cast_nonneg _)
    bound localBound error

end Engine.FinitePairing
