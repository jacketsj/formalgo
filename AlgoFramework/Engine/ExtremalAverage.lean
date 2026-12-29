import Engine.ScaledFamily
import Engine.FiniteExtrema

/-! Weighted averages lie between the extremal evaluations. Use the same
function when choosing a coordinate and when proving the comparison. -/
namespace Engine.FinitePairing

variable {I R : Type*} [Fintype I] {n : Nat} [CommSemiring R] [LinearOrder R]
  [IsStrictOrderedRing R]

/-- A column score under integral prices. -/
def score (a : I → Fin n → Nat) (w : I → Nat) (j : Fin n) : Nat :=
  pair w (fun i => a i j)

/-- Bound the score of a minimum column by a uniform upper bound on
the row averages. No normalization or nonzero total is required. -/
theorem min_le_average (a : I → Fin n → Nat) (w : I → Nat) (hn : 0 < n)
    (x : Fin n → R) (b : R) (hx : ∀ j, 0 ≤ x j)
    (upper : ∀ i, mulVec (liftMatrix R a) x i ≤ b) :
    (score a w (IndexFold.argmin hn (score a w)) : R) * total x ≤ (total w : R) * b :=
  interchange_cast a x w b _ hx upper (IndexFold.argmin_le hn (score a w))

/-- The maximum column has at least the weighted mean score. -/
theorem average_le_max (a : I → Fin n → Nat) (w : I → Nat) (hn : 0 < n)
    (x : Fin n → R) (b : R) (hx : ∀ j, 0 ≤ x j)
    (lower : ∀ i, b ≤ mulVec (liftMatrix R a) x i) :
    (total w : R) * b ≤ (score a w (IndexFold.argmax hn (score a w)) : R) * total x := by
  let p : I → R := fun i => w i
  let v := score a w
  have h := le_pair p _ b (fun _ => Nat.cast_nonneg _) lower
  rw [adjoint] at h
  have step (j : Fin n) :
      mulVec (transpose (liftMatrix R a)) p j ≤ (v (IndexFold.argmax hn v) : R) := by
    have s := Nat.cast_le (α := R) |>.mpr (IndexFold.le_argmax hn v j)
    simpa only [v, score, Nat.cast_sum, Nat.cast_mul, transpose, liftMatrix,
      p, pair, mulVec, mul_comm] using s
  rw [cast_total, mul_comm _ (total x)]
  exact h.trans (pair_le x _ _ hx step)

end Engine.FinitePairing
