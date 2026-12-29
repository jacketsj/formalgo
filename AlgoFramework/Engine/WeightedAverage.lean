import Engine.Grid
import Engine.FinitePairing

/-! Upward rounding of a weighted mean preserves lower comparisons and
adds at most one unit to scaled upper comparisons. -/

namespace Engine.FinitePairing

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Cast the natural pairing into any semiring. -/
@[simp] theorem cast_pair {R : Type*} [Semiring R] (w v : ι → Nat) :
    ((pair w v : Nat) : R) = pair (fun i => (w i : R)) (fun i => (v i : R)) := by
  simp only [pair, Nat.cast_sum, Nat.cast_mul]

/-- Cast the natural total into any additive monoid with natural casts. -/
@[simp] theorem cast_total {R : Type*} [AddCommMonoidWithOne R] (w : ι → Nat) :
    ((total w : Nat) : R) = total (fun i => (w i : R)) := by
  simp only [total, Nat.cast_sum]

/-- Factor a common scalar on the right out of a pairing. -/
theorem pair_mul_right {R : Type*} [Semiring R] (w v : ι → R) (c : R) :
    pair w (fun i => v i * c) = pair w v * c := by
  simp only [pair, Finset.sum_mul, mul_assoc]

/-- A zero total of natural weights gives a zero pairing. -/
theorem pair_eq_zero_of_total_eq_zero (w v : ι → Nat) (h : total w = 0) :
    pair w v = 0 := by
  have hw := Finset.sum_eq_zero_iff.mp (show ∑ i, w i = 0 from h)
  simp [pair, hw]

end Engine.FinitePairing

namespace Engine.Grid

open FinitePairing

variable {ι : Type*} [Fintype ι]

/-- Rounding the weighted mean upwards covers its weighted sum. If the
total weight is zero, both the weighted sum and rounded mean are zero. -/
theorem weighted_le_roundUp (w v : ι → Nat) :
    pair w v ≤ roundUp (pair w v) (total w) * total w := by
  by_cases h : total w = 0
  · simp [h, pair_eq_zero_of_total_eq_zero w v h]
  · exact le_roundUp_mul _ _ (Nat.pos_of_ne_zero h)

/-- A pointwise upper bound also bounds the rounded weighted mean. -/
theorem roundUp_le_max (w v : ι → Nat) (B : Nat) (h : ∀ i, v i ≤ B) :
    roundUp (pair w v) (total w) ≤ B := by
  by_cases hz : total w = 0
  · simp [hz]
  · apply (roundUp_le_iff (Nat.pos_of_ne_zero hz)).2
    simpa only [Nat.mul_comm B (total w)] using pair_le w v B (fun _ => Nat.zero_le _) h

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Rounding a weighted average adds at most one unit of the given
nonnegative scale to a scaled upper comparison. -/
theorem cast_roundUp_le (w v : ι → Nat) {b c : R} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ((pair w v : Nat) : R) * c ≤ ((total w : Nat) : R) * b) :
    (roundUp (pair w v) (total w) : R) * c ≤ b + c :=
  cast_roundUp_mul_le hb hc h

/-- A scaled lower comparison is preserved by rounding when the total
weight is positive. -/
theorem le_cast_roundUp (w v : ι → Nat) {b c : R} (hw : 0 < total w) (hc : 0 ≤ c)
    (h : ((total w : Nat) : R) * b ≤ ((pair w v : Nat) : R) * c) :
    b ≤ (roundUp (pair w v) (total w) : R) * c :=
  le_cast_roundUp_mul hw hc h

end Engine.Grid
