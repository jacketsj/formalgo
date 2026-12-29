import Engine.History
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Scaled comparisons of finite natural sums and their pointwise bounds.
The history versions count one entry per step. -/

namespace Engine.History

open scoped BigOperators

variable {R ι : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
  {q a T : Nat} {b c : R}

/-- An upper bound by a finite sum plus an allowance can be scaled and
then bounded by summing pointwise upper bounds. -/
theorem finset_scaled_le {s : Finset ι} {fee : ι → Nat}
    (hc : 0 ≤ c) (budget : q ≤ (∑ i ∈ s, fee i) + a)
    (localBound : ∀ i ∈ s, (fee i : R) * c ≤ b) :
    (q : R) * c ≤ (s.card : R) * b + (a : R) * c := by
  have hcast : (q : R) ≤ (∑ i ∈ s, (fee i : R)) + a := by exact_mod_cast budget
  calc
    (q : R) * c ≤ ((∑ i ∈ s, (fee i : R)) + a) * c :=
      mul_le_mul_of_nonneg_right hcast hc
    _ = (∑ i ∈ s, (fee i : R) * c) + (a : R) * c := by rw [add_mul, Finset.sum_mul]
    _ ≤ (∑ _i ∈ s, b) + (a : R) * c := add_le_add_left (Finset.sum_le_sum localBound) _
    _ = _ := by simp [nsmul_eq_mul]

/-- Pointwise lower bounds compare the cardinality of a set with an
upper bound on its total. -/
theorem finset_scaled_ge {s : Finset ι} {fee : ι → Nat}
    (hc : 0 ≤ c) (budget : (∑ i ∈ s, fee i) ≤ q + a)
    (localBound : ∀ i ∈ s, b ≤ (fee i : R) * c) :
    (s.card : R) * b ≤ (q : R) * c + (a : R) * c := by
  have hcast : (∑ i ∈ s, (fee i : R)) ≤ (q : R) + a := by exact_mod_cast budget
  calc
    (s.card : R) * b = ∑ _i ∈ s, b := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, (fee i : R) * c := Finset.sum_le_sum localBound
    _ = (∑ i ∈ s, (fee i : R)) * c := by rw [Finset.sum_mul]
    _ ≤ ((q : R) + a) * c := mul_le_mul_of_nonneg_right hcast hc
    _ = _ := add_mul _ _ _

variable {fee : Nat → Nat}

/-- Scale a total bounded by the sum of the step fees and an allowance,
using a uniform scaled upper bound for every step. -/
theorem sum_scaled_le
    (hc : 0 ≤ c) (budget : q ≤ (∑ t ∈ Finset.range T, fee t) + a)
    (localBound : ∀ t < T, (fee t : R) * c ≤ b) :
    (q : R) * c ≤ (T : R) * b + (a : R) * c := by
  simpa only [Finset.card_range] using
    finset_scaled_le hc budget (fun t ht => localBound t (Finset.mem_range.mp ht))

/-- When the allowance equals the horizon, factor out the number of
steps in the scaled upper bound. -/
theorem mean_scaled_le
    (hc : 0 ≤ c) (budget : q ≤ (∑ t ∈ Finset.range T, fee t) + T)
    (localBound : ∀ t < T, (fee t : R) * c ≤ b) :
    (q : R) * c ≤ (T : R) * (b + c) := by
  simpa only [mul_add] using sum_scaled_le hc budget localBound

/-- Scale a bound on the sum of step fees and compare it with a uniform
scaled lower bound at every step. -/
theorem sum_scaled_ge
    (hc : 0 ≤ c) (budget : (∑ t ∈ Finset.range T, fee t) ≤ q + a)
    (localBound : ∀ t < T, b ≤ (fee t : R) * c) :
    (T : R) * b ≤ (q : R) * c + (a : R) * c := by
  simpa only [Finset.card_range] using
    finset_scaled_ge hc budget (fun t ht => localBound t (Finset.mem_range.mp ht))

/-- The scaled lower comparison when the allowance equals the horizon. -/
theorem mean_scaled_ge
    (hc : 0 ≤ c) (budget : (∑ t ∈ Finset.range T, fee t) ≤ q + T)
    (localBound : ∀ t < T, b ≤ (fee t : R) * c) :
    (T : R) * b ≤ (q : R) * c + (T : R) * c :=
  sum_scaled_ge hc budget localBound

end Engine.History

