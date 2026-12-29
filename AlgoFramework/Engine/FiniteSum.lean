import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Averaging and charging bounds for finite natural-valued sums. -/

namespace Engine.FiniteSum

open scoped BigOperators
variable {ι : Type*} {s t : Finset ι} {f : ι → Nat} {q k : Nat}

/-- Pull a natural multiplier outside a finite sum. -/
theorem sum_mul_left : (∑ x ∈ s, k * f x) = k * ∑ x ∈ s, f x := by
  simpa only [Nat.nsmul_eq_mul] using Finset.sum_nsmul s k f

/-- A nonempty finite sum has a summand at least as large as its average. -/
theorem exists_large (hs : s.Nonempty) (bound : q ≤ ∑ x ∈ s, f x) :
    ∃ x ∈ s, q ≤ s.card * f x := by
  by_contra h
  have lt : (∑ x ∈ s, s.card * f x) < ∑ _ ∈ s, q :=
    Finset.sum_lt_sum_of_nonempty hs fun x hx =>
      Nat.lt_of_not_ge fun le => h ⟨x, hx, le⟩
  rw [sum_mul_left, Finset.sum_const_nat (m := q) (fun _ _ => rfl)] at lt
  exact Nat.not_lt_of_ge (Nat.mul_le_mul_left _ bound) lt

/-- A nonempty finite sum has a summand at most as large as its average. -/
theorem exists_small (hs : s.Nonempty) (bound : (∑ x ∈ s, f x) ≤ q) :
    ∃ x ∈ s, s.card * f x ≤ q := by
  by_contra h
  have lt : (∑ _ ∈ s, q) < ∑ x ∈ s, s.card * f x :=
    Finset.sum_lt_sum_of_nonempty hs fun x hx =>
      Nat.lt_of_not_ge fun le => h ⟨x, hx, le⟩
  rw [sum_mul_left, Finset.sum_const_nat (m := q) (fun _ _ => rfl)] at lt
  exact Nat.not_lt_of_ge (Nat.mul_le_mul_left _ bound) lt

/-- Charge each element of a subset at least the same amount, using
the total score of the containing set. -/
theorem charge (subset : t ⊆ s) (lower : ∀ x ∈ t, q ≤ k * f x) :
    t.card * q ≤ k * ∑ x ∈ s, f x := by
  calc
    t.card * q = ∑ _ ∈ t, q := (Finset.sum_const_nat fun _ _ => rfl).symm
    _ ≤ ∑ x ∈ t, k * f x := Finset.sum_le_sum lower
    _ ≤ ∑ x ∈ s, k * f x := Finset.sum_le_sum_of_subset subset
    _ = k * ∑ x ∈ s, f x := sum_mul_left

/-- Charge all elements satisfying a predicate. Only those elements
need to obey the lower bound. -/
theorem charge_filter {p : ι → Prop} [DecidablePred p]
    (lower : ∀ x ∈ s, p x → q ≤ k * f x) :
    (s.filter p).card * q ≤ k * ∑ x ∈ s, f x :=
  charge (Finset.filter_subset p s) (fun x hx =>
    lower x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)

/-- With a positive charge per hit, bound the number of hits directly. -/
theorem count_hits {p : ι → Prop} [DecidablePred p] (positive : 0 < q)
    (lower : ∀ x ∈ s, p x → q ≤ k * f x) :
    (s.filter p).card ≤ (k * ∑ x ∈ s, f x) / q :=
  (Nat.le_div_iff_mul_le positive).mpr (charge_filter lower)

end Engine.FiniteSum

