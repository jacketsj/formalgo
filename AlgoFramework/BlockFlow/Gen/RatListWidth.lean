import BlockFlow.Gen.RatWidthOps

/-! Finite rational sums with a shared denominator. Every partial sum
of a bounded list uses one denominator cap and the logarithm of the
number of summands, rather than a product of their individual widths. -/

namespace BlockFlow.Gen

theorem list_abs_sum_le {xs : List ℚ} {M : Nat} (h : ∀ q ∈ xs, |q| ≤ (M : ℚ)) :
    |xs.sum| ≤ (xs.length * M : Nat) := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    have hq := h q (by simp)
    have ht := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    apply (abs_add_le q qs.sum).trans
    push_cast at ht
    simp only [List.length_cons, Nat.succ_mul, Nat.cast_add, Nat.cast_mul]
    linarith

/-- The bound remains linear in the individual widths and the logarithm
of the source list length. -/
theorem list_sum_width {xs : List ℚ} {D w v u : Nat} (hD : 0 < D) (hd : D ≤ 2^w)
    (hlen : xs.length ≤ 2^v) (hden : ∀ q ∈ xs, Denom D q)
    (hmag : ∀ q ∈ xs, |q| ≤ (2^u : Nat)) : RatWidth (w+(v+u)+1) xs.sum := by
  have hp : xs.length * 2^u ≤ 2^(v+u) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul hlen le_rfl
  exact (Denom.list_sum hden).width hD (list_abs_sum_le hmag) hd hp

theorem list_take_width {xs : List ℚ} {D w v u : Nat} (hD : 0 < D) (hd : D ≤ 2^w)
    (hlen : xs.length ≤ 2^v) (hden : ∀ q ∈ xs, Denom D q)
    (hmag : ∀ q ∈ xs, |q| ≤ (2^u : Nat)) (i : Nat) : RatWidth (w+(v+u)+1) (xs.take i).sum := by
  have ht : (xs.take i).length ≤ 2^v := by
    rw [List.length_take]
    exact (min_le_right _ _).trans hlen
  apply list_sum_width hD hd ht
  · intro q hq
    exact hden q (List.mem_of_mem_take hq)
  · intro q hq
    exact hmag q (List.mem_of_mem_take hq)

end BlockFlow.Gen
