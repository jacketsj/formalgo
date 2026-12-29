import Mathlib

/-!
# Dyadic bound for minimum-degree elimination

If the sum of live incidences is at most M, choosing a minimum-degree
vertex among k remaining vertices costs at most ⌊M/k⌋. The cumulative
cost has a natural-number dyadic envelope, without real logarithms
or numerical approximation of a harmonic series.
-/

namespace BlockFlow.Gen.Shortcut

open Finset

/-- Remaining budget for a minimum-degree elimination with k vertices left. -/
def harmonicCharge (M k : ℕ) : ℕ := ∑ i ∈ range k, M / (i + 1)

-- Sketch: Removing one vertex frees one summand of the budget.
theorem harmonicCharge_succ (M k : ℕ) : harmonicCharge M (k + 1) = harmonicCharge M k + M / (k + 1) := by
  unfold harmonicCharge
  rw [sum_range_succ]

-- Sketch: The larger range contains the smaller range and every summand is nonnegative.
theorem harmonicCharge_mono (M : ℕ) {k l : ℕ} (h : k ≤ l) : harmonicCharge M k ≤ harmonicCharge M l :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)

-- Sketch: Split the range of size 2^(r+1) into equal halves. Each term of the
-- second half is at most M/2^r, so their total is at most M.
theorem harmonicCharge_pow_le (M r : ℕ) : harmonicCharge M (2 ^ r) ≤ M * (r + 1) := by
  induction r with
  | zero => simp [harmonicCharge]
  | succ r ih =>
    let k := 2 ^ r
    have hk : 0 < k := by unfold k; positivity
    have htail : (∑ i ∈ range k, M / (k + i + 1)) ≤ M := by
      calc
        _ ≤ ∑ _ ∈ range k, M / k := sum_le_sum fun i _ => Nat.div_le_div_left (by omega) hk
        _ = k * (M / k) := by simp
        _ ≤ M := Nat.mul_div_le _ _
    have he : harmonicCharge M (2 ^ (r + 1)) = harmonicCharge M k + ∑ i ∈ range k, M / (k + i + 1) := by
      unfold harmonicCharge
      rw [show (2 : ℕ) ^ (r + 1) = k + k by unfold k; rw [pow_succ]; omega, sum_range_add]
    rw [he]
    exact (Nat.add_le_add ih htail).trans (by ring_nf; exact le_rfl)

-- Sketch: The dyadic ceiling of k is a power of two greater than or equal
-- to k. Increase the range and apply the dyadic bound.
theorem harmonicCharge_le (M k : ℕ) : harmonicCharge M k ≤ M * (Nat.clog 2 k + 1) :=
  (harmonicCharge_mono M (Nat.le_pow_clog (by decide : 1 < 2) k)).trans
    (harmonicCharge_pow_le M (Nat.clog 2 k))

end BlockFlow.Gen.Shortcut
