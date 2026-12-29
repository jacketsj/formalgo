import Engine.Quadratic

/-! Accumulate quadratic energy bounds and coordinate sums over a finite
sequence of updates truncated at zero. -/

namespace Engine.Quadratic

open scoped BigOperators

variable {ι R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  {w g : Nat → ι → R} {T : Nat} {B : R}

/-- Truncation at zero only increases a coordinate compared to the sum of
its starting value and all signed increments. -/
theorem sum_le_coord
    (update : ∀ t < T, ∀ i, w (t + 1) i = max 0 (w t i + g t i)) (i : ι) :
    w 0 i + (∑ t ∈ Finset.range T, g t i) ≤ w T i := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    exact (add_le_add_left (ih (fun t ht => update t (Nat.lt_succ_of_lt ht))) _).trans
      (by rw [update T (Nat.lt_succ_self T) i]; exact le_max_right _ _)

variable [Fintype ι]

/-- The increase in energy over a history is bounded by the number of
updates times the uniform per-step energy bound. -/
theorem history_bound
    (update : ∀ t < T, ∀ i, w (t + 1) i = max 0 (w t i + g t i))
    (opposed : ∀ t < T, dot (w t) (g t) ≤ 0)
    (size : ∀ t < T, ∀ i, |g t i| ≤ B) :
    energy (w T) ≤ energy (w 0) + (T : R) * (Fintype.card ι : R) * B ^ 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    have prev := ih (fun t ht => update t (Nat.lt_succ_of_lt ht))
      (fun t ht => opposed t (Nat.lt_succ_of_lt ht))
      (fun t ht => size t (Nat.lt_succ_of_lt ht))
    calc
      energy (w (T + 1)) ≤ energy (w T) + (Fintype.card ι : R) * B ^ 2 :=
        step_bound (update T (Nat.lt_succ_self T)) (opposed T (Nat.lt_succ_self T))
          (size T (Nat.lt_succ_self T))
      _ ≤ energy (w 0) + (T : R) * (Fintype.card ι : R) * B ^ 2 +
          (Fintype.card ι : R) * B ^ 2 := add_le_add_left prev _
      _ = _ := by rw [Nat.cast_succ]; ring

/-- Starting from a zero vector eliminates the initial energy term. -/
theorem history_bound_zero
    (initial : ∀ i, w 0 i = 0)
    (update : ∀ t < T, ∀ i, w (t + 1) i = max 0 (w t i + g t i))
    (opposed : ∀ t < T, dot (w t) (g t) ≤ 0)
    (size : ∀ t < T, ∀ i, |g t i| ≤ B) :
    energy (w T) ≤ (T : R) * (Fintype.card ι : R) * B ^ 2 := by
  have h0 : energy (w 0) = 0 := by simp [energy, initial]
  simpa only [h0, zero_add] using history_bound update opposed size

/-- An energy bound by the square of a nonnegative value bounds every
cumulative coordinate increment by that value. -/
theorem cumulative_bound {a : R}
    (initial : ∀ i, w 0 i = 0)
    (update : ∀ t < T, ∀ i, w (t + 1) i = max 0 (w t i + g t i))
    (opposed : ∀ t < T, dot (w t) (g t) ≤ 0)
    (size : ∀ t < T, ∀ i, |g t i| ≤ B)
    (ha : 0 ≤ a) (h : (T : R) * (Fintype.card ι : R) * B ^ 2 ≤ a ^ 2)
    (i : ι) : (∑ t ∈ Finset.range T, g t i) ≤ a := by
  have hs := sum_le_coord update i
  rw [initial i, zero_add] at hs
  exact hs.trans (coordinate_le ha ((history_bound_zero initial update opposed size).trans h) i)

end Engine.Quadratic

