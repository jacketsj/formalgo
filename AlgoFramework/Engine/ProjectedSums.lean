import Engine.QuadraticHistory

/-! Natural counters with additions and charges truncated at zero inherit
the quadratic bounds on signed increments. -/

namespace Engine.Quadratic

open scoped BigOperators

variable {ι : Type*} [Fintype ι] {w inc fee : Nat → ι → Nat} {T B a : Nat}

/-- For counters started at zero, a squared energy allowance bounds the
excess of total additions over total charges at each coordinate. -/
theorem cumulative_nat
    (initial : ∀ i, w 0 i = 0)
    (update : ∀ t < T, ∀ i, w (t + 1) i = w t i + inc t i - fee t i)
    (opposed : ∀ t < T, (∑ i, w t i * inc t i) ≤ ∑ i, w t i * fee t i)
    (inc_bound : ∀ t < T, ∀ i, inc t i ≤ B)
    (fee_bound : ∀ t < T, ∀ i, fee t i ≤ B)
    (allowance : T * Fintype.card ι * B ^ 2 ≤ a ^ 2) :
    ∀ i, (∑ t ∈ Finset.range T, inc t i) ≤ (∑ t ∈ Finset.range T, fee t i) + a := by
  let w' : Nat → ι → ℤ := fun t i => w t i
  let g : Nat → ι → ℤ := fun t i => (inc t i : ℤ) - fee t i
  have initial' : ∀ i, w' 0 i = 0 := by simp [w', initial]
  have update' : ∀ t < T, ∀ i, w' (t + 1) i = max 0 (w' t i + g t i) := by
    intro t ht i
    simp only [w', g, update t ht i, cast_truncated_add, add_sub_assoc]
  have opposed' : ∀ t < T, dot (w' t) (g t) ≤ 0 := by
    intro t ht
    simp only [dot, w', g, mul_sub, Finset.sum_sub_distrib, sub_nonpos]
    exact_mod_cast opposed t ht
  have size' : ∀ t < T, ∀ i, |g t i| ≤ (B : ℤ) := by
    intro t ht i
    have hi := inc_bound t ht i
    have hf := fee_bound t ht i
    dsimp [g]
    exact abs_le.mpr ⟨by omega, by omega⟩
  have allowance' : (T : ℤ) * (Fintype.card ι : ℤ) * (B : ℤ) ^ 2 ≤ (a : ℤ) ^ 2 := by
    exact_mod_cast allowance
  intro i
  have hs := cumulative_bound initial' update' opposed' size' (Int.natCast_nonneg a) allowance' i
  have ht : (∑ t ∈ Finset.range T, (inc t i : ℤ)) ≤
      (∑ t ∈ Finset.range T, (fee t i : ℤ)) + a := by
    simpa only [g, Finset.sum_sub_distrib, sub_le_iff_le_add, add_comm (a : ℤ)] using hs
  exact_mod_cast ht

/-- If the per-step energy allowance is at most the horizon, each
coordinate's total excess is at most the horizon itself. -/
theorem cumulative_rate
    (initial : ∀ i, w 0 i = 0)
    (update : ∀ t < T, ∀ i, w (t + 1) i = w t i + inc t i - fee t i)
    (opposed : ∀ t < T, (∑ i, w t i * inc t i) ≤ ∑ i, w t i * fee t i)
    (inc_bound : ∀ t < T, ∀ i, inc t i ≤ B)
    (fee_bound : ∀ t < T, ∀ i, fee t i ≤ B)
    (rate : Fintype.card ι * B ^ 2 ≤ T) :
    ∀ i, (∑ t ∈ Finset.range T, inc t i) ≤ (∑ t ∈ Finset.range T, fee t i) + T := by
  apply cumulative_nat initial update opposed inc_bound fee_bound
  rw [Nat.mul_assoc, pow_two T]
  exact Nat.mul_le_mul_left T rate

end Engine.Quadratic

