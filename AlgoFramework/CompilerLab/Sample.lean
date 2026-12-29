import CompilerLab.Coin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Dyadic sampling in fair-coin trees

LLM-generated; not checked by a human.

The two branches split an interval of indices into equal halves. The construction
represents the distribution by a finite tree.
-/

open scoped BigOperators

namespace CompilerLab.Coin

variable {α : Type}

/-- Label each leaf by an index in the interval starting at `base`. -/
def sampleFrom (f : ℕ → α) : ℕ → ℕ → Coin α
  | 0, base => .done (f base)
  | k + 1, base => .flip (sampleFrom f k base) (sampleFrom f k (base + 2 ^ k))

/-- Start the dyadic sampling interval at zero. -/
def sample (k : ℕ) (f : ℕ → α) : Coin α :=
  sampleFrom f k 0

/-- The cost of one complete root-to-leaf path. -/
inductive PathCost : Coin α → ℕ → Prop
  | done (x : α) : PathCost (.done x) 0
  | pay (w : ℕ) {t : Coin α} {n : ℕ} : PathCost t n → PathCost (.pay w t) (w + n)
  | left {l r : Coin α} {n : ℕ} : PathCost l n → PathCost (.flip l r) (1 + n)
  | right {l r : Coin α} {n : ℕ} : PathCost r n → PathCost (.flip l r) (1 + n)

theorem pathCost_sampleFrom (f : ℕ → α) (k base : ℕ) {n : ℕ}
    (h : PathCost (sampleFrom f k base) n) : n = k := by
  induction k generalizing base n with
  | zero =>
    rw [sampleFrom] at h
    cases h
    rfl
  | succ k ih =>
    rw [sampleFrom] at h
    cases h with
    | left h => rw [ih _ h, Nat.add_comm]
    | right h => rw [ih _ h, Nat.add_comm]

theorem bits_sampleFrom (f : ℕ → α) (k base : ℕ) :
    (sampleFrom f k base).bits = k := by
  induction k generalizing base with
  | zero => rfl
  | succ k ih => simp only [sampleFrom, bits, ih, max_self]

theorem budget_sampleFrom (f : ℕ → α) (k base : ℕ) :
    (sampleFrom f k base).budget = k := by
  induction k generalizing base with
  | zero => rfl
  | succ k ih => simp only [sampleFrom, budget, ih, max_self, Nat.add_comm]

/-- Each index contributes exactly one term to the average, observed at cost `k`. -/
theorem expect_sampleFrom (f : ℕ → α) (k base : ℕ) (g : α → ℕ → ℚ) :
    (sampleFrom f k base).expect g =
      (∑ i ∈ Finset.range (2 ^ k), g (f (base + i)) k) / (2 : ℚ) ^ k := by
  induction k generalizing base g with
  | zero => simp [sampleFrom, expect]
  | succ k ih =>
    rw [sampleFrom, expect, ih, ih, pow_succ (2 : ℕ), Nat.mul_two, Finset.sum_range_add,
      pow_succ (2 : ℚ)]
    simp only [Nat.add_assoc, Nat.add_comm 1 k]
    ring

theorem expect_sample (k : ℕ) (f : ℕ → α) (g : α → ℕ → ℚ) :
    (sample k f).expect g = (∑ i ∈ Finset.range (2 ^ k), g (f i) k) / (2 : ℚ) ^ k := by
  simpa only [sample, Nat.zero_add] using expect_sampleFrom f k 0 g

/-- One draw, with rejection represented by `none`. -/
def sampleBelow (k n : ℕ) : Coin (Option ℕ) :=
  sample k (fun i => if i < n then some i else none)

theorem sampleBelow_probability (k n i : ℕ) (hn : n ≤ 2 ^ k) (hi : i < n) :
    (sampleBelow k n).expect (fun result _ => if result = some i then 1 else 0) =
      1 / (2 : ℚ) ^ k := by
  rw [sampleBelow, expect_sample]
  have himem : i ∈ Finset.range (2 ^ k) := Finset.mem_range.mpr (lt_of_lt_of_le hi hn)
  rw [Finset.sum_eq_single_of_mem i himem]
  · simp [hi]
  · intro j _ hne
    by_cases hj : j < n <;> simp [hj, hne]

end CompilerLab.Coin
