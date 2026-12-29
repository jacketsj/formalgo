import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Counting the visits to each index in a finite history permits changing
the order of a sum from time indices to visited indices. -/

namespace Engine.Visits

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

/-- The number of visits to index `i` before time `t`. -/
def count (x : Nat → ι) : Nat → ι → Nat
  | 0, _ => 0
  | t + 1, i => count x t i + if x t = i then 1 else 0

@[simp] theorem count_zero (x : Nat → ι) (i : ι) : count x 0 i = 0 := rfl

theorem count_succ (x : Nat → ι) (t : Nat) (i : ι) :
    count x (t + 1) i = count x t i + if x t = i then 1 else 0 := rfl

variable [Fintype ι]

/-- Weight visits by a function of the visited index, or sum the same
weights directly over the time indices. -/
theorem sum_count_mul {R : Type*} [Semiring R] (x : Nat → ι) (t : Nat) (f : ι → R) :
    ∑ i, (count x t i : R) * f i = ∑ k ∈ Finset.range t, f (x k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [count_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib, ih,
      Finset.sum_range_succ]
    simp [ite_mul]

/-- Exactly one coordinate is visited per time index. -/
theorem total_count (x : Nat → ι) (t : Nat) : ∑ i, count x t i = t := by
  simpa using sum_count_mul x t (fun _ => (1 : Nat))

omit [Fintype ι] in
/-- A history of single-coordinate increments agrees with visit counts
plus its starting values. The update law is needed only before `T`. -/
theorem history_count_add (x : Nat → ι) (c : Nat → ι → Nat) (T : Nat)
    (step : ∀ k < T, ∀ i, c (k + 1) i = c k i + if x k = i then 1 else 0) :
    ∀ i, c T i = c 0 i + count x T i := by
  have aux : ∀ t ≤ T, ∀ i, c t i = c 0 i + count x t i := by
    intro t
    induction t with
    | zero => intro _ i; simp
    | succ t ih =>
      intro ht i
      rw [step t (by omega) i, count_succ, ih (by omega) i, Nat.add_assoc]
  exact aux T le_rfl

omit [Fintype ι] in
/-- Starting the increment history at zero gives exactly the visit counts. -/
theorem history_count (x : Nat → ι) (c : Nat → ι → Nat) (T : Nat)
    (initial : ∀ i, c 0 i = 0)
    (step : ∀ k < T, ∀ i, c (k + 1) i = c k i + if x k = i then 1 else 0) :
    ∀ i, c T i = count x T i := by
  intro i
  rw [history_count_add x c T step i, initial i, Nat.zero_add]

/-- Reindex a weighted increment history, retaining its initial contribution. -/
theorem history_sum_add {R : Type*} [Semiring R] (x : Nat → ι) (c : Nat → ι → Nat) (T : Nat)
    (step : ∀ k < T, ∀ i, c (k + 1) i = c k i + if x k = i then 1 else 0)
    (f : ι → R) :
    ∑ i, (c T i : R) * f i = (∑ i, (c 0 i : R) * f i) + ∑ k ∈ Finset.range T, f (x k) := by
  simp only [history_count_add x c T step, Nat.cast_add, add_mul, Finset.sum_add_distrib,
    sum_count_mul]

/-- Reindex a weighted increment history starting at zero. -/
theorem history_sum {R : Type*} [Semiring R] (x : Nat → ι) (c : Nat → ι → Nat) (T : Nat)
    (initial : ∀ i, c 0 i = 0)
    (step : ∀ k < T, ∀ i, c (k + 1) i = c k i + if x k = i then 1 else 0)
    (f : ι → R) :
    ∑ i, (c T i : R) * f i = ∑ k ∈ Finset.range T, f (x k) := by
  simpa [initial] using history_sum_add x c T step f

end Engine.Visits
