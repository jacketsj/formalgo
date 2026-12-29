import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Mathematical histories given by deterministic iteration, with induction,
projection, relational preservation and additive accounting. -/

namespace Engine.History

open scoped BigOperators

variable {S U : Type*}

/-- The state after a prescribed number of applications of a function. -/
def atStep (next : S → S) (init : S) (t : Nat) : S := next^[t] init

@[simp] theorem atStep_zero (next : S → S) (init : S) : atStep next init 0 = init := rfl

@[simp] theorem atStep_succ (next : S → S) (init : S) (t : Nat) :
    atStep next init (t + 1) = next (atStep next init t) :=
  Function.iterate_succ_apply' next t init

variable {next : S → S} {init : S}

/-- A time-indexed invariant holds throughout a bounded history if its
initial value holds and each step before the horizon preserves it. -/
theorem invariant {P : Nat → S → Prop} {T : Nat}
    (start : P 0 init) (step : ∀ t < T, ∀ s, P t s → P (t + 1) (next s)) :
    ∀ t ≤ T, P t (atStep next init t) := by
  intro t ht
  induction t with
  | zero => exact start
  | succ t ih =>
    rw [atStep_succ]
    exact step t (Nat.lt_of_succ_le ht) _ (ih (Nat.le_of_succ_le ht))

/-- A projection that commutes with the step function commutes with its
entire history. -/
theorem project {observe : S → U} {advance : U → U}
    (commute : ∀ s, observe (next s) = advance (observe s)) (t : Nat) :
    observe (atStep next init t) = atStep advance (observe init) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [atStep_succ, atStep_succ, commute, ih]

/-- A relation preserved by paired steps holds at every pair of
corresponding states. -/
theorem relate {advance : U → U} {start : U} {related : S → U → Prop}
    (initial : related init start)
    (step : ∀ s u, related s u → related (next s) (advance u)) (t : Nat) :
    related (atStep next init t) (atStep advance start t) := by
  induction t with
  | zero => exact initial
  | succ t ih =>
    rw [atStep_succ, atStep_succ]
    exact step _ _ ih

/-- A step-invariant observation retains its initial value at every time. -/
theorem fixed {observe : S → U} (keep : ∀ s, observe (next s) = observe s) (t : Nat) :
    observe (atStep next init t) = observe init := by
  induction t with
  | zero => rfl
  | succ t ih => rwa [atStep_succ, keep]

section Accounting

variable {R : Type*} [AddCommMonoid R] {value fee : Nat → R} {T : Nat}

/-- Exact additive increments sum to the total change over a finite
history. -/
theorem sum_eq (step : ∀ t < T, value (t + 1) = value t + fee t) :
    value T = value 0 + ∑ t ∈ Finset.range T, fee t := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [step t (Nat.lt_succ_self t), ih (fun i hi => step i (Nat.lt_succ_of_lt hi)),
      Finset.sum_range_succ, add_assoc]

variable [Preorder R] [AddRightMono R]

/-- Local additive upper bounds sum to an upper bound for the whole
history. -/
theorem sum_le (step : ∀ t < T, value (t + 1) ≤ value t + fee t) :
    value T ≤ value 0 + ∑ t ∈ Finset.range T, fee t := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    exact (step t (Nat.lt_succ_self t)).trans
      (add_le_add_left (ih (fun i hi => step i (Nat.lt_succ_of_lt hi))) _)

end Accounting
end Engine.History

