import BlockFlow.Algo.AttemptBound

/-! # Charging a subset of the steps of a stopped process

A block selection costs one unit. The same proof works for any
nonnegative integer charge determined by the state and current draw.
The controller aborts before executing an unaffordable step.
-/
namespace BlockFlow.Ipm.Nonlinear.Cap

open Engine.Stochastic Engine.Independent Finset

variable {Ω C : Type} (P : Process Ω C) (fee : C → Ω → ℕ)

def spent : List Ω → C → ℕ
  | [], _ => 0
  | x :: xs, s => if P.stop s then 0 else fee s x + spent xs (P.step s x)

def run : List Ω → C → ℕ → Option C
  | [], s, _ => some s
  | x :: xs, s, b =>
    if P.stop s then some s
    else if fee s x ≤ b then run xs (P.step s x) (b - fee s x)
    else none

-- Sketch: Before stopping, subtract the current charge and use the
-- same bound for the remaining suffix.
theorem run_eq (xs : List Ω) (s : C) (b : ℕ) :
    run P fee xs s b = if spent P fee xs s ≤ b then some (P.run xs s) else none := by
  induction xs generalizing s b with
  | nil => simp [run, spent, Process.run]
  | cons x xs ih =>
    by_cases hs : P.stop s
    · simp [run, spent, Process.run, hs]
    · simp only [run, spent, Process.run, hs, ih]
      split_ifs <;> first | rfl | omega

variable [Fintype Ω] (d : Law Ω)

-- Sketch: Condition on the next draw at the current state. The
-- stopped branch contributes no further work.
theorem average_spent {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ s, P.stop s = false → ∑ x, (d.mass x : ℝ) * fee s x ≤ a)
    (n : ℕ) (s : C) :
    (d.average n (fun xs => (spent P fee xs s : ℚ)) : ℝ) ≤ n * a := by
  induction n generalizing s with
  | zero => simp [spent]
  | succ n ih =>
    cases hs : P.stop s with
    | true =>
      rw [Law.average_succ]
      simp only [spent, hs, if_true, Nat.cast_zero, Law.average_const, mul_zero, sum_const_zero,
        Rat.cast_zero]
      positivity
    | false =>
      rw [Law.average_succ]
      simp only [spent, hs, Bool.false_eq_true, if_false, Nat.cast_add, Law.average_add,
        Law.average_const, Rat.cast_sum, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast,
        mul_add, sum_add_distrib]
      have hm : (∑ x, (d.mass x : ℝ)) = 1 := by exact_mod_cast d.total
      rw [Nat.cast_one, add_mul, one_mul, add_comm _ a]
      refine add_le_add (hf s hs) ?_
      have he : (∑ x, (d.mass x : ℝ) * ((n : ℝ) * a)) = n * a := by rw [← sum_mul, hm, one_mul]
      refine le_trans (sum_le_sum fun x _ => ?_) he.le
      exact mul_le_mul_of_nonneg_left (ih (P.step s x)) (by exact_mod_cast d.nonneg x)

end BlockFlow.Ipm.Nonlinear.Cap
