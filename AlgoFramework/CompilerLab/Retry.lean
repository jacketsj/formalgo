import CompilerLab.Coin
import Mathlib.Tactic.NormNum

/-!
# Bounded retry with fresh fair choices

LLM-generated; not checked by a human.

Each failed attempt reaches a fresh copy of the trial tree. The branching semantics
supplies the probability law, and the work budget follows the same paths.
-/

namespace CompilerLab.Coin

variable {α : Type}

/-- Attempt the trial at most `n` times, preserving the first successful result. -/
def retry (trial : Coin (Option α)) : ℕ → Coin (Option α)
  | 0 => .done none
  | n + 1 => trial.bind fun
    | none => retry trial n
    | some x => .done (some x)

private def failureIndicator (a : Option α) (_ : ℕ) : ℚ :=
  match a with
  | none => 1
  | some _ => 0

/-- The probability of returning `none` under the fair-choice semantics. -/
def failure (t : Coin (Option α)) : ℚ :=
  t.expect failureIndicator

/-- The expected work, counting both payments and flips. -/
def expectedCost (t : Coin α) : ℚ :=
  t.expect (fun _ n => (n : ℚ))

private theorem expect_zero (t : Coin α) : t.expect (fun _ _ => 0) = 0 := by
  induction t with
  | done => rfl
  | pay _ _ ih => exact ih
  | flip _ _ ih₁ ih₂ => simp [expect, ih₁, ih₂]

private theorem expect_affine (t : Coin α) (g h : α → ℕ → ℚ) (scale offset : ℚ) :
    t.expect (fun x n => g x n + h x n * scale + offset) =
      t.expect g + t.expect h * scale + offset := by
  induction t generalizing g h with
  | done => rfl
  | pay _ _ ih => exact ih _ _
  | flip _ _ ih₁ ih₂ =>
    simp only [expect, ih₁, ih₂]
    ring

theorem retry_budget_le (trial : Coin (Option α)) (n : ℕ) :
    (retry trial n).budget ≤ n * trial.budget := by
  induction n with
  | zero => simp [retry, budget]
  | succ n ih =>
    rw [retry, Nat.succ_mul, Nat.add_comm (n * trial.budget)]
    apply budget_bind
    intro a
    cases a with
    | none => exact ih
    | some => exact Nat.zero_le _

theorem retry_bits_le (trial : Coin (Option α)) (n : ℕ) :
    (retry trial n).bits ≤ n * trial.bits := by
  induction n with
  | zero => simp [retry, bits]
  | succ n ih =>
    rw [retry, Nat.succ_mul, Nat.add_comm (n * trial.bits)]
    apply bits_bind
    intro a
    cases a with
    | none => exact ih
    | some => exact Nat.zero_le _

/-- Failure requires both a failed first trial and a failed continuation. -/
theorem failure_retry_succ (trial : Coin (Option α)) (n : ℕ) :
    (retry trial (n + 1)).failure = trial.failure * (retry trial n).failure := by
  calc
    _ = trial.expect (fun a w => 0 + failureIndicator a w * (retry trial n).failure + 0) := by
      rw [retry, failure, expect_bind]
      congr 1
      funext a w
      cases a with
      | none =>
        change (retry trial n).expect failureIndicator =
          0 + 1 * (retry trial n).failure + 0
        simp [failure]
      | some => simp [expect, failureIndicator]
    _ = _ := by rw [expect_affine, expect_zero, zero_add, add_zero]; rfl

theorem failure_retry (trial : Coin (Option α)) (n : ℕ) :
    (retry trial n).failure = trial.failure ^ n := by
  induction n with
  | zero => simp [retry, failure, expect, failureIndicator]
  | succ n ih => rw [failure_retry_succ, ih, pow_succ, mul_comm]

private theorem expectedCost_offset (t : Coin α) (w : ℕ) :
    t.expect (fun _ n => ((w + n : ℕ) : ℚ)) = (w : ℚ) + t.expectedCost := by
  simpa only [Nat.cast_add, add_comm, mul_zero, add_zero, zero_add, expectedCost] using
    expect_affine t (fun _ n => (n : ℚ)) (fun _ _ => 0) 0 (w : ℚ)

/-- Every choice pays for the first trial. Only failure incurs more expected work. -/
theorem expectedCost_retry_succ (trial : Coin (Option α)) (n : ℕ) :
    (retry trial (n + 1)).expectedCost =
      trial.expectedCost + trial.failure * (retry trial n).expectedCost := by
  calc
    _ = trial.expect (fun a w =>
        (w : ℚ) + failureIndicator a w * (retry trial n).expectedCost + 0) := by
      rw [retry, expectedCost, expect_bind]
      congr 1
      funext a w
      cases a with
      | none => simpa only [failureIndicator, one_mul, add_zero] using
          expectedCost_offset (retry trial n) w
      | some => simp [expect, failureIndicator]
    _ = _ := by rw [expect_affine, add_zero]; rfl

/-- This trial succeeds with probability three quarters. -/
def quarterFailureTrial : Coin (Option Unit) :=
  .flip (.done (some ())) (.flip (.done (some ())) (.done none))

theorem quarterFailureTrial_failure : quarterFailureTrial.failure = 1 / 4 := by
  norm_num [quarterFailureTrial, failure, expect, failureIndicator]

example n : (retry quarterFailureTrial n).failure = (1 / 4 : ℚ) ^ n := by
  rw [failure_retry, quarterFailureTrial_failure]

example : 1 - (retry quarterFailureTrial 2).failure = 15 / 16 := by
  rw [failure_retry, quarterFailureTrial_failure]
  norm_num

end CompilerLab.Coin
