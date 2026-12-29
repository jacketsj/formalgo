import Engine.Decisions

/-! Account for the steps executed by an early-stopping sampling process. -/

namespace Engine

open Stochastic Independent
open scoped BigOperators

namespace Sampling

variable {A C : Type*}

/-- Return the final state and the sum of prices for the draws that were applied. -/
def run (p : Process A C) (price : C → A → ℕ) : List A → C → C × ℕ
  | [], c => (c, 0)
  | x :: xs, c =>
    if p.stop c then (c, 0) else
      let (final, later) := run p price xs (p.step c x)
      (final, price c x + later)

theorem run_state (p : Process A C) (price : C → A → ℕ) (draws : List A) (c : C) :
    (run p price draws c).1 = p.run draws c := by
  induction draws generalizing c with
  | nil => rfl
  | cons x xs ih =>
    cases hs : p.stop c <;> simp [run, Process.run, hs, ih]

theorem run_cost_le (p : Process A C) (price : C → A → ℕ) (draws : List A)
    (c : C) (limit : ℕ) (bounded : ∀ c x, price c x ≤ limit) :
    (run p price draws c).2 ≤ draws.length * limit := by
  induction draws generalizing c with
  | nil => simp [run]
  | cons x xs ih =>
    cases hs : p.stop c with
    | true => simp [run, hs]
    | false =>
      simpa only [run, hs, Bool.false_eq_true, if_false, List.length_cons, Nat.succ_mul,
        Nat.add_comm _ limit] using Nat.add_le_add (bounded c x) (ih (p.step c x))

end Sampling

namespace Plan

variable {A B : Type} {P : A → B → Prop} [Fintype B]

/-- Build the tests once, then price their use for each applied draw. -/
def sample (table : Plan (Tests P)) (draws : List A) (s : Finset B)
    (read : Nat := 2) : Plan (Finset B) :=
  table.bind fun t =>
    let price := GreedyWork.testStepPrice (fun (_ : A) (_ : B) => read)
    let result := Sampling.run (GreedyWork.testProcess t) price draws s
    ⟨result.1, result.2, draws.length * (Fintype.card B * read), by
      apply Sampling.run_cost_le
      intro remaining x
      simp only [price, GreedyWork.testStepPrice, Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)⟩

@[simp] theorem sample_budget (table : Plan (Tests P)) (draws : List A) (s : Finset B)
    (read : Nat) :
    (table.sample draws s read).budget = table.budget + draws.length * (Fintype.card B * read) :=
  rfl

theorem sample_value (table : Plan (Tests P)) (draws : List A) (s : Finset B)
    (read : Nat) :
    (table.sample draws s read).value = (GreedyWork.testProcess table.value).run draws s :=
  Sampling.run_state _ _ _ _

variable [Fintype A]

private theorem test_decay (t : Tests P) (law : Law A) {q : ℚ}
    (factor : 0 ≤ q ∧ q < 1) (miss : ∀ b, Tests.miss law P b ≤ q) :
    Decay (GreedyWork.testProcess t) law q (fun s => (s.card : ℚ)) := by
  apply Decay.by_events id (fun _ b x => t.check x b ≠ true) factor
  · intro s hs
    exact Finset.card_pos.mp (Nat.pos_of_ne_zero (of_decide_eq_false hs))
  · intro s x b hb
    simpa [GreedyWork.testProcess] using hb
  · intro _ b
    simpa only [ne_eq, ite_not, t.miss_eq law b] using miss b

omit [Fintype B] [Fintype A] in
private theorem masked_card (t : Tests P) (s : Finset B) :
    masked (GreedyWork.testProcess t) id (fun u => (u.card : ℚ)) s = (s.card : ℚ) := by
  simp only [masked,GreedyWork.testProcess,decide_eq_true_eq,id_eq]
  split
  · simp_all
  · rfl

/-- Expected cost in unresolved items, even before the stopping threshold. -/
theorem sample_expected (table : Plan (Tests P)) (law : Law A) {q : ℚ}
    (factor : 0 ≤ q ∧ q < 1) (miss : ∀ b, Tests.miss law P b ≤ q)
    (n : Nat) (s : Finset B) (read : Nat := 2) :
    law.average n (fun xs => ((table.sample xs s read).value.card : ℚ)) ≤
      (s.card : ℚ) * q ^ n := by
  simpa only [sample_value,Decay.certificate,masked_card] using
    (test_decay table.value law factor miss).certificate.expected_potential_le n s

theorem greedy_card (table : Plan (Tests P)) (actions : Enumeration A) (law : Law A)
    {q : ℚ} (factor : 0 ≤ q ∧ q < 1) (miss : ∀ b, Tests.miss law P b ≤ q)
    (n : Nat) (s : Finset B) (read : Nat := 2) :
    ((table.greedy actions n s read).value.card : ℚ) ≤ (s.card : ℚ) * q ^ n := by
  simpa only [greedy_value,Decay.certificate,masked_card] using
    GreedyPolicy.potential_le (test_decay table.value law factor miss).certificate actions.covers n s

theorem sample_failure (table : Plan (Tests P)) (law : Law A) {q : ℚ}
    (factor : 0 ≤ q ∧ q < 1) (miss : ∀ b, Tests.miss law P b ≤ q)
    (n : Nat) (s : Finset B) (read : Nat := 2) :
    law.average n (fun xs => if (table.sample xs s read).value.card = 0 then (0 : ℚ) else 1) ≤
      (s.card : ℚ) * q ^ n := by
  simpa only [sample_value, Process.failureProbability, Process.failure, GreedyWork.testProcess,
    decide_eq_true_eq] using (test_decay table.value law factor miss).random n s

theorem greedy_success (table : Plan (Tests P)) (actions : Enumeration A) (law : Law A)
    {q : ℚ} (factor : 0 ≤ q ∧ q < 1) (miss : ∀ b, Tests.miss law P b ≤ q)
    {n : Nat} {s : Finset B} (enough : (s.card : ℚ) * q ^ n < 1) (read : Nat := 2) :
    (table.greedy actions n s read).value = ∅ := by
  have stopped := (test_decay table.value law factor miss).greedy actions.covers enough
  rw [greedy_value]
  exact Finset.card_eq_zero.mp (of_decide_eq_true stopped)

end Plan
end Engine
