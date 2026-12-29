import Engine.GreedyPolicy
import Engine.Tests

/-! Account for successor computations during greedy action selection and execution. -/

namespace Engine.GreedyWork

open Engine.Stochastic
open scoped BigOperators

variable {Ω C S : Type*}

private def select {K : Type*} [LinearOrder K] (key : Ω → K) (price : Ω → ℕ) :
    List Ω → Option Ω × ℕ
  | [] => (none, 0)
  | x :: xs =>
    let (best, work) := select key price xs
    match best with
    | none => (some x, work)
    | some y => (some (if key x ≤ key y then x else y), work + price x + price y)

private theorem select_state {K : Type*} [LinearOrder K] (key : Ω → K) (price : Ω → ℕ)
    (xs : List Ω) : (select key price xs).1 = Selection.chooseMin key xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [select, Selection.chooseMin, ← ih]
    rcases select key price xs with ⟨best, work⟩
    cases best <;> rfl

private theorem select_cost_le {K : Type*} [LinearOrder K] (key : Ω → K) (price : Ω → ℕ)
    (limit : ℕ) (bounded : ∀ x, price x ≤ limit) (xs : List Ω) :
    (select key price xs).2 ≤ 2 * xs.length * limit := by
  induction xs with
  | nil => simp [select]
  | cons x xs ih =>
    rcases h : select key price xs with ⟨best, work⟩
    rw [h] at ih
    change work ≤ _ at ih
    cases best with
    | none => simp only [select, h, List.length_cons, Nat.mul_succ, Nat.add_mul]; omega
    | some y =>
      have hx := bounded x
      have hy := bounded y
      simp only [select, h, List.length_cons, Nat.mul_succ, Nat.add_mul, Nat.mul_comm 2 limit]
      omega

/-- Return the same state as the greedy policy, together with the sum of step
prices. Each comparison scores two successors and the selected action advances
the state with one further successor computation. -/
def run (p : Process Ω C) (project : C → S) (potential : S → ℚ)
    (actions : List Ω) (price : C → Ω → ℕ) : ℕ → C → C × ℕ
  | 0, c => (c, 0)
  | n + 1, c =>
    if p.stop c then (c, 0) else
      let (best, work) :=
        select (fun x => masked p project potential (p.step c x)) (price c) actions
      match best with
      | none => (c, work)
      | some x =>
        let (final, later) := run p project potential actions price n (p.step c x)
        (final, work + price c x + later)

theorem run_state (p : Process Ω C) (project : C → S) (potential : S → ℚ)
    (actions : List Ω) (price : C → Ω → ℕ) (n : ℕ) (c : C) :
    (run p project potential actions price n c).1 =
      GreedyPolicy.run p project potential actions n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    cases hs : p.stop c with
    | true => simp [run, GreedyPolicy.run, hs]
    | false =>
      let key x := masked p project potential (p.step c x)
      have erased := select_state key (price c) actions
      rcases h : select key (price c) actions with ⟨best, work⟩
      rw [h] at erased
      change best = _ at erased
      change best = Selection.chooseMin (fun x => masked p project potential (p.step c x)) actions at erased
      dsimp [key] at h
      cases best <;> simp [run, GreedyPolicy.run, GreedyPolicy.choose, hs, h, ← erased, ih]

theorem run_cost_le (p : Process Ω C) (project : C → S) (potential : S → ℚ)
    (actions : List Ω) (price : C → Ω → ℕ) (n : ℕ) (c : C) (limit : ℕ)
    (bounded : ∀ c x, price c x ≤ limit) :
    (run p project potential actions price n c).2 ≤ n * (2 * actions.length + 1) * limit := by
  induction n generalizing c with
  | zero => simp [run]
  | succ n ih =>
    cases hs : p.stop c with
    | true => simp [run, hs]
    | false =>
      let key x := masked p project potential (p.step c x)
      have upper := select_cost_le key (price c) limit (bounded c) actions
      rcases h : select key (price c) actions with ⟨best, work⟩
      rw [h] at upper
      change work ≤ _ at upper
      dsimp [key] at h
      simp only [run, hs, Bool.false_eq_true, if_false, h]
      cases best with
      | none =>
        change work ≤ _
        rw [Nat.succ_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        omega
      | some x =>
        have hx := bounded c x
        have hl := ih (p.step c x)
        change work + price c x + (run p project potential actions price n (p.step c x)).2 ≤ _
        rw [Nat.succ_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        omega

variable {A I : Type} {P : A → I → Prop}

/-- Remove the obligations whose tests return true. -/
def testProcess (t : Engine.Tests P) : Process A (Finset I) where
  stop s := decide (s.card = 0)
  step s x := s.filter fun i => t.check x i = false

/-- Charge one check per outstanding obligation in a successor computation. -/
def testStepPrice (price : A → I → ℕ) (s : Finset I) (x : A) : ℕ :=
  ∑ i ∈ s, price x i

def runTests (t : Engine.Tests P) (actions : List A) (price : A → I → ℕ)
    (n : ℕ) (s : Finset I) : Finset I × ℕ :=
  run (testProcess t) id (fun s => (s.card : ℚ)) actions (testStepPrice price) n s

theorem runTests_state (t : Engine.Tests P) (actions : List A) (price : A → I → ℕ)
    (n : ℕ) (s : Finset I) :
    (runTests t actions price n s).1 =
      GreedyPolicy.run (testProcess t) id (fun s => (s.card : ℚ)) actions n s :=
  run_state _ _ _ _ _ _ _

theorem runTests_cost_le [Fintype I] (t : Engine.Tests P) (actions : List A)
    (price : A → I → ℕ) (n : ℕ) (s : Finset I) (limit : ℕ)
    (bounded : ∀ x i, price x i ≤ limit) :
    (runTests t actions price n s).2 ≤ n * (2 * actions.length + 1) * (Fintype.card I * limit) := by
  apply run_cost_le
  intro remaining x
  calc
    testStepPrice price remaining x ≤ ∑ _i ∈ remaining, limit :=
      Finset.sum_le_sum fun i _ => bounded x i
    _ = remaining.card * limit := by simp
    _ ≤ Fintype.card I * limit := Nat.mul_le_mul_right limit (Finset.card_le_univ _)

end Engine.GreedyWork
