import Mathlib.Data.Nat.Basic

/-! Kernels describe terminating runs, their outputs and their work. The
constructors account for the work of the component runs and the control
flow. Specifications state the existence of a successful bounded run. -/
namespace Engine

structure Kernel (A B : Type) where
  run : A → B → Nat → Prop

namespace Kernel

variable {A B C : Type}

/-- A single abstract action, with unit work. -/
def act (f : A → B) : Kernel A B where
  run x y k := y = f x ∧ k = 1

def thenDo (p : Kernel A B) (q : Kernel B C) : Kernel A C where
  run x z k := ∃ y i j, p.run x y i ∧ q.run y z j ∧ k = i + j

/-- Testing the guard costs one unit of work. -/
def branch (g : A → Prop) (p q : Kernel A B) : Kernel A B where
  run x y k := (g x ∧ ∃ i, p.run x y i ∧ k = 1 + i) ∨
    (¬ g x ∧ ∃ i, q.run x y i ∧ k = 1 + i)

/-- A finite loop run, including every guard test and the final failed test. -/
inductive Repeat (g : A → Prop) (body : Kernel A A) : A → A → Nat → Prop
  | stop {x : A} (h : ¬ g x) : Repeat g body x x 1
  | step {x y z : A} {i j : Nat} (h : g x) (hb : body.run x y i)
      (ht : Repeat g body y z j) : Repeat g body x z (1 + i + j)

def loop (g : A → Prop) (body : Kernel A A) : Kernel A A := ⟨Repeat g body⟩

/-- Use a kernel on one field of a product, retaining the other field. -/
def first (p : Kernel A B) (C : Type) : Kernel (A × C) (B × C) where
  run x y k := p.run x.1 y.1 k ∧ y.2 = x.2

def second (p : Kernel A B) (C : Type) : Kernel (C × A) (C × B) where
  run x y k := p.run x.2 y.2 k ∧ y.1 = x.1

/-- A terminating run meeting its postcondition within a work budget. -/
def Meets (p : Kernel A B) (x : A) (P : B → Prop) (budget : Nat) : Prop :=
  ∃ y k, p.run x y k ∧ P y ∧ k ≤ budget

variable {p q : Kernel A B} {x : A} {P Q : B → Prop} {n m : Nat}

theorem Meets.witness (h : p.Meets x P n) : ∃ y, P y := by
  obtain ⟨y, _, _, hy, _⟩ := h
  exact ⟨y, hy⟩

theorem Meets.weaken (h : p.Meets x P n) (post : ∀ y, P y → Q y) (bound : n ≤ m) :
    p.Meets x Q m := by
  obtain ⟨y, k, hr, hy, hk⟩ := h
  exact ⟨y, k, hr, post y hy, Nat.le_trans hk bound⟩

/-- Reuse a bounded run when its input, output or implementation changes. -/
theorem Meets.transport {D E : Type} {r : Kernel D E} {a : D} {R : E → Prop}
    (h : p.Meets x P n)
    (lift : ∀ y k, p.run x y k → P y → ∃ z j, r.run a z j ∧ R z ∧ j ≤ k) :
    r.Meets a R n := by
  obtain ⟨y, k, hr, hy, hk⟩ := h
  obtain ⟨z, j, hs, hz, hj⟩ := lift y k hr hy
  exact ⟨z, j, hs, hz, Nat.le_trans hj hk⟩

theorem meets_act (f : A → B) (h : P (f x)) : (act f).Meets x P 1 :=
  ⟨f x, 1, ⟨rfl, rfl⟩, h, Nat.le_refl _⟩

theorem Meets.thenDo {r : Kernel B C} {R : C → Prop} (h : p.Meets x P n)
    (next : ∀ y, P y → r.Meets y R m) : (p.thenDo r).Meets x R (n + m) := by
  obtain ⟨y, i, hp, hy, hi⟩ := h
  obtain ⟨z, j, hr, hz, hj⟩ := next y hy
  exact ⟨z, i + j, ⟨y, i, j, hp, hr, rfl⟩, hz, Nat.add_le_add hi hj⟩

theorem Meets.branch_true {g : A → Prop} (h : p.Meets x P n) (hg : g x) :
    (branch g p q).Meets x P (1 + n) := by
  obtain ⟨y, k, hr, hy, hk⟩ := h
  exact ⟨y, 1 + k, Or.inl ⟨hg, k, hr, rfl⟩, hy, by omega⟩

theorem Meets.branch_false {g : A → Prop} (h : q.Meets x P n) (hg : ¬ g x) :
    (branch g p q).Meets x P (1 + n) := by
  obtain ⟨y, k, hr, hy, hk⟩ := h
  exact ⟨y, 1 + k, Or.inr ⟨hg, k, hr, rfl⟩, hy, by omega⟩

theorem Meets.first (h : p.Meets x P n) (c : C) :
    (p.first C).Meets (x, c) (fun y => P y.1 ∧ y.2 = c) n := by
  obtain ⟨y, k, hr, hy, hk⟩ := h
  exact ⟨(y, c), k, ⟨hr, rfl⟩, ⟨hy, rfl⟩, hk⟩

theorem Meets.second (h : p.Meets x P n) (c : C) :
    (p.second C).Meets (c, x) (fun y => P y.2 ∧ y.1 = c) n := by
  obtain ⟨y, k, hr, hy, hk⟩ := h
  exact ⟨(c, y), k, ⟨hr, rfl⟩, ⟨hy, rfl⟩, hk⟩

/-- Each successful iteration preserves the invariant and pays for its body
and guard test from the remaining credit. Reserve one more unit for the
final guard test. -/
theorem meets_loop {g : A → Prop} {body : Kernel A A} (I : A → Prop) (credit : A → Nat)
    (step : ∀ x, I x → g x →
      ∃ y k, body.run x y k ∧ I y ∧ 1 + k + credit y ≤ credit x)
    {x : A} (hx : I x) :
    (loop g body).Meets x (fun y => I y ∧ ¬ g y) (credit x + 1) := by
  suffices h : ∀ n x, credit x = n → I x →
      (loop g body).Meets x (fun y => I y ∧ ¬ g y) (n + 1) from
    h (credit x) x rfl hx
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn hx
    by_cases hg : g x
    · obtain ⟨y, k, hr, hy, hc⟩ := step x hx hg
      obtain ⟨z, j, ht, hz, hj⟩ := ih (credit y) (by omega) y rfl hy
      exact ⟨z, 1 + k + j, Repeat.step hg hr ht, hz, by omega⟩
    · exact ⟨x, 1, Repeat.stop hg, ⟨hx, hg⟩, by omega⟩

/-- A unit-work action with a decreasing natural-valued rank executes at
most twice the initial rank plus one units of work, including tests. -/
theorem meets_rank_loop {g : A → Prop} (f : A → A) (I : A → Prop) (rank : A → Nat)
    (step : ∀ x, I x → g x → I (f x) ∧ rank (f x) < rank x) {x : A} (hx : I x) :
    (loop g (act f)).Meets x (fun y => I y ∧ ¬ g y) (2 * rank x + 1) := by
  apply meets_loop I (fun x => 2 * rank x) _ hx
  intro x hi hg
  obtain ⟨hf, hr⟩ := step x hi hg
  exact ⟨f x, 1, ⟨rfl, rfl⟩, hf, by omega⟩

end Kernel
end Engine
