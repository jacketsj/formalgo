import Engine.Promise
import Engine.RecursivePlan

/-! Count a secondary resource along the same runs as a kernel's work
meter. Tally constructors retain the intermediate results and charges
of each constituent run. -/

namespace Engine.Kernel

/-- A secondary resource trace covering every kernel run. Each unit
of kernel work permits at most `c` units of the secondary resource. -/
structure Tally {A B : Type} (p : Kernel A B) (c : Nat) where
  trace : A → B → Nat → Nat → Prop
  sound : ∀ {x y k r}, trace x y k r → p.run x y k ∧ r ≤ c * k
  realize : ∀ {x y k}, p.run x y k → ∃ r, trace x y k r

namespace Tally
variable {A B C : Type} {p : Kernel A B} {q : Kernel B C} {c : Nat}

/-- Forgetting the secondary count recovers exactly the original runs. -/
theorem run_iff (t : Tally p c) {x : A} {y : B} {k : Nat} :
    p.run x y k ↔ ∃ r, t.trace x y k r :=
  ⟨t.realize, fun ⟨_, ht⟩ => (t.sound ht).1⟩

/-- Retain a run without attributing secondary charges to it. -/
def ignore (p : Kernel A B) (c : Nat) : Tally p c where
  trace x y k r := p.run x y k ∧ r = 0
  sound := by rintro _ _ _ _ ⟨hr, rfl⟩; exact ⟨hr, Nat.zero_le _⟩
  realize hr := ⟨0, hr, rfl⟩

/-- Assign a charge to a unit-work action. -/
def action (f : A → B) (charge : A → Nat) (bound : ∀ x, charge x ≤ c) :
    Tally (act f) c where
  trace x y k r := y = f x ∧ k = 1 ∧ r = charge x
  sound := by
    rintro x y k r ⟨rfl, rfl, rfl⟩
    exact ⟨⟨rfl, rfl⟩, by simpa using bound x⟩
  realize := by rintro x _ _ ⟨rfl, rfl⟩; exact ⟨charge x, rfl, rfl, rfl⟩

/-- Relax the permitted charge per unit of work without changing traces. -/
def weaken (h : Tally p c) {d : Nat} (le : c ≤ d) : Tally p d where
  trace := h.trace
  sound hr := ⟨(h.sound hr).1, (h.sound hr).2.trans (Nat.mul_le_mul_right _ le)⟩
  realize := h.realize

/-- Sum the charges of sequentially composed runs. -/
def thenDo (h : Tally p c) (next : Tally q c) : Tally (p.thenDo q) c where
  trace x z k r := ∃ y i j a b, h.trace x y i a ∧ next.trace y z j b ∧
    k = i + j ∧ r = a + b
  sound := by
    rintro x z _ _ ⟨y, i, j, a, b, hp, hq, rfl, rfl⟩
    obtain ⟨hr, hb⟩ := h.sound hp
    obtain ⟨hs, hd⟩ := next.sound hq
    exact ⟨⟨y, i, j, hr, hs, rfl⟩, by rw [Nat.mul_add]; omega⟩
  realize := by
    rintro x z _ ⟨y, i, j, hp, hq, rfl⟩
    obtain ⟨a, ha⟩ := h.realize hp
    obtain ⟨b, hb⟩ := next.realize hq
    exact ⟨a + b, y, i, j, a, b, ha, hb, rfl, rfl⟩

def first (h : Tally p c) (C : Type) : Tally (p.first C) c where
  trace x y k r := h.trace x.1 y.1 k r ∧ y.2 = x.2
  sound hr := ⟨⟨(h.sound hr.1).1, hr.2⟩, (h.sound hr.1).2⟩
  realize hr := by
    obtain ⟨r, ht⟩ := h.realize hr.1
    exact ⟨r, ht, hr.2⟩

def second (h : Tally p c) (C : Type) : Tally (p.second C) c where
  trace x y k r := h.trace x.2 y.2 k r ∧ y.1 = x.1
  sound hr := ⟨⟨(h.sound hr.1).1, hr.2⟩, (h.sound hr.1).2⟩
  realize hr := by
    obtain ⟨r, ht⟩ := h.realize hr.1
    exact ⟨r, ht, hr.2⟩

/-- Charge the guard once, followed by the charge of the chosen branch. -/
def branchWith {other : Kernel A B} (h : Tally p c) (next : Tally other c)
    (g : A → Prop) (test : A → Nat) (bound : ∀ x, test x ≤ c) :
    Tally (Kernel.branch g p other) c where
  trace x y k r :=
    (g x ∧ ∃ i a, h.trace x y i a ∧ k = 1 + i ∧ r = test x + a) ∨
    (¬ g x ∧ ∃ i a, next.trace x y i a ∧ k = 1 + i ∧ r = test x + a)
  sound := by
    rintro x y _ _ (⟨hg, i, a, hr, rfl, rfl⟩ | ⟨hg, i, a, hr, rfl, rfl⟩)
    · obtain ⟨hp, ha⟩ := h.sound hr
      exact ⟨Or.inl ⟨hg, i, hp, rfl⟩, by
        simpa only [Nat.mul_add, Nat.mul_one] using Nat.add_le_add (bound x) ha⟩
    · obtain ⟨hp, ha⟩ := next.sound hr
      exact ⟨Or.inr ⟨hg, i, hp, rfl⟩, by
        simpa only [Nat.mul_add, Nat.mul_one] using Nat.add_le_add (bound x) ha⟩
  realize := by
    rintro x y _ (⟨hg, i, hr, rfl⟩ | ⟨hg, i, hr, rfl⟩)
    · obtain ⟨a, ha⟩ := h.realize hr
      exact ⟨test x + a, Or.inl ⟨hg, i, a, ha, rfl, rfl⟩⟩
    · obtain ⟨a, ha⟩ := next.realize hr
      exact ⟨test x + a, Or.inr ⟨hg, i, a, ha, rfl, rfl⟩⟩

/-- Count just the charges of the selected branch. -/
def branch {other : Kernel A B} (h : Tally p c) (next : Tally other c) (g : A → Prop) :
    Tally (Kernel.branch g p other) c :=
  h.branchWith next g (fun _ => 0) (fun _ => Nat.zero_le _)

/-- A loop trace charges every guard test, including the final
failed test, and sums the charges of the actual body runs. -/
inductive RepeatTrace {body : Kernel A A} (h : Tally body c) (g : A → Prop)
    (test : A → Nat) : A → A → Nat → Nat → Prop
  | stop {x : A} (hg : ¬ g x) : RepeatTrace h g test x x 1 (test x)
  | step {x y z : A} {i j a b : Nat} (hg : g x) (head : h.trace x y i a)
      (tail : RepeatTrace h g test y z j b) :
      RepeatTrace h g test x z (1 + i + j) (test x + a + b)

/-- Annotate a loop with charges for its tests and body. -/
def loopWith {body : Kernel A A} (h : Tally body c) (g : A → Prop)
    (test : A → Nat) (bound : ∀ x, test x ≤ c) : Tally (Kernel.loop g body) c where
  trace := RepeatTrace h g test
  sound := by
    intro x z k r ht
    induction ht with
    | stop hg =>
      exact ⟨Repeat.stop hg, by simpa using bound _⟩
    | @step x _ _ _ _ _ _ hg head _ ih =>
      obtain ⟨hr, ha⟩ := h.sound head
      obtain ⟨hs, hb⟩ := ih
      exact ⟨Repeat.step hg hr hs, by
        simpa only [Nat.mul_add, Nat.mul_one] using
          Nat.add_le_add (Nat.add_le_add (bound x) ha) hb⟩
  realize := by
    intro x z k hr
    change Repeat g body x z k at hr
    induction hr with
    | stop hg => exact ⟨test _, .stop hg⟩
    | step hg head _ ih =>
      obtain ⟨a, ha⟩ := h.realize head
      obtain ⟨b, hb⟩ := ih
      exact ⟨test _ + a + b, .step hg ha hb⟩

/-- Count just the body charges in a loop. -/
def loop {body : Kernel A A} (h : Tally body c) (g : A → Prop) :
    Tally (Kernel.loop g body) c :=
  h.loopWith g (fun _ => 0) (fun _ => Nat.zero_le _)

/-- The bounded correctness run also has a trace within the scaled
resource budget. The input, output and work of the run are retained. -/
theorem meets (t : Tally p c) {x : A} {post : B → Prop} {budget : Nat}
    (h : p.Meets x post budget) :
    ∃ y k r, t.trace x y k r ∧ post y ∧ k ≤ budget ∧ r ≤ c * budget := by
  obtain ⟨y, k, hr, hy, hk⟩ := h
  obtain ⟨r, ht⟩ := t.realize hr
  exact ⟨y, k, r, ht, hy, hk, (t.sound ht).2.trans (Nat.mul_le_mul_left c hk)⟩

theorem runsIn (t : Tally p c) {goal : A → B → Prop} {time : A → Nat}
    (h : p.RunsIn goal time) :
    ∃ K : Nat, ∀ x, ∃ y k r, t.trace x y k r ∧ goal x y ∧
      k ≤ K * (time x + 1) ∧ r ≤ c * (K * (time x + 1)) := by
  obtain ⟨K, hk⟩ := h
  exact ⟨K, fun x => t.meets (hk x)⟩

theorem runsFor (t : Tally p c) {valid : A → Prop} {goal : A → B → Prop} {time : A → Nat}
    (h : p.RunsFor valid goal time) :
    ∃ K : Nat, ∀ x, valid x → ∃ y k r, t.trace x y k r ∧ goal x y ∧
      k ≤ K * (time x + 1) ∧ r ≤ c * (K * (time x + 1)) := by
  obtain ⟨K, hk⟩ := h
  exact ⟨K, fun x hx => t.meets (hk x x ⟨rfl, hx⟩)⟩

end Tally
end Engine.Kernel

namespace Engine.Recursion
open Kernel

variable {A F B : Type} [Inhabited F] {c : Nat}

/-- Attribute charges to the descent, base conversion and resumption
actions of a recursion using an existing frame stack. The descent
charge may count both the child computation and the saved frame. -/
def tally (r : Recursion A F B) (descend base : A → Nat) (combine : F → B → Nat)
    (hd : ∀ a, descend a ≤ c) (hb : ∀ a, base a ≤ c)
    (hc : ∀ f b, combine f b ≤ c) : Tally r.planWithFrames c :=
  ((Tally.action (fun s : A × List F => (r.child s.1, r.save s.1 :: s.2))
    (fun s => descend s.1) (fun s => hd s.1)).loop (fun s => ¬ r.done s.1)).thenDo
    ((Tally.action (fun s : A × List F => (r.base s.1, s.2))
      (fun s => base s.1) (fun s => hb s.1)).thenDo
      ((Tally.action (fun s : B × List F => (r.combine (s.2.headD default) s.1, s.2.tail))
        (fun s => combine (s.2.headD default) s.1)
        (fun s => hc (s.2.headD default) s.1)).loop (fun s => s.2 ≠ [])))

end Engine.Recursion
