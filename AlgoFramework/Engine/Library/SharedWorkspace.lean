import Engine.Library.StoredAdapter

/-! Sequential and conditional composition can share a workspace when
the routines agree on its type and initial state. -/

namespace Engine.Routine

variable {X Y Z : Type}

/-- Run a routine in an equal scratch type. -/
def sharedRun (q : Routine X Y) {S : Type} (e : q.Scratch = S) (H : Type) :
    Kernel ((X × H) × S) ((Y × H) × S) :=
  e ▸ q.run H

/-- Execute two routines in sequence using the first routine's scratch. -/
def chain (p : Routine X Y) (q : Routine Y Z) (e : q.Scratch = p.Scratch) :
    Routine X Z where
  Scratch := p.Scratch
  start := p.start
  run H := (p.run H).thenDo (q.sharedRun e H)

/-- Execute either branch with a single shared scratch. -/
def choose (g : X → Prop) (p q : Routine X Y) (e : q.Scratch = p.Scratch) :
    Routine X Y where
  Scratch := p.Scratch
  start := p.start
  run H := Kernel.branch (fun z => g z.1.1) (p.run H) (q.sharedRun e H)

variable {p q : Routine X Y} {x : X} {P : Y → Prop} {n m : Nat}

/-- A routine's correctness is transported along the scratch equality. -/
theorem Meets.sharedRun {S H : Type} {e : q.Scratch = S} {seed : S}
    (h : q.Meets x P n) (initial : cast e q.start = seed) (data : H) :
    (q.sharedRun e H).Meets ((x, data), seed)
      (fun z => P z.1.1 ∧ z.1.2 = data ∧ z.2 = seed) n := by
  cases e
  have eq : q.start = seed := initial
  subst seed
  exact h data

theorem Meets.chain {r : Routine Y Z} {R : Z → Prop}
    (h : p.Meets x P n) (e : r.Scratch = p.Scratch)
    (initial : cast e r.start = p.start)
    (next : ∀ y, P y → r.Meets y R m) :
    (p.chain r e).Meets x R (n + m) := by
  intro H data
  exact (h data).thenDo (r := r.sharedRun e H) (fun z hz => by
    rcases z with ⟨⟨y, d⟩, seed⟩
    obtain ⟨hy, hd, hs⟩ := hz
    change d = data at hd
    change seed = p.start at hs
    subst d
    subst seed
    exact (next y hy).sharedRun initial data)

theorem Meets.choose_true {g : X → Prop} (h : p.Meets x P n)
    (e : q.Scratch = p.Scratch) (hg : g x) :
    (choose g p q e).Meets x P (n + 1) := by
  intro H data
  rw [Nat.add_comm n 1]
  exact (h data).branch_true (q := q.sharedRun e H) (g := fun z => g z.1.1) hg

theorem Meets.choose_false {g : X → Prop} (h : q.Meets x P n)
    (e : q.Scratch = p.Scratch) (initial : cast e q.start = p.start) (hg : ¬ g x) :
    (choose g p q e).Meets x P (n + 1) := by
  intro H data
  rw [Nat.add_comm n 1]
  exact (h.sharedRun initial data).branch_false (p := p.run H) (g := fun z => g z.1.1) hg

end Engine.Routine

namespace Engine.Stored.Program

open BinaryStore

variable {α A B C X Y Z : Type} {s : Stored α A X} {t : Stored α B Y} {u : Stored α C Z}
  {f : A → Charged B}

/-- Sequence two stored procedures with common workspace. -/
def chain {g : B → Charged C} (p : Program s t f) (q : Program t u g)
    (e : q.code.Scratch = p.code.Scratch) (initial : cast e q.code.start = p.code.start) :
    Program s u (fun a => (f a).thenDo g) where
  code := p.code.chain q.code e
  factor := p.factor + q.factor
  ok := by
    intro x a h
    have run := (p.ok h).chain (r := q.code) e initial
      (R := fun z => StateRep u z (g (f a).value).value ∧ ∃ rest, z.1 = x.1 ++ rest)
      (m := q.factor * ((g (f a).value).cost + 1)) (by
        rintro y ⟨hy, left, ext⟩
        refine (q.ok hy).weaken ?_ le_rfl
        rintro z ⟨hz, right, ext'⟩
        exact ⟨hz, left ++ right, by rw [ext', ext, List.append_assoc]⟩)
    refine run.weaken (fun _ hz => hz) ?_
    simp only [Charged.thenDo_cost, Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega

/-- Branch between stored procedures that share workspace. -/
def choose {g : A → Bool} {k : A → Charged B} (test : Read s (plain α Bool) g)
    (p : Program s t f) (q : Program s t k)
    (e : q.code.Scratch = p.code.Scratch) (initial : cast e q.code.start = p.code.start) :
    Program s t (fun a => if g a then f a else k a) where
  code := Routine.choose (fun x => test.run x.1 x.2 = true) p.code q.code e
  factor := max p.factor q.factor + 1
  ok := by
    intro x a h
    have eq : test.run x.1 x.2 = g a := test.ok h.1 h.2
    split
    · rename_i pos
      refine ((p.ok h).choose_true e
        (g := fun x => test.run x.1 x.2 = true) (eq.trans pos)).weaken (fun _ hy => hy) ?_
      have := Nat.mul_le_mul_right ((f a).cost + 1) (Nat.le_max_left p.factor q.factor)
      rw [Nat.add_mul]
      omega
    · rename_i neg
      refine ((q.ok h).choose_false e initial
        (g := fun x => test.run x.1 x.2 = true) (fun h => neg (eq.symm.trans h))).weaken
          (fun _ hy => hy) ?_
      have := Nat.mul_le_mul_right ((k a).cost + 1) (Nat.le_max_right p.factor q.factor)
      rw [Nat.add_mul]
      omega

end Engine.Stored.Program
