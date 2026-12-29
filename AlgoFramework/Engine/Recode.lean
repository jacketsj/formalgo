import Engine.Workspace

/-! Representation views translate kernel runs without changing their work.
Each compositional operation transports its component runs through the
corresponding views. -/
namespace Engine.Kernel
variable {A B C X Y Z : Type}

structure Recode (input : A → X) (output : B → Y) (p : Kernel A B) (q : Kernel X Y) : Prop where
  run : ∀ {x y k}, p.run x y k → q.run (input x) (output y) k

namespace Recode
variable {input : A → X} {output : B → Y} {p : Kernel A B} {q : Kernel X Y}

theorem refl (p : Kernel A B) : Recode id id p p := ⟨fun h => h⟩

theorem action (input : A → X) (output : B → Y) (f : A → B) (g : X → Y)
    (eq : ∀ x, g (input x) = output (f x)) : Recode input output (act f) (act g) := by
  constructor
  intro x y k h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨(eq x).symm, rfl⟩

theorem trans {D E : Type} {input' : X → D} {output' : Y → E} {r : Kernel D E}
    (h : Recode input output p q) (j : Recode input' output' q r) :
    Recode (input' ∘ input) (output' ∘ output) p r :=
  ⟨fun hr => j.run (h.run hr)⟩

theorem thenDo {out : C → Z} {r : Kernel B C} {s : Kernel Y Z}
    (h : Recode input output p q) (j : Recode output out r s) :
    Recode input out (p.thenDo r) (q.thenDo s) := by
  constructor
  intro x z k hr
  obtain ⟨y, i, j', hp, hh, rfl⟩ := hr
  exact ⟨output y, i, j', h.run hp, j.run hh, rfl⟩

theorem branch (g : A → Prop) (test : X → Prop) (eq : ∀ x, test (input x) ↔ g x)
    {r : Kernel A B} {s : Kernel X Y} (h : Recode input output p q) (j : Recode input output r s) :
    Recode input output (Kernel.branch g p r) (Kernel.branch test q s) := by
  constructor
  intro x y k hr
  rcases hr with ⟨hg, i, hp, rfl⟩ | ⟨hg, i, hq, rfl⟩
  · exact Or.inl ⟨(eq x).mpr hg, i, h.run hp, rfl⟩
  · exact Or.inr ⟨fun ht => hg ((eq x).mp ht), i, j.run hq, rfl⟩

theorem loop {body : Kernel A A} {target : Kernel X X}
    (g : A → Prop) (test : X → Prop) (eq : ∀ x, test (input x) ↔ g x)
    (h : Recode input input body target) :
    Recode input input (Kernel.loop g body) (Kernel.loop test target) := by
  constructor
  intro x y k hr
  change Repeat g body x y k at hr
  induction hr with
  | stop hf => exact .stop (fun ht => hf ((eq _).mp ht))
  | step hg hb _ ih => exact .step ((eq _).mpr hg) (h.run hb) ih

theorem first (h : Recode input output p q) (view : C → Z) :
    Recode (fun x => (input x.1, view x.2)) (fun y => (output y.1, view y.2))
      (p.first C) (q.first Z) := by
  constructor
  intro x y k hr
  exact ⟨h.run hr.1, congrArg view hr.2⟩

theorem second (h : Recode input output p q) (view : C → Z) :
    Recode (fun x => (view x.1, input x.2)) (fun y => (view y.1, output y.2))
      (p.second C) (q.second Z) := by
  constructor
  intro x y k hr
  exact ⟨h.run hr.1, congrArg view hr.2⟩

/-- Scoped arrays retain their contents through a change of the other
components. Initialization must agree with the chosen input view. -/
theorem localArray {len init : A → Nat} {len' init' : X → Nat}
    {body : Kernel (A × List Nat) (B × List Nat)} {target : Kernel (X × List Nat) (Y × List Nat)}
    (h : Recode (fun x => (input x.1, x.2)) (fun y => (output y.1, y.2)) body target)
    (lenEq : ∀ x, len' (input x) = len x) (initEq : ∀ x, init' (input x) = init x) :
    Recode input output (Kernel.localArray len init body)
      (Kernel.localArray len' init' target) := by
  constructor
  intro x y k hr
  obtain ⟨ys, i, hb, rfl⟩ := hr
  refine ⟨ys, i, ?_, ?_⟩
  · rw [lenEq, initEq]
    exact h.run hb
  · rw [lenEq]

theorem meets (h : Recode input output p q) {x : A} {P : B → Prop} {Q : Y → Prop} {n : Nat}
    (source : p.Meets x P n) (post : ∀ y, P y → Q (output y)) : q.Meets (input x) Q n := by
  obtain ⟨y, k, hr, hy, hk⟩ := source
  exact ⟨output y, k, h.run hr, post y hy, hk⟩

/-- A right inverse makes the source's total specification applicable to
every input of the recoded kernel. -/
theorem solves (h : Recode input output p q) {P : A → B → Prop} {Q : X → Y → Prop}
    {budget : A → Nat} (source : p.Solves P budget) (inverse : X → A)
    (right : ∀ x, input (inverse x) = x) (post : ∀ x y, P x y → Q (input x) (output y)) :
    q.Solves Q (fun x => budget (inverse x)) := by
  intro x
  have hr := h.meets (source (inverse x)) (post (inverse x))
  simpa only [right x] using hr

/-- An output view alone requires no inverse or change to the budget. -/
theorem solves_id {q : Kernel A Y} {P : A → B → Prop} {Q : A → Y → Prop} {budget : A → Nat}
    (h : Recode id output p q) (source : p.Solves P budget)
    (post : ∀ x y, P x y → Q x (output y)) : q.Solves Q budget :=
  fun x => h.meets (source x) (post x)

end Recode
end Engine.Kernel
