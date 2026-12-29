import Engine.Library.StoredListCase
import Engine.Library.StoredProgram

namespace Engine.Stored.Program

open BinaryStore

variable {α A B V X Y Z W : Type} {s : Stored α A X} {t : Stored α B Y}
  {v : Stored α V Z}

/-- Select one branch. The nonempty case derives a represented argument
from the same backing store without allocating any rows. -/
private def caseBy {u : Stored α W Z} {n : A → Charged B} {g : W → Charged B}
    (test : Store α × X → Prop) (arg : Store α × X → Z)
    (nilCase : Program s t n) (consCase : Program u t g) (source : A → Charged B)
    (split : ∀ x a, StateRep s x a →
      (test x ∧ source a = n a) ∨
      (¬ test x ∧ ∃ b, StateRep u (x.1, arg x) b ∧ source a = g b)) :
    Program s t source := by
  let prepareArg (x : Store α × X) : Store α × Z := (x.1, arg x)
  let nonempty := (Routine.act prepareArg).thenDo consCase.code
  refine { code := Routine.branch test nilCase.code nonempty
           factor := max nilCase.factor consCase.factor + 8
           ok := ?_ }
  intro x a hs
  rcases split x a hs with ⟨he, eq⟩ | ⟨he, b, hb, eq⟩
  · rw [eq]
    have run := Routine.Meets.branch_true (q := nonempty) (g := test) (nilCase.ok hs) he
    refine Routine.Meets.weaken run (fun _ hy => hy) ?_
    have hle := Nat.mul_le_mul_right ((n a).cost + 1)
      (Nat.le_max_left nilCase.factor consCase.factor)
    rw [Nat.add_mul]
    omega
  · rw [eq]
    have prep := Routine.meets_act prepareArg (x := x)
      (P := fun y => y = prepareArg x) rfl
    have work : nonempty.Meets x
        (fun y => StateRep t y (g b).value ∧ ∃ rest, y.1 = x.1 ++ rest)
        (1 + consCase.factor * ((g b).cost + 1) + 4) :=
      Routine.Meets.thenDo prep (by rintro _ rfl; exact consCase.ok hb)
    have run := Routine.Meets.branch_false (p := nilCase.code) (g := test) work he
    refine Routine.Meets.weaken run (fun _ hy => hy) ?_
    have hle := Nat.mul_le_mul_right ((g b).cost + 1)
      (Nat.le_max_right nilCase.factor consCase.factor)
    rw [Nat.add_mul]
    omega

variable [Inhabited α]

/-- Run the empty or nonempty list procedure, preserving the original
argument and supplying the stored head and tail only in the latter case. -/
def listCase {h : Head v} {f : A → List V} {n : A → Charged B}
    {g : A × V × List V → Charged B}
    (scrut : Read s (spine h) f) (nilCase : Program s t n)
    (consCase : Program (s.prod (v.prod (spine h))) t g)
    (source : A → List V → Charged B) (hn : ∀ a, source a [] = n a)
    (hg : ∀ a b bs, source a (b :: bs) = g (a, b, bs)) :
    Program s t (fun a => source a (f a)) :=
  caseBy (fun x => scrut.run x.1 x.2 = 0)
    (fun x => (x.2, h.split x.1 (scrut.run x.1 x.2))) nilCase consCase
    (fun a => source a (f a)) (by
      intro x a hx
      have hr := scrut.ok hx.1 hx.2
      cases e : f a with
      | nil =>
        rw [e] at hr
        exact Or.inl ⟨Rep.nil_iff.mp hr, hn a⟩
      | cons b bs =>
        rw [e] at hr
        obtain ⟨hp, next⟩ := h.split_ok hx.1 hr
        exact Or.inr ⟨hp, (a, b, bs), ⟨hx.1, hx.2, next⟩, hg a b bs⟩)

/-- The corresponding elimination rule for persistent binary trees. -/
def treeCase {f : A → BinaryTree α} {n : A → Charged B}
    {g : A × (α × BinaryTree α × BinaryTree α) → Charged B}
    (scrut : Read s (tree α) f) (nilCase : Program s t n)
    (nodeCase : Program (s.prod ((plain α α).prod ((tree α).prod (tree α)))) t g)
    (source : A → BinaryTree α → Charged B) (hn : ∀ a, source a .nil = n a)
    (hg : ∀ a b l r, source a (.node b l r) = g (a, b, l, r)) :
    Program s t (fun a => source a (f a)) :=
  caseBy (fun x => scrut.run x.1 x.2 = 0)
    (fun x => (x.2, inspect x.1 (scrut.run x.1 x.2))) nilCase nodeCase
    (fun a => source a (f a)) (by
      intro x a hx
      have hr := scrut.ok hx.1 hx.2
      cases e : f a with
      | nil =>
        rw [e] at hr
        exact Or.inl ⟨Rep.nil_iff.mp hr, hn a⟩
      | node b l r =>
        rw [e] at hr
        have hp : scrut.run x.1 x.2 ≠ 0 := by
          intro hz
          rw [hz] at hr
          cases hr.2
        obtain ⟨eq, hl, hh⟩ := Rep.inspect hx.1 hr
        exact Or.inr
          ⟨hp, (a, b, l, r), ⟨hx.1, hx.2, eq, hl, hh⟩, hg a b l r⟩)

end Engine.Stored.Program
