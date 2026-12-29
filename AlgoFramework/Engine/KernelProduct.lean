import Engine.KernelLaws

/-! Product lifting preserves each metered control constructor. The untouched
component is carried through the entire run, including every loop iteration. -/
namespace Engine.Kernel

variable {A B C : Type}

/-- A kernel is determined by its metered run relation. -/
theorem ext {p q : Kernel A B} (h : ∀ x y k, p.run x y k ↔ q.run x y k) : p = q := by
  cases p
  cases q
  congr 1
  funext x y k
  exact propext (h x y k)

theorem first_act (f : A → B) (C : Type) :
    (act f).first C = act (fun x : A × C => (f x.1, x.2)) := by
  apply ext
  intro x y k
  constructor
  · rintro ⟨⟨hf, hk⟩, hc⟩
    exact ⟨Prod.ext hf hc, hk⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨rfl, rfl⟩, rfl⟩

theorem second_act (f : A → B) (C : Type) :
    (act f).second C = act (fun x : C × A => (x.1, f x.2)) := by
  apply ext
  intro x y k
  constructor
  · rintro ⟨⟨hf, hk⟩, hc⟩
    exact ⟨Prod.ext hc hf, hk⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨rfl, rfl⟩, rfl⟩

theorem first_thenDo (p : Kernel A B) (q : Kernel B C) (D : Type) :
    (p.thenDo q).first D = (p.first D).thenDo (q.first D) := by
  apply ext
  intro x z k
  constructor
  · rintro ⟨⟨y, i, j, hp, hq, rfl⟩, hz⟩
    exact ⟨(y, x.2), i, j, ⟨hp, rfl⟩, ⟨hq, hz⟩, rfl⟩
  · rintro ⟨y, i, j, ⟨hp, hy⟩, ⟨hq, hz⟩, rfl⟩
    exact ⟨⟨y.1, i, j, hp, hq, rfl⟩, hz.trans hy⟩

theorem second_thenDo (p : Kernel A B) (q : Kernel B C) (D : Type) :
    (p.thenDo q).second D = (p.second D).thenDo (q.second D) := by
  apply ext
  intro x z k
  constructor
  · rintro ⟨⟨y, i, j, hp, hq, rfl⟩, hz⟩
    exact ⟨(x.1, y), i, j, ⟨hp, rfl⟩, ⟨hq, hz⟩, rfl⟩
  · rintro ⟨y, i, j, ⟨hp, hy⟩, ⟨hq, hz⟩, rfl⟩
    exact ⟨⟨y.2, i, j, hp, hq, rfl⟩, hz.trans hy⟩

theorem first_branch (g : A → Prop) (p q : Kernel A B) (C : Type) :
    (branch g p q).first C = branch (fun x : A × C => g x.1) (p.first C) (q.first C) := by
  apply ext
  intro x y k
  constructor
  · rintro ⟨h, hc⟩
    rcases h with ⟨hg, i, hp, rfl⟩ | ⟨hg, i, hq, rfl⟩
    · exact Or.inl ⟨hg, i, ⟨hp, hc⟩, rfl⟩
    · exact Or.inr ⟨hg, i, ⟨hq, hc⟩, rfl⟩
  · rintro (⟨hg, i, ⟨hp, hc⟩, rfl⟩ | ⟨hg, i, ⟨hq, hc⟩, rfl⟩)
    · exact ⟨Or.inl ⟨hg, i, hp, rfl⟩, hc⟩
    · exact ⟨Or.inr ⟨hg, i, hq, rfl⟩, hc⟩

theorem second_branch (g : A → Prop) (p q : Kernel A B) (C : Type) :
    (branch g p q).second C = branch (fun x : C × A => g x.2) (p.second C) (q.second C) := by
  apply ext
  intro x y k
  constructor
  · rintro ⟨h, hc⟩
    rcases h with ⟨hg, i, hp, rfl⟩ | ⟨hg, i, hq, rfl⟩
    · exact Or.inl ⟨hg, i, ⟨hp, hc⟩, rfl⟩
    · exact Or.inr ⟨hg, i, ⟨hq, hc⟩, rfl⟩
  · rintro (⟨hg, i, ⟨hp, hc⟩, rfl⟩ | ⟨hg, i, ⟨hq, hc⟩, rfl⟩)
    · exact ⟨Or.inl ⟨hg, i, hp, rfl⟩, hc⟩
    · exact ⟨Or.inr ⟨hg, i, hq, rfl⟩, hc⟩

namespace Repeat
variable {g : A → Prop} {p : Kernel A A}

theorem first {x y : A} {k : Nat} (h : Repeat g p x y k) (c : C) :
    Repeat (fun v : A × C => g v.1) (p.first C) (x, c) (y, c) k := by
  induction h with
  | stop hg => exact Repeat.stop hg
  | @step x y z i j hg hb _ ih => exact Repeat.step (y := (y, c)) hg ⟨hb, rfl⟩ ih

theorem of_first {x y : A × C} {k : Nat}
    (h : Repeat (fun v : A × C => g v.1) (p.first C) x y k) :
    Repeat g p x.1 y.1 k ∧ y.2 = x.2 := by
  induction h with
  | stop hg => exact ⟨Repeat.stop hg, rfl⟩
  | step hg hb _ ih => exact ⟨Repeat.step hg hb.1 ih.1, ih.2.trans hb.2⟩

theorem second {x y : A} {k : Nat} (h : Repeat g p x y k) (c : C) :
    Repeat (fun v : C × A => g v.2) (p.second C) (c, x) (c, y) k := by
  induction h with
  | stop hg => exact Repeat.stop hg
  | @step x y z i j hg hb _ ih => exact Repeat.step (y := (c, y)) hg ⟨hb, rfl⟩ ih

theorem of_second {x y : C × A} {k : Nat}
    (h : Repeat (fun v : C × A => g v.2) (p.second C) x y k) :
    Repeat g p x.2 y.2 k ∧ y.1 = x.1 := by
  induction h with
  | stop hg => exact ⟨Repeat.stop hg, rfl⟩
  | step hg hb _ ih => exact ⟨Repeat.step hg hb.1 ih.1, ih.2.trans hb.2⟩

end Repeat

theorem first_loop (g : A → Prop) (p : Kernel A A) (C : Type) :
    (loop g p).first C = loop (fun x : A × C => g x.1) (p.first C) := by
  apply ext
  rintro ⟨x, c⟩ ⟨y, d⟩ k
  change (Repeat g p x y k ∧ d = c) ↔ Repeat _ _ (x, c) (y, d) k
  constructor
  · rintro ⟨h, rfl⟩
    exact h.first _
  · exact Repeat.of_first

theorem second_loop (g : A → Prop) (p : Kernel A A) (C : Type) :
    (loop g p).second C = loop (fun x : C × A => g x.2) (p.second C) := by
  apply ext
  rintro ⟨c, x⟩ ⟨d, y⟩ k
  change (Repeat g p x y k ∧ d = c) ↔ Repeat _ _ (c, x) (d, y) k
  constructor
  · rintro ⟨h, rfl⟩
    exact h.second _
  · exact Repeat.of_second

end Engine.Kernel
