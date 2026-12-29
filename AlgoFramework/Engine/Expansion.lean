import Engine.KernelLaws

/-! A kernel expansion preserves input and output while allowing a
constant-factor increase in abstract work. -/

namespace Engine.Kernel

structure Expansion {A B : Type} (p q : Kernel A B) (factor : Nat) : Prop where
  run : ∀ x y k, p.run x y k → ∃ j, q.run x y j ∧ j ≤ factor * k

namespace Expansion

variable {A B : Type} {p q r : Kernel A B} {f g : Nat}

theorem ofEq (h : p = q) : Expansion p q 1 := by
  subst q
  exact ⟨fun _ _ k hr => ⟨k, hr, by simp⟩⟩

theorem refl (p : Kernel A B) : Expansion p p 1 :=
  ofEq rfl

theorem trans (h : Expansion p q f) (next : Expansion q r g) :
    Expansion p r (f * g) where
  run := by
    intro x y k hp
    obtain ⟨j, hq, hj⟩ := h.run x y k hp
    obtain ⟨i, hr, hi⟩ := next.run x y j hq
    refine ⟨i, hr, ?_⟩
    calc
      i ≤ g * j := hi
      _ ≤ g * (f * k) := Nat.mul_le_mul_left g hj
      _ = (f * g) * k := by rw [← Nat.mul_assoc, Nat.mul_comm g f]

theorem first (h : Expansion p q f) (C : Type) :
    Expansion (p.first C) (q.first C) f where
  run x y k r := by
    obtain ⟨j, run, le⟩ := h.run _ _ k r.1
    exact ⟨j, ⟨run,r.2⟩, le⟩

theorem second (h : Expansion p q f) (C : Type) :
    Expansion (p.second C) (q.second C) f where
  run x y k r := by
    obtain ⟨j, run, le⟩ := h.run _ _ k r.1
    exact ⟨j, ⟨run,r.2⟩, le⟩

theorem meets (h : Expansion p q f) {x : A} {P : B → Prop} {n : Nat}
    (s : p.Meets x P n) : q.Meets x P (f * n) := by
  obtain ⟨y, k, hp, hy, hk⟩ := s
  obtain ⟨j, hq, hj⟩ := h.run x y k hp
  exact ⟨y, j, hq, hy, Nat.le_trans hj (Nat.mul_le_mul_left f hk)⟩

theorem solves (h : Expansion p q f) {P : A → B → Prop} {budget : A → Nat}
    (s : p.Solves P budget) : q.Solves P (fun x => f * budget x) :=
  fun x => h.meets (s x)

end Expansion

theorem Solves.expand {A B : Type} {p q : Kernel A B} {f : Nat}
    {P : A → B → Prop} {budget : A → Nat} (s : p.Solves P budget)
    (h : Expansion p q f) : q.Solves P (fun x => f * budget x) :=
  h.solves s

end Engine.Kernel
