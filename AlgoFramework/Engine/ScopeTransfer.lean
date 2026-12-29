import Engine.Scope
import Engine.ExpansionControl
import Engine.Recode
import Engine.Refinement

/-! Representation changes and work expansions commute with discarding
a trailing private workspace. -/

namespace Engine.Kernel

variable {A B C X Y Z : Type}

/-- Both scopes pay the same additional unit to discard the workspace. -/
theorem Expansion.scope {p q : Kernel A (B × C)} {c : Nat} (h : Expansion p q c) :
    Expansion p.scope q.scope (max 1 c) where
  run := by
    rintro x y _ ⟨extra, k, hr, rfl⟩
    obtain ⟨j, hs, hj⟩ := h.run x (y, extra) k hr
    have bound := Nat.le_trans hj (Nat.mul_le_mul_right k (Nat.le_max_right 1 c))
    have one : 1 ≤ max 1 c := Nat.le_max_left _ _
    exact ⟨j + 1, ⟨extra, j, hs, rfl⟩, by rw [Nat.mul_add, Nat.mul_one]; omega⟩

/-- Forget the recoded workspace while retaining the recoded output. -/
theorem Recode.scope (out : B → Y) (tmp : C → Z) {v : A → X}
    {p : Kernel A (B × C)} {q : Kernel X (Y × Z)}
    (h : Recode v (fun z => (out z.1, tmp z.2)) p q) :
    Recode v out p.scope q.scope where
  run := by
    rintro x y _ ⟨extra, k, hr, rfl⟩
    exact ⟨tmp extra, k, h.run hr, rfl⟩

/-- Scope movement can forget any output relation on the workspace,
provided it entails the desired relation on the retained values. -/
theorem Refinement.scopeWith (out : Y → B → Prop) {v : X → A → Prop}
    {joint : (Y × Z) → (B × C) → Prop}
    {p : Kernel A (B × C)} {q : Kernel X (Y × Z)} {c : Nat}
    (h : Refinement v joint p q c) (forget : ∀ y b, joint y b → out y.1 b.1) :
    Refinement v out p.scope q.scope (max 1 c) where
  run := by
    rintro x a b _ hv ⟨extra, k, hp, rfl⟩
    obtain ⟨⟨y, tmp⟩, j, hq, hy, hj⟩ := h.run hv hp
    have bound := Nat.le_trans hj (Nat.mul_le_mul_right k (Nat.le_max_right 1 c))
    have one : 1 ≤ max 1 c := Nat.le_max_left _ _
    exact ⟨y, j + 1, ⟨tmp, j, hq, rfl⟩, forget _ _ hy,
      by rw [Nat.mul_add, Nat.mul_one]; omega⟩

/-- In particular, discard the trailing component's representation
relation in a product refinement. -/
theorem Refinement.scope (out : Y → B → Prop) (tmp : Z → C → Prop) {v : X → A → Prop}
    {p : Kernel A (B × C)} {q : Kernel X (Y × Z)} {c : Nat}
    (h : Refinement v (fun y b => out y.1 b.1 ∧ tmp y.2 b.2) p q c) :
    Refinement v out p.scope q.scope (max 1 c) :=
  h.scopeWith out (fun _ _ hy => hy.1)

end Engine.Kernel
