import Engine.Alignment

/-! A lexical scope retains the leading output components and discards
private arrays in the trailing component. This permits several scratch
allocations to share the lifetime of a single arena. -/

namespace Engine.Kernel

/-- Return the public output of a computation with private workspace. -/
def scope {A B C : Type} (q : Kernel A (B × C)) : Kernel A B where
  run x y k := ∃ extra j, q.run x (y, extra) j ∧ k = j + 1

instance Charged.scope {A B C : Type} (q : Kernel A (B × C)) : Charged (scope q) where
  positive h := by obtain ⟨_, _, _, rfl⟩ := h; omega

/-- A projection may discard private workspace at a cost of one extra
abstract step. A charged source absorbs this as a constant-factor cost. -/
theorem Projection.scope {A B C X Y : Type} {read : X → A} (out : Y → B)
    {p : Kernel A B} [Charged p] {q : Kernel X (Y × C)} {c : Nat}
    (h : Projection read (fun y => out y.1) p q c) :
    Projection read out p (Kernel.scope q) (c + 1) where
  run := by
    intro x y k hp
    obtain ⟨⟨z, extra⟩, j, hq, hz, hj⟩ := h.run hp
    have hpos := Charged.positive hp
    refine ⟨z, j + 1, ⟨extra, j, hq, rfl⟩, hz, ?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega

end Engine.Kernel
