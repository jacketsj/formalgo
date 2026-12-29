import Engine.AccessModel

/-! Equations for local state proofs. -/
namespace Engine.Access

def cell (a : Array ℕ) (j : ℕ) := a[j]?.getD 0

@[simp] theorem cell_empty (n i : ℕ) : cell (Array.replicate n 0) i = 0 := by
  by_cases h : i < n <;> simp [cell, h]

theorem cell_write (a : Array ℕ) (i x j : ℕ) :
    cell (a.setIfInBounds i x) j = if i < a.size ∧ j = i then x else cell a j := by
  by_cases hi : i < a.size
  · by_cases h : j = i
    · subst j; simp [cell, Array.setIfInBounds, hi]
    · simp [cell, Array.setIfInBounds, hi, h, Ne.symm h]
  · simp [Array.setIfInBounds, hi]

theorem read_bind {α : Type} (a : Array ℕ) (i : ℕ) (k : ℕ → Txn α) :
    ((read i >>= k).run a) = (k (cell a i)).run a := rfl

theorem write_bind {α : Type} (a : Array ℕ) (i x : ℕ) (k : Unit → Txn α) :
    ((write i x >>= k).run a) = (k ()).run (a.setIfInBounds i x) := rfl

theorem read_end (a : Array ℕ) (i : ℕ) :
    (read i).run a = (cell a i, a) := rfl

theorem pure_end (a : Array ℕ) (x : ℕ) :
    (pure x : Txn ℕ).run a = (x, a) := rfl

end Engine.Access

macro "access_step" "[" ds:ident,+ "]" : tactic =>
  `(tactic| (
    unfold $ds*
    simp only [Engine.Access.read_bind, Engine.Access.write_bind, Engine.Access.read_end,
      Engine.Access.pure_end, Engine.Access.cell_write, Engine.Access.cell_empty,
      Array.size_setIfInBounds, Array.size_replicate]))
