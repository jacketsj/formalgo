import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Order.Monoid.Defs

/-! Finite covers force collisions in sequences, and a cover by bounded
distance from finitely many centers yields a close pair. -/

namespace Engine.Collision

/-- A sequence covered by finitely many classes has two entries in the
same class within its first cardinality-plus-one entries. -/
theorem repeated {A J : Type*} [Fintype J] (xs : Nat → A) (belongs : A → J → Prop)
    (cover : ∀ x, ∃ j, belongs x j) :
    ∃ i j, i < j ∧ j ≤ Fintype.card J ∧ ∃ k, belongs (xs i) k ∧ belongs (xs j) k := by
  let f : Fin (Fintype.card J + 1) → J := fun i => Classical.choose (cover (xs i))
  have hf (i : Fin (Fintype.card J + 1)) : belongs (xs i) (f i) :=
    Classical.choose_spec (cover (xs i))
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hv : i.val ≠ j.val := fun e => hne (Fin.ext e)
  rcases lt_or_gt_of_ne hv with hij | hji
  · refine ⟨i.val, j.val, hij, Nat.le_of_lt_succ j.isLt, f i, hf i, ?_⟩
    rw [he]
    exact hf j
  · refine ⟨j.val, i.val, hji, Nat.le_of_lt_succ i.isLt, f j, hf j, ?_⟩
    rw [← he]
    exact hf i

/-- Two entries within the same center's radius have distance bounded by
twice that radius, by symmetry and the triangle inequality. -/
theorem closePair {A : Type*} {R : Type*} [AddCommMonoid R] [Preorder R]
    [IsOrderedAddMonoid R] {m : Nat} (d : A → A → R)
    (symm : ∀ x y, d x y = d y x)
    (triangle : ∀ a b c, d a c ≤ d a b + d b c)
    (xs : Nat → A) (centers : Fin m → A) {r : R}
    (cover : ∀ x, ∃ k, d x (centers k) ≤ r) :
    ∃ i j, i < j ∧ j ≤ m ∧ d (xs i) (xs j) ≤ r + r := by
  obtain ⟨i, j, hij, hj, k, hi, hk⟩ := repeated xs (fun x k => d x (centers k) ≤ r) cover
  refine ⟨i, j, hij, by simpa using hj, ?_⟩
  calc
    d (xs i) (xs j) ≤ d (xs i) (centers k) + d (centers k) (xs j) := triangle _ _ _
    _ ≤ r + r := add_le_add hi (by simpa only [symm (centers k) (xs j)] using hk)

end Engine.Collision

