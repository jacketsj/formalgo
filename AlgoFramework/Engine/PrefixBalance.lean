import Engine.PrefixChain
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Pointwise predicates and additive accounting survive a prefix edit,
including an untouched suffix when the edit stops early. -/

namespace Engine.editPrefix

variable {A S : Type} (visit : S → A → A × S × Bool)

/-- A predicate preserved by each visit holds throughout the resulting list. -/
theorem maintain (P : A → Prop) (keep : ∀ s a, P a → P (visit s a).1)
    (s : S) {xs : List A} (before : ∀ a ∈ xs, P a) :
    ∀ a ∈ (editPrefix visit s xs).value.1, P a := by
  have h := related visit (R := fun a b => P a → P b) (fun _ ha => ha) keep s xs
  generalize he : (editPrefix visit s xs).value.1 = ys at h ⊢
  clear he
  induction h with
  | nil => simp
  | cons hab _ ih =>
    simp only [List.forall_mem_cons] at before ⊢
    exact ⟨hab before.1, ih before.2⟩

/-- When weight gained at each entry is balanced by the meter increase,
the same identity holds for the entire edit. -/
theorem balance {R : Type*} [AddCommMonoid R] (weight : A → R) (meter : S → R)
    (pay : ∀ s a, weight (visit s a).1 + meter s = weight a + meter (visit s a).2.1)
    (s : S) (xs : List A) :
    ((editPrefix visit s xs).value.1.map weight).sum + meter s =
      (xs.map weight).sum + meter (editPrefix visit s xs).value.2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih =>
    rw [cons]
    dsimp only
    split
    · simp only [Charged.pay_value, List.map_cons, List.sum_cons]
      calc
        _ = (weight (visit s a).1 + meter s) +
            ((editPrefix visit (visit s a).2.1 rest).value.1.map weight).sum := by ac_rfl
        _ = weight a +
            (((editPrefix visit (visit s a).2.1 rest).value.1.map weight).sum +
              meter (visit s a).2.1) := by rw [pay]; ac_rfl
        _ = _ := by rw [ih]; ac_rfl
    · simp only [Charged.pay_value, List.map_cons, List.sum_cons]
      calc
        _ = (weight (visit s a).1 + meter s) + (rest.map weight).sum := by ac_rfl
        _ = _ := by rw [pay]; ac_rfl

/-- If a visit preserves the sum of the entry's weight and meter, the
entire edit preserves the sum of all weights and the meter. -/
theorem conserve {R : Type*} [AddCommMonoid R] (weight : A → R) (meter : S → R)
    (pay : ∀ s a, weight a + meter s = weight (visit s a).1 + meter (visit s a).2.1)
    (s : S) (xs : List A) :
    (xs.map weight).sum + meter s =
      ((editPrefix visit s xs).value.1.map weight).sum +
        meter (editPrefix visit s xs).value.2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih =>
    rw [cons]
    dsimp only
    split
    · simp only [Charged.pay_value, List.map_cons, List.sum_cons]
      calc
        _ = (weight a + meter s) + (rest.map weight).sum := by ac_rfl
        _ = weight (visit s a).1 + ((rest.map weight).sum + meter (visit s a).2.1) := by
          rw [pay]; ac_rfl
        _ = _ := by rw [ih]; ac_rfl
    · simp only [Charged.pay_value, List.map_cons, List.sum_cons]
      calc
        _ = (weight a + meter s) + (rest.map weight).sum := by ac_rfl
        _ = _ := by rw [pay]; ac_rfl

end Engine.editPrefix

