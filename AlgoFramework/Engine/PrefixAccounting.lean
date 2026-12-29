import Engine.PrefixEdit
import Mathlib.Algebra.Order.Group.Nat

/-! Progress of an additive observation pays for edits of a prefix. The
final edit may stop without making the same progress. -/

namespace Engine.editPrefix

variable {A S : Type} {R : Type*} [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]

/-- Every continuing edit increases the marker by the stated increment.
The total marker increase pays for the edits, with at most one extra
increment allowed for the last edit. -/
theorem movement (visit : S → A → A × S × Bool) (marker : A → R) (δ : R)
    (nonneg : 0 ≤ δ)
    (step : ∀ s a, marker a + (if (visit s a).2.2 then δ else 0) ≤ marker (visit s a).1)
    (s : S) (xs : List A) :
    (xs.map marker).sum + (editPrefix visit s xs).cost • δ ≤
      ((editPrefix visit s xs).value.1.map marker).sum + δ := by
  induction xs generalizing s with
  | nil => simpa using nonneg
  | cons a rest ih =>
    rw [cons]
    dsimp only
    by_cases h : (visit s a).2.2 = true
    · rw [if_pos h]
      simp only [Charged.pay_cost, Charged.pay_value, List.map_cons, List.sum_cons,
        add_nsmul, one_nsmul]
      have hlocal := step s a
      rw [if_pos h] at hlocal
      have ht := ih (visit s a).2.1
      calc
        marker a + (rest.map marker).sum +
            (δ + (editPrefix visit (visit s a).2.1 rest).cost • δ) =
          (marker a + δ) +
            ((rest.map marker).sum + (editPrefix visit (visit s a).2.1 rest).cost • δ) := by ac_rfl
        _ ≤ marker (visit s a).1 +
            (((editPrefix visit (visit s a).2.1 rest).value.1.map marker).sum + δ) :=
          add_le_add hlocal ht
        _ = _ := by ac_rfl
    · rw [if_neg h]
      simp only [Charged.pay_cost, Charged.pay_value, List.map_cons, List.sum_cons, one_nsmul]
      have hlocal := step s a
      rw [if_neg h, add_zero] at hlocal
      exact add_le_add_left (add_le_add_left hlocal _) _

/-- For natural markers, one unit of progress pays for each continuing
edit, allowing the final edit to incur one additional unit of cost. -/
theorem cost_le_progress (visit : S → A → A × S × Bool) (marker : A → Nat)
    (step : ∀ s a, marker a + (if (visit s a).2.2 then 1 else 0) ≤ marker (visit s a).1)
    (s : S) (xs : List A) :
    (xs.map marker).sum + (editPrefix visit s xs).cost ≤
      ((editPrefix visit s xs).value.1.map marker).sum + 1 := by
  simpa only [Nat.nsmul_eq_mul, Nat.mul_one] using
    movement visit marker 1 (Nat.zero_le _) step s xs

end Engine.editPrefix

