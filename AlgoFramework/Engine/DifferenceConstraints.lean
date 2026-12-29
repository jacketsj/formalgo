import Mathlib.Algebra.Order.Monoid.Defs

/-!
# Difference constraints

A labeling satisfies a family of constraints when each enabled constraint bounds the
label at its tail by the label at its head plus a cost. Local changes to labels
and to the enabled set can be checked using only the relevant constraints.
-/

namespace Engine.DifferenceConstraints

open Function

variable {E V R : Type*} [AddCommMonoid R] [PartialOrder R]

/-- All enabled constraints hold for the labeling. -/
def Feasible (tail head : E → V) (cost : E → R)
    (enabled : E → Prop) (h : V → R) : Prop :=
  ∀ e, enabled e → h (tail e) ≤ h (head e) + cost e

/-- An enabled constraint holds with equality. -/
def Tight (tail head : E → V) (cost : E → R)
    (enabled : E → Prop) (h : V → R) (e : E) : Prop :=
  enabled e ∧ h (tail e) = h (head e) + cost e

variable {tail head : E → V} {cost : E → R} {enabled enabled' : E → Prop}
  {h g : V → R} {e f : E}

/-- Removing constraints preserves feasibility. -/
theorem Feasible.restrict (feasible : Feasible tail head cost enabled h)
    (subset : ∀ e, enabled' e → enabled e) :
    Feasible tail head cost enabled' h :=
  fun e he => feasible e (subset e he)

/-- Changing the enabled set requires checking only newly enabled constraints. -/
theorem Feasible.extend (feasible : Feasible tail head cost enabled h)
    (check : ∀ e, enabled' e → ¬ enabled e → h (tail e) ≤ h (head e) + cost e) :
    Feasible tail head cost enabled' h := by
  classical
  intro e he
  by_cases old : enabled e
  · exact feasible e old
  · exact check e he old

/-- A feasible enabled constraint that is not tight has a strict inequality. -/
theorem Feasible.lt_of_not_tight (feasible : Feasible tail head cost enabled h)
    (he : enabled e) (notTight : ¬ Tight tail head cost enabled h e) :
    h (tail e) < h (head e) + cost e :=
  lt_of_le_of_ne (feasible e he) (fun eq => notTight ⟨he, eq⟩)

/-- Feasibility depends only on the labels at endpoints of enabled constraints. -/
theorem feasible_congr
    (agree : ∀ e, enabled e → h (tail e) = g (tail e) ∧ h (head e) = g (head e)) :
    Feasible tail head cost enabled h ↔ Feasible tail head cost enabled g := by
  constructor
  · intro feasible e he
    rw [← (agree e he).1, ← (agree e he).2]
    exact feasible e he
  · intro feasible e he
    rw [(agree e he).1, (agree e he).2]
    exact feasible e he

omit [PartialOrder R] in
/-- Tightness of a constraint depends only on the two endpoint labels. -/
theorem tight_congr (tailEq : h (tail e) = g (tail e))
    (headEq : h (head e) = g (head e)) :
    Tight tail head cost enabled h e ↔ Tight tail head cost enabled g e := by
  rw [Tight, Tight, tailEq, headEq]

omit [PartialOrder R] in
/-- A self-constraint is tight exactly when enabled and of zero cost, under cancellation. -/
theorem tight_loop_iff [IsLeftCancelAdd R] (loop : tail e = head e) :
    Tight tail head cost enabled h e ↔ enabled e ∧ cost e = 0 := by
  rw [Tight, loop]
  constructor
  · rintro ⟨he, eq⟩
    exact ⟨he, add_left_cancel (a := h (head e)) (by simpa using eq.symm)⟩
  · rintro ⟨he, hc⟩
    exact ⟨he, by simp [hc]⟩

section Update

variable [DecidableEq V] {v : V} {value : R}

/-- Raising a label leaves a previously slack constraint strict when its tail is unchanged. -/
theorem lt_update_increase [IsOrderedAddMonoid R]
    (increase : h v ≤ value) (ht : tail e ≠ v)
    (slack : h (tail e) < h (head e) + cost e) :
    update h v value (tail e) < update h v value (head e) + cost e := by
  have upper : h ≤ update h v value := le_update_self_iff.mpr increase
  rw [update_of_ne ht]
  exact slack.trans_le (add_le_add_left (upper (head e)) (cost e))

/-- Lowering a label leaves a previously slack constraint strict when its head is unchanged. -/
theorem lt_update_decrease (decrease : value ≤ h v) (hh : head e ≠ v)
    (slack : h (tail e) < h (head e) + cost e) :
    update h v value (tail e) < update h v value (head e) + cost e := by
  have lower : update h v value ≤ h := update_le_self_iff.mpr decrease
  rw [update_of_ne hh]
  exact (lower (tail e)).trans_lt slack

/-- After raising one label, it suffices to check constraints whose tail is the updated vertex. -/
theorem Feasible.update_increase_iff [IsOrderedAddMonoid R]
    (feasible : Feasible tail head cost enabled h) (increase : h v ≤ value) :
    Feasible tail head cost enabled (update h v value) ↔
      ∀ e, enabled e → tail e = v → value ≤ update h v value (head e) + cost e := by
  constructor
  · intro feasible' e he ht
    simpa [ht] using feasible' e he
  · intro check e he
    by_cases ht : tail e = v
    · simpa [ht] using check e he ht
    · have upper : h ≤ update h v value := le_update_self_iff.mpr increase
      rw [update_of_ne ht]
      exact (feasible e he).trans (add_le_add_left (upper (head e)) (cost e))

/-- After lowering one label, it suffices to check constraints whose head is the updated vertex. -/
theorem Feasible.update_decrease_iff
    (feasible : Feasible tail head cost enabled h) (decrease : value ≤ h v) :
    Feasible tail head cost enabled (update h v value) ↔
      ∀ e, enabled e → head e = v → update h v value (tail e) ≤ value + cost e := by
  constructor
  · intro feasible' e he hh
    simpa [hh] using feasible' e he
  · intro check e he
    by_cases hh : head e = v
    · simpa [hh] using check e he hh
    · have lower : update h v value ≤ h := update_le_self_iff.mpr decrease
      rw [update_of_ne hh]
      exact (lower (tail e)).trans (feasible e he)

/-- Raising the head strictly makes a feasible incoming constraint strict
when its tail is distinct from the updated vertex. -/
theorem Feasible.lt_update_incoming [AddRightStrictMono R]
    (feasible : Feasible tail head cost enabled h) (increase : h v < value)
    (he : enabled e) (ht : tail e ≠ v) (hh : head e = v) :
    update h v value (tail e) < update h v value (head e) + cost e := by
  rw [update_of_ne ht, hh, update_self]
  exact (feasible e he).trans_lt (add_lt_add_left (hh ▸ increase) (cost e))

/-- Lowering the tail strictly makes a feasible outgoing constraint strict
when its head is distinct from the updated vertex. -/
theorem Feasible.lt_update_outgoing
    (feasible : Feasible tail head cost enabled h) (decrease : value < h v)
    (he : enabled e) (ht : tail e = v) (hh : head e ≠ v) :
    update h v value (tail e) < update h v value (head e) + cost e := by
  rw [update_of_ne hh, ht, update_self]
  exact decrease.trans_le (ht ▸ feasible e he)

/-- After raising a label, a newly tight constraint must have its tail there. -/
theorem Feasible.new_tight_of_increase [IsOrderedAddMonoid R]
    (feasible : Feasible tail head cost enabled h) (increase : h v ≤ value)
    (tight : Tight tail head cost enabled (update h v value) e)
    (notTight : ¬ Tight tail head cost enabled h e) :
    tail e = v := by
  by_contra ht
  exact (lt_update_increase increase ht (feasible.lt_of_not_tight tight.1 notTight)).ne tight.2

/-- After lowering a label, a newly tight constraint must have its head there. -/
theorem Feasible.new_tight_of_decrease
    (feasible : Feasible tail head cost enabled h) (decrease : value ≤ h v)
    (tight : Tight tail head cost enabled (update h v value) e)
    (notTight : ¬ Tight tail head cost enabled h e) :
    head e = v := by
  by_contra hh
  exact (lt_update_decrease decrease hh (feasible.lt_of_not_tight tight.1 notTight)).ne tight.2

omit [PartialOrder R] in
/-- Updating a label off both endpoints leaves tightness unchanged. -/
theorem tight_update_of_ne (ht : tail e ≠ v) (hh : head e ≠ v) :
    Tight tail head cost enabled (update h v value) e ↔ Tight tail head cost enabled h e :=
  tight_congr (update_of_ne ht _ _) (update_of_ne hh _ _)

end Update

/-- The reverse of a tight constraint is strictly slack if the two costs
sum to a positive value. -/
theorem Tight.reverse_lt_of_pos_sum [AddLeftStrictMono R]
    (tight : Tight tail head cost enabled h e) (ht : tail f = head e)
    (hh : head f = tail e) (positive : 0 < cost e + cost f) :
    h (tail f) < h (head f) + cost f := by
  rw [ht, hh, tight.2, add_assoc]
  exact lt_add_of_pos_right _ positive

/-- In particular, a tight constraint has a strictly slack reverse when
both costs are positive. -/
theorem Tight.reverse_lt [AddLeftStrictMono R]
    (tight : Tight tail head cost enabled h e) (ht : tail f = head e)
    (hh : head f = tail e) (positive : 0 < cost e) (reversePositive : 0 < cost f) :
    h (tail f) < h (head f) + cost f :=
  tight.reverse_lt_of_pos_sum ht hh (add_pos positive reversePositive)

end Engine.DifferenceConstraints
