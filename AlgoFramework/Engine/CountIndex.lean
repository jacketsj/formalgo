import Engine.Bernoulli

/-! Relate the hit count of a list to finite sets of its positions. -/

namespace Engine.Independent.Law

open scoped BigOperators

variable {α β : Type*} (P : α → Prop) [DecidablePred P]

/-- The hit count equals the cardinality of the satisfying list positions.
Every position in the range is valid, so the default is arbitrary. -/
theorem hits_eq_card (xs : List α) (a : α) :
    hits P xs = ((Finset.range xs.length).filter (fun i => P ((xs[i]?).getD a))).card := by
  have hsum : hits P xs = ∑ i ∈ Finset.range xs.length, if P ((xs[i]?).getD a) then 1 else 0 := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [hits_cons, List.length_cons, Finset.sum_range_succ']
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      rw [ih]
      by_cases hx : P x <;> simp only [hx, if_true, if_false, Nat.add_zero] <;> rfl
  exact hsum.trans (by
    simpa only [Nat.cast_id] using Finset.sum_boole (R := Nat) (fun i => P ((xs[i]?).getD a))
      (Finset.range xs.length))

/-- Identify the hit count with an independently defined predicate on
the valid list positions. -/
theorem hits_eq_card_of_iff {xs : List α} {Q : Nat → Prop} [DecidablePred Q] (a : α)
    (agree : ∀ i < xs.length, Q i ↔ P ((xs[i]?).getD a)) :
    hits P xs = ((Finset.range xs.length).filter Q).card := by
  rw [hits_eq_card P xs a]
  congr 1
  exact Finset.filter_congr (fun i hi => (agree i (Finset.mem_range.mp hi)).symm)

/-- Count hits after transforming every list entry, using a predicate
on the original list positions. -/
theorem hits_map_eq_card {R : β → Prop} [DecidablePred R] {xs : List α}
    {g : α → β} {Q : Nat → Prop} [DecidablePred Q] (a : α)
    (agree : ∀ i < xs.length, Q i ↔ R (g ((xs[i]?).getD a))) :
    hits R (xs.map g) = ((Finset.range xs.length).filter Q).card := by
  rw [hits_eq_card R (xs.map g) (g a), List.length_map]
  congr 1
  apply Finset.filter_congr
  intro i hi
  simpa only [List.getElem?_map, Option.getD_map] using (agree i (Finset.mem_range.mp hi)).symm

/-- A positive hit count is equivalent to a satisfying valid position. -/
theorem hits_pos_iff (xs : List α) (a : α) :
    0 < hits P xs ↔ ∃ i < xs.length, P ((xs[i]?).getD a) := by
  rw [hits_eq_card P xs a, Finset.card_pos]
  simp [Finset.nonempty_def]

end Engine.Independent.Law

