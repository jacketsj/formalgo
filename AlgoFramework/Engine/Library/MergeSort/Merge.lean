import Engine.Library.MergeSort.Plan

/-!
# Opaque merge: permutation, request and local-work contracts

Every comparison selects one of the two available first cells.
The merged list therefore preserves the input multiset even for
arbitrary comparator replies. There are at most as many
comparisons and fixed-size local steps as input cells.
-/

namespace Engine.Method

variable {Q A : Type} {R : Q → Type}

/-- Every merge path returns a permutation of the concatenation. -/
-- Sketch: Induct on the two input lists. The chosen first cell
-- is prepended to the permutation returned by the tail call.
theorem mergePlanM_perm (cmp : A → A → Method R Bool) (xs ys : List A) :
    (mergePlanM cmp xs ys).Ensures (fun z => z.value.Perm (xs ++ ys)) := by
  induction xs generalizing ys with
  | nil => simp [mergePlanM, List.Perm.refl]
  | cons a xs ihx =>
    induction ys with
    | nil => simp [mergePlanM, List.Perm.refl]
    | cons b ys ihy =>
      rw [mergePlanM, Method.ensures_bind]
      refine Method.any_reply _ _ ?_
      intro first
      cases first
      · simp only [Bool.false_eq_true, if_false, Method.ensures_bind, Method.ensures_pure,
          Charged.thenDo_value, Charged.pay_value]
        exact ihy.weaken (fun _ h => (h.cons b).trans List.perm_middle.symm)
      · simp only [if_true, Method.ensures_bind, Method.ensures_pure, Charged.thenDo_value,
          Charged.pay_value]
        exact (ihx (b :: ys)).weaken (fun _ h => h.cons a)

/-- Every merge output has the total length of the two inputs. -/
-- Sketch: Permutations preserve length.
theorem mergePlanM_length (cmp : A → A → Method R Bool) (xs ys : List A) :
    (mergePlanM cmp xs ys).Ensures (fun z => z.value.length = xs.length + ys.length) :=
  (mergePlanM_perm cmp xs ys).weaken (fun _ h => h.length_eq.trans List.length_append)

/-- All merge paths fit a uniform comparison budget times
the total number of input cells. -/
-- Sketch: Each comparison consumes one cell and the tail
-- has one fewer input cell.
theorem mergePlanM_within (cmp : A → A → Method R Bool) (fee : Q → ℕ) (K : ℕ)
    (hcmp : ∀ a b, (cmp a b).Within fee K) (xs ys : List A) :
    (mergePlanM cmp xs ys).Within fee (K * (xs.length + ys.length)) := by
  induction xs generalizing ys with
  | nil =>
    rw [mergePlanM]
    exact Method.within_pure _ _
  | cons a xs ihx =>
    induction ys with
    | nil =>
      simp only [mergePlanM]
      exact Method.within_pure _ _
    | cons b ys ihy =>
      simp only [mergePlanM]
      refine ((hcmp a b).bind (m := K * (xs.length + ys.length + 1)) ?_).mono ?_
      · intro first
        cases first
        · simp only [Bool.false_eq_true, if_false]
          have h := ihy
          rw [List.length_cons, show xs.length + 1 + ys.length = xs.length + ys.length + 1 by omega] at h
          exact h.bind (m := 0) (fun _ => Method.within_pure _ _)
        · simp only [if_true]
          have h := ihx (b :: ys)
          simp only [List.length_cons, ← Nat.add_assoc] at h
          exact h.bind (m := 0) (fun _ => Method.within_pure _ _)
      · simp only [List.length_cons, ← Nat.add_assoc, Nat.mul_add, Nat.mul_one]
        omega

/-- The local meter of any merge reply path is linear in
the total number of input cells. -/
-- Sketch: Each compared pair consumes a cell, pays four
-- local operations, and recurses. The base case costs one.
theorem mergePlanM_work (cmp : A → A → Method R Bool) (xs ys : List A) :
    (mergePlanM cmp xs ys).Ensures (fun z => z.cost ≤ 4 * (xs.length + ys.length) + 1) := by
  induction xs generalizing ys with
  | nil => simp [mergePlanM]
  | cons a xs ihx =>
    induction ys with
    | nil => simp [mergePlanM]
    | cons b ys ihy =>
      rw [mergePlanM, Method.ensures_bind]
      refine Method.any_reply _ _ ?_
      intro first
      cases first
      · simp only [Bool.false_eq_true, if_false, Method.ensures_bind, Method.ensures_pure]
        exact ihy.weaken (fun _ h => by
          simp only [Charged.thenDo_cost, Charged.pay_cost, List.length_cons] at *
          omega)
      · simp only [if_true, Method.ensures_bind, Method.ensures_pure]
        exact (ihx (b :: ys)).weaken (fun _ h => by
          simp only [Charged.thenDo_cost, Charged.pay_cost, List.length_cons] at *
          omega)

end Engine.Method
