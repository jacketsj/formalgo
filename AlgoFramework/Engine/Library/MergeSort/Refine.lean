import Engine.Library.MergeSort.Correct

/-!
# Tie refinement for the opaque comparison sort

During a merge the first argument of each comparison came from
the earlier input segment. Hence a comparator only has to agree
with the desired order on pairs that originally occurred in
that order. This permits explicit stable tie breaking by index.
-/

namespace Engine.Method

variable {Q A : Type} {R : Q → Type}

-- Sketch: Every comparison takes a value from the first list
-- and one from the second. The recursive call retains this fact.
theorem merge_refine {f g : A → A → Bool} (xs ys : List A)
    (h : ∀ a ∈ xs, ∀ b ∈ ys, f a b = g a b) :
    List.merge xs ys f = List.merge xs ys g := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ihx =>
    induction ys with
    | nil => simp
    | cons b ys ihy =>
      simp only [List.merge, h a (by simp) b (by simp)]
      split
      · exact congrArg (List.cons a) (ihx _ fun x hx => h x (List.mem_cons_of_mem _ hx))
      · exact congrArg (List.cons b) (ihy fun x hx y hy => h x hx y (List.mem_cons_of_mem _ hy))

-- Sketch: Split the input order invariant, then use the recursive
-- permutation laws to recover it across the two sorted halves.
theorem sortSizedPlanM_interpret_refined (cmp : A → A → Method R Bool) (reply : ∀ q, R q)
    (rel : A → A → Prop) (before : A → A → Bool)
    (hcmp : ∀ a b, rel a b → (cmp a b).interpret (M := Id) reply = before a b)
    (htrans : ∀ a b c, before a b = true → before b c = true → before a c = true)
    (htotal : ∀ a b, (before a b || before b a) = true)
    (d n : ℕ) (xs : List A) (hp : xs.Pairwise rel) (hlen : xs.length = n) (hn : n ≤ 2 ^ d) :
    (((sortSizedPlanM cmp n xs).interpret (M := Id) reply).value).Pairwise
      (fun a b => before a b = true) := by
  induction d generalizing n xs with
  | zero =>
    simp only [pow_zero] at hn
    rcases n with _ | _ | k
    · simp [sortSizedPlanM, interpretId_pure, List.length_eq_zero_iff.mp hlen]
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
      simp [sortSizedPlanM, interpretId_pure]
    · omega
  | succ d ih =>
    rcases n with _ | _ | k
    · simp [sortSizedPlanM, interpretId_pure, List.length_eq_zero_iff.mp hlen]
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
      simp [sortSizedPlanM, interpretId_pure]
    · let l := (k + 2) / 2
      let r := k + 2 - l
      let split := splitListPlan l xs
      have hs := splitListPlan_halves xs hlen
      change split.value.1.length = l ∧ split.value.2.length = r at hs
      have hl : l ≤ 2 ^ d := by rw [pow_succ] at hn; dsimp [l]; omega
      have hr : r ≤ 2 ^ d := by rw [pow_succ] at hn; dsimp [l, r]; omega
      have hsplit : split.value.1 ++ split.value.2 = xs := by
        simp [split, splitListPlan_value]
      rw [← hsplit, List.pairwise_append] at hp
      have hleft := ih l split.value.1 hp.1 hs.1 hl
      have hright := ih r split.value.2 hp.2.1 hs.2 hr
      have pl := (sortSizedPlanM_perm cmp l split.value.1).interpretId reply
      have pr := (sortSizedPlanM_perm cmp r split.value.2).interpretId reply
      simp only [sortSizedPlanM, interpretId_bind, interpretId_pure, Charged.thenDo_value]
      change (((mergePlanM cmp ((sortSizedPlanM cmp l split.value.1).interpret
        (M := Id) reply).value ((sortSizedPlanM cmp r split.value.2).interpret
        (M := Id) reply).value).interpret (M := Id) reply).value).Pairwise _
      rw [mergePlanM_interpret]
      rw [merge_refine (g := before) _ _ (fun a ha b hb =>
        hcmp a b (hp.2.2 a (pl.mem_iff.mp ha) b (pr.mem_iff.mp hb)))]
      exact List.pairwise_merge htrans htotal _ _ hleft hright

-- Sketch: Apply the refined ordering theorem at full depth.
theorem sortM_interpret_refined (cmp : A → A → Method R Bool) (reply : ∀ q, R q)
    (rel : A → A → Prop) (before : A → A → Bool)
    (hcmp : ∀ a b, rel a b → (cmp a b).interpret (M := Id) reply = before a b)
    (htrans : ∀ a b c, before a b = true → before b c = true → before a c = true)
    (htotal : ∀ a b, (before a b || before b a) = true) (xs : List A) (hp : xs.Pairwise rel) :
    ((sortM cmp xs).interpret (M := Id) reply).Perm xs ∧
      ((sortM cmp xs).interpret (M := Id) reply).Pairwise (fun a b => before a b = true) := by
  constructor
  · exact (sortM_perm cmp xs).interpretId reply
  · simp only [sortM, sortPlanM, listLengthPlan_value, interpretId_bind, interpretId_pure,
      Charged.thenDo_value]
    exact sortSizedPlanM_interpret_refined cmp reply rel before hcmp htrans htotal
      (Nat.clog 2 xs.length) xs.length xs hp rfl (Nat.le_pow_clog (by decide) xs.length)

end Engine.Method
