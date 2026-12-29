import Engine.Library.MergeSort.Merge

/-!
# Opaque merge sort: permutation and logarithmic comparison budget

Every size-directed recursive sort returns a permutation,
regardless of comparison answers. For size n≤2^d the two
subproblem sizes fit 2^(d−1), so the comparison budget sums
to at most n·d times the comparison allowance.
-/

namespace Engine.Method

variable {Q A : Type} {R : Q → Type}

/-- Every size-directed sort preserves the input multiset, even
if the supplied size or scalar replies are inaccurate. -/
-- Sketch: The two recursive permutations concatenate to
-- the input's split; merging preserves that concatenation.
theorem sortSizedPlanM_perm (cmp : A → A → Method R Bool) (n : ℕ) (xs : List A) :
    (sortSizedPlanM cmp n xs).Ensures (fun z => z.value.Perm xs) := by
  induction n using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    rcases n with _ | _ | k
    · simp [sortSizedPlanM, List.Perm.refl]
    · simp [sortSizedPlanM, List.Perm.refl]
    · let split := splitListPlan ((k + 2) / 2) xs
      have hL := ih ((k + 2) / 2) (by omega) split.value.1
      have hR := ih (k + 2 - (k + 2) / 2) (by omega) split.value.2
      simp only [sortSizedPlanM, Method.ensures_bind, Method.ensures_pure]
      refine hL.weaken ?_
      intro left hl
      refine hR.weaken ?_
      intro right hr
      refine (mergePlanM_perm cmp left.value right.value).weaken ?_
      intro out ho
      have hp := ho.trans (hl.append hr)
      change out.value.Perm (split.value.1 ++ split.value.2) at hp
      rw [splitListPlan_value, List.take_append_drop] at hp
      exact hp

/-- Every size-directed sort retains the input length. -/
-- Sketch: Apply permutation length preservation.
theorem sortSizedPlanM_length (cmp : A → A → Method R Bool) (n : ℕ) (xs : List A) :
    (sortSizedPlanM cmp n xs).Ensures (fun z => z.value.length = xs.length) :=
  (sortSizedPlanM_perm cmp n xs).weaken (fun _ h => h.length_eq)

/-- Splitting a list of known size into two halves supplies
the exact recursively used sizes. -/
-- Sketch: The prefix length is the minimum of the split point
-- and the list length; the suffix is the remaining length.
theorem splitListPlan_halves {n : ℕ} (xs : List A) (h : xs.length = n) :
    let z := (splitListPlan (n / 2) xs).value
    z.1.length = n / 2 ∧ z.2.length = n - n / 2 := by
  rw [splitListPlan_value]
  simp [h, Nat.div_le_self]

/-- At any height bound d with n≤2^d, an accurately sized
recursive sort needs at most n·d comparison calls. -/
-- Sketch: The subproblems have total length n, fit height d−1,
-- and their final merge uses at most n more comparisons.
theorem sortSizedPlanM_within_pow (cmp : A → A → Method R Bool) (fee : Q → ℕ) (K : ℕ)
    (hcmp : ∀ a b, (cmp a b).Within fee K) (d n : ℕ) (xs : List A)
    (hlen : xs.length = n) (hcap : n ≤ 2 ^ d) :
    (sortSizedPlanM cmp n xs).Within fee (K * (n * d)) := by
  induction d generalizing n xs with
  | zero =>
    simp only [pow_zero] at hcap
    rcases n with _ | _ | n
    · simp [sortSizedPlanM]
    · simp [sortSizedPlanM]
    · omega
  | succ d ih =>
    rcases n with _ | _ | k
    · simp [sortSizedPlanM]
    · simp [sortSizedPlanM]
    · let l := (k + 2) / 2
      let r := k + 2 - l
      let split := splitListPlan l xs
      have hs := splitListPlan_halves xs hlen
      change split.value.1.length = l ∧ split.value.2.length = r at hs
      have hl : l ≤ 2 ^ d := by rw [pow_succ] at hcap; dsimp [l]; omega
      have hr : r ≤ 2 ^ d := by rw [pow_succ] at hcap; dsimp [l, r]; omega
      have hsizes : l + r = k + 2 := by dsimp [l, r]; omega
      have hL := ih l split.value.1 hs.1 hl
      have hR := ih r split.value.2 hs.2 hr
      simp only [sortSizedPlanM]
      refine (hL.bind_ensures (sortSizedPlanM_length cmp l split.value.1)
        (m := K * (r * d) + K * (k + 2)) ?_).mono ?_
      · intro left hleft
        refine hR.bind_ensures (sortSizedPlanM_length cmp r split.value.2) ?_
        intro right hright
        have hmerge := mergePlanM_within cmp fee K hcmp left.value right.value
        rw [hleft, hright, hs.1, hs.2, hsizes] at hmerge
        exact hmerge.bind (m := 0) (fun _ => Method.within_pure _ _)
      · change K * (l * d) + (K * (r * d) + K * (k + 2)) ≤ K * ((k + 2) * (d + 1))
        calc
          _ = K * ((l + r) * d + (k + 2)) := by ring
          _ ≤ _ := by rw [hsizes]; exact le_of_eq (by ring)

/-- The sorting wrapper always returns a permutation of its input. -/
-- Sketch: Its length scan and metering leave the recursive value intact.
theorem sortM_perm (cmp : A → A → Method R Bool) (xs : List A) :
    (sortM cmp xs).Ensures (fun ys => ys.Perm xs) := by
  simp only [sortM, sortPlanM, listLengthPlan_value, Method.ensures_bind, Method.ensures_pure]
  exact (sortSizedPlanM_perm cmp xs.length xs).weaken (fun _ h => h)

/-- The complete sort uses a logarithmic comparison budget, for
any replies, even when they are inconsistent. -/
-- Sketch: Instantiate the height bound with the ceiling binary
-- logarithm of the list length.
theorem sortM_within (cmp : A → A → Method R Bool) (fee : Q → ℕ) (K : ℕ)
    (hcmp : ∀ a b, (cmp a b).Within fee K) (xs : List A) :
    (sortM cmp xs).Within fee (K * (xs.length * Nat.clog 2 xs.length)) := by
  have h := sortSizedPlanM_within_pow cmp fee K hcmp (Nat.clog 2 xs.length)
    xs.length xs rfl (Nat.le_pow_clog (by decide) xs.length)
  simp only [sortM, sortPlanM, listLengthPlan_value]
  exact (h.bind (m := 0) (fun _ => Method.within_pure _ _)).bind (m := 0)
    (fun _ => Method.within_pure _ _)

end Engine.Method
