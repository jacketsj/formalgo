import Engine.Library.MergeSort.Sort

/-!
# Recorded local work of the comparison-sort plan

The exact size split traverses at most n/2 cells and the
merge traverses at most n cells. At each recursive height
their recorded work is linear in the total item count.
The initial length scan is charged separately.
-/

namespace Engine.Method

variable {Q A : Type} {R : Q → Type}

/-- Combine two universal reply-path postconditions. -/
-- Sketch: Thread both properties through the same reply branch.
theorem ensures_both {B : Type} {p : Method R B} {P P' : B → Prop}
    (h : p.Ensures P) (h' : p.Ensures P') : p.Ensures (fun z => P z ∧ P' z) := by
  induction p with
  | done a => exact ⟨h, h'⟩
  | call q k ih => exact fun r => ih r (h r) (h' r)

/-- A size-directed sort has logarithmically many linear
levels of recorded local work. -/
-- Sketch: The two recursive meters sum to the same n times
-- the smaller height. Add the charged split/merge and
-- their constant control overhead.
theorem sortSizedPlanM_work_pow (cmp : A → A → Method R Bool) (d n : ℕ)
    (xs : List A) (hlen : xs.length = n) (hcap : n ≤ 2 ^ d) :
    (sortSizedPlanM cmp n xs).Ensures (fun z => z.cost ≤ 12 * n * (d + 1) + 1) := by
  induction d generalizing n xs with
  | zero =>
    simp only [pow_zero] at hcap
    rcases n with _ | _ | k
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
      have hL := ensures_both (ih l split.value.1 hs.1 hl)
        (sortSizedPlanM_length cmp l split.value.1)
      have hR := ensures_both (ih r split.value.2 hs.2 hr)
        (sortSizedPlanM_length cmp r split.value.2)
      simp only [sortSizedPlanM, Method.ensures_bind, Method.ensures_pure]
      refine hL.weaken ?_
      intro left hleft
      refine hR.weaken ?_
      intro right hright
      refine (mergePlanM_work cmp left.value right.value).weaken ?_
      intro out hout
      rw [hleft.2, hright.2, hs.1, hs.2, hsizes] at hout
      have hsplit : split.cost ≤ 3 * l + 1 := splitListPlan_cost l xs
      have hcost : 12 * l * (d + 1) + 12 * r * (d + 1) =
          12 * (k + 2) * (d + 1) := by rw [← hsizes]; ring
      have hnext : 12 * (k + 2) * (d + 1 + 1) =
          12 * (k + 2) * (d + 1) + 12 * (k + 2) := by ring
      have hLle : l ≤ k + 2 := by dsimp [l]; omega
      simp only [Charged.thenDo_cost, Charged.pay_cost]
      change split.cost + (left.cost + (right.cost + (2 + out.cost))) ≤
        12 * (k + 2) * (d + 1 + 1) + 1
      omega

/-- Uniform local work of the full plan, including input
length traversal, splits, merges and control overhead. -/
def sortLocalBudget (n : ℕ) : ℕ :=
  2 * n + 1 + (12 * n * (Nat.clog 2 n + 1) + 1)

/-- Every reply path records local work within the explicit
near-linear sorting budget. -/
-- Sketch: Specialize the height bound to clog₂ n and add
-- the initial length scan's charged work.
theorem sortPlanM_work (cmp : A → A → Method R Bool) (xs : List A) :
    (sortPlanM cmp xs).Ensures (fun z => z.cost ≤ sortLocalBudget xs.length) := by
  have h := sortSizedPlanM_work_pow cmp (Nat.clog 2 xs.length) xs.length xs rfl
    (Nat.le_pow_clog (by decide) xs.length)
  simp only [sortPlanM, listLengthPlan_value, Method.ensures_bind, Method.ensures_pure]
  exact h.weaken (fun _ hz => by
    simp only [Charged.thenDo_cost, listLengthPlan_cost, sortLocalBudget]
    omega)

/-- The charged sorting plan has the same comparison allowance
as the unmetered projection. -/
-- Sketch: The extra recorded length/work does not make scalar calls.
theorem sortPlanM_within (cmp : A → A → Method R Bool) (fee : Q → ℕ) (K : ℕ)
    (hcmp : ∀ a b, (cmp a b).Within fee K) (xs : List A) :
    (sortPlanM cmp xs).Within fee (K * (xs.length * Nat.clog 2 xs.length)) := by
  have h := sortSizedPlanM_within_pow cmp fee K hcmp (Nat.clog 2 xs.length)
    xs.length xs rfl (Nat.le_pow_clog (by decide) xs.length)
  simp only [sortPlanM, listLengthPlan_value]
  exact h.bind (m := 0) (fun _ => Method.within_pure _ _)

/-- The charged sort returns the same multiset on every reply path. -/
-- Sketch: This is the recursive permutation contract after the exact
-- length scan.
theorem sortPlanM_perm (cmp : A → A → Method R Bool) (xs : List A) :
    (sortPlanM cmp xs).Ensures (fun z => z.value.Perm xs) := by
  simp only [sortPlanM, listLengthPlan_value, Method.ensures_bind, Method.ensures_pure]
  exact (sortSizedPlanM_perm cmp xs.length xs).weaken (fun _ h => h)

end Engine.Method
