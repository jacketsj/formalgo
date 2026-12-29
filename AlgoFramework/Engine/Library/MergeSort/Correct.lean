import Engine.Library.MergeSort.Sort

/-!
# Comparison-sort correctness under a deterministic service

When each scalar question is answered by a fixed interpreter,
the merge plan agrees with the standard Boolean merge of its
inputs. The usual transitivity and totality rules then certify
that the interpreted sort is ordered. Its permutation property
holds independently of the interpreter.
-/

namespace Engine.Method

variable {Q A B : Type} {R : Q → Type}

/-- A pure answer under a deterministic interpretation has its
given value. -/
-- Sketch: Unfold the interpretation at done.
theorem interpretId_pure (reply : ∀ q, R q) (a : A) :
    (pure a : Method R A).interpret (M := Id) reply = a := rfl

/-- Deterministic interpretation of a bind evaluates its first
method and then its selected continuation. -/
-- Sketch: The monad interpretation law specializes to Id.
theorem interpretId_bind (reply : ∀ q, R q) (m : Method R A) (f : A → Method R B) :
    (m >>= f).interpret (M := Id) reply = (f (m.interpret (M := Id) reply)).interpret (M := Id) reply := by
  rw [Method.interpret_bind]
  rfl

/-- A deterministic reply function gives one path covered by
every Ensures postcondition. -/
-- Sketch: Follow its answer at each request.
theorem Ensures.interpretId {m : Method R A} {P : A → Prop} (h : m.Ensures P)
    (reply : ∀ q, R q) : P (m.interpret (M := Id) reply) := by
  induction m with
  | done a => exact h
  | call q k ih => exact ih (reply q) (h (reply q))

/-- The interpreted opaque merge equals the mathematical merge
using the interpreted comparator. -/
-- Sketch: Follow the comparator's returned Boolean and
-- induct on the remaining lists in the same branch.
theorem mergePlanM_interpret (cmp : A → A → Method R Bool) (reply : ∀ q, R q)
    (xs ys : List A) :
    ((mergePlanM cmp xs ys).interpret (M := Id) reply).value =
      List.merge xs ys (fun a b => (cmp a b).interpret (M := Id) reply) := by
  induction xs generalizing ys with
  | nil => simp [mergePlanM, interpretId_pure]
  | cons a xs ihx =>
    induction ys with
    | nil => simp [mergePlanM, interpretId_pure]
    | cons b ys ihy =>
      simp only [mergePlanM, List.merge, interpretId_bind]
      split
      · simp only [interpretId_bind, interpretId_pure, Charged.thenDo_value, Charged.pay_value]
        rw [ihx (b :: ys)]
      · simp only [interpretId_bind, interpretId_pure, Charged.thenDo_value, Charged.pay_value]
        rw [ihy]

/-- At any height upper bound d with n≤2^d, the interpreted
size-directed sort is ordered for a total transitive comparator. -/
-- Sketch: Both subproblems fit the preceding height, and the
-- mathematical merge of two sorted lists is sorted.
theorem sortSizedPlanM_interpret_sorted (cmp : A → A → Method R Bool) (reply : ∀ q, R q)
    (before : A → A → Bool)
    (hcmp : ∀ a b, (cmp a b).interpret (M := Id) reply = before a b)
    (htrans : ∀ a b c, before a b = true → before b c = true → before a c = true)
    (htotal : ∀ a b, (before a b || before b a) = true)
    (d n : ℕ) (xs : List A) (hlen : xs.length = n) (hn : n ≤ 2 ^ d) :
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
      have hleft := ih l split.value.1 hs.1 hl
      have hright := ih r split.value.2 hs.2 hr
      simp only [sortSizedPlanM, interpretId_bind, interpretId_pure, Charged.thenDo_value]
      change (((mergePlanM cmp ((sortSizedPlanM cmp l split.value.1).interpret
        (M := Id) reply).value ((sortSizedPlanM cmp r split.value.2).interpret
        (M := Id) reply).value).interpret (M := Id) reply).value).Pairwise _
      rw [mergePlanM_interpret, show (fun a b => (cmp a b).interpret (M := Id) reply) =
        before from funext (fun a => funext (hcmp a))]
      exact List.pairwise_merge htrans htotal _ _ hleft hright

/-- The interpreted complete sort returns the input permutation
in the claimed total transitive Boolean order. -/
-- Sketch: The size scan gives an exact size, whose ceiling binary
-- logarithm supplies a height bound. The permutation contract
-- applies to any deterministic interpreter.
theorem sortM_interpret_sorted (cmp : A → A → Method R Bool) (reply : ∀ q, R q)
    (before : A → A → Bool)
    (hcmp : ∀ a b, (cmp a b).interpret (M := Id) reply = before a b)
    (htrans : ∀ a b c, before a b = true → before b c = true → before a c = true)
    (htotal : ∀ a b, (before a b || before b a) = true) (xs : List A) :
    ((sortM cmp xs).interpret (M := Id) reply).Perm xs ∧
      ((sortM cmp xs).interpret (M := Id) reply).Pairwise (fun a b => before a b = true) := by
  constructor
  · exact (sortM_perm cmp xs).interpretId reply
  · simp only [sortM, sortPlanM, listLengthPlan_value, interpretId_bind, interpretId_pure,
      Charged.thenDo_value]
    exact sortSizedPlanM_interpret_sorted cmp reply before hcmp htrans htotal
      (Nat.clog 2 xs.length) xs.length xs rfl (Nat.le_pow_clog (by decide) xs.length)

end Engine.Method
