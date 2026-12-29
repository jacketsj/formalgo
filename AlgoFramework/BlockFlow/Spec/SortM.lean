import Engine.Library.MergeSort.Correct
import BlockFlow.Spec.Eval

/-!
# D12: executable sorting by opaque scalar comparison

The generic charged merge sort consumes each comparison via
OpRet and never reads an opaque value directly. Exact linking
gives the ordinary real ordering. The result is a permutation
even for arbitrary scalar replies, with a uniform logarithmic
comparison allowance.
-/

namespace BlockFlow.Spec

open Engine

variable {A : Type}

/-- The exact scalar evaluation is the generic deterministic
interpretation at evalOp. -/
-- Sketch: Both evaluations follow the same reply at each question.
theorem evalExact_interpretId (m : Method (OpRet ℝ) A) :
    evalExact m = m.interpret (M := Id) evalOp := by
  induction m with
  | done a => rfl
  | call q k ih => exact ih (evalOp q)

/-- Sorting by any exact total transitive Boolean comparator
returns its ordered permutation. -/
-- Sketch: Apply the generic deterministic interpretation theorem.
theorem sortM_eval (cmp : A → A → Method (OpRet ℝ) Bool) (before : A → A → Bool)
    (hcmp : ∀ a b, evalExact (cmp a b) = before a b)
    (htrans : ∀ a b c, before a b = true → before b c = true → before a c = true)
    (htotal : ∀ a b, (before a b || before b a) = true) (xs : List A) :
    let ys := evalExact (Method.sortM cmp xs)
    ys.Perm xs ∧ ys.Pairwise (fun a b => before a b = true) := by
  rw [evalExact_interpretId]
  exact Method.sortM_interpret_sorted cmp evalOp before
    (fun a b => (evalExact_interpretId (cmp a b)).symm.trans (hcmp a b))
    htrans htotal xs

/-- Sort by the ascending order of opaque scalar keys. -/
def sortByM {V : Type} (key : A → V) (xs : List A) : Method (OpRet V) (List A) :=
  Method.sortM (fun a b => Method.ask (R := OpRet V) (.le (key a) (key b))) xs

/-- Sort by descending opaque scalar keys. -/
def sortDownM {V : Type} (key : A → V) (xs : List A) : Method (OpRet V) (List A) :=
  Method.sortM (fun a b => Method.ask (R := OpRet V) (.le (key b) (key a))) xs

/-- Exact ascending sort yields the required order and permutation. -/
-- Sketch: Real order is transitive and total, and the request
-- returns its precise comparison bit.
theorem sortByM_eval (key : A → ℝ) (xs : List A) :
    let ys := evalExact (sortByM key xs)
    ys.Perm xs ∧ ys.Pairwise (fun a b => key a ≤ key b) := by
  classical
  have h := sortM_eval (fun a b => Method.ask (R := OpRet ℝ) (.le (key a) (key b)))
    (fun a b => decide (key a ≤ key b)) (fun _ _ => rfl)
    (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab)
      (of_decide_eq_true hbc))) (fun a b => by
        rcases le_total (key a) (key b) with h | h <;> simp [h]) xs
  simpa only [sortByM, decide_eq_true_eq] using h

/-- Exact descending sort yields the required order and permutation. -/
-- Sketch: Reverse the real order used by the comparison theorem.
theorem sortDownM_eval (key : A → ℝ) (xs : List A) :
    let ys := evalExact (sortDownM key xs)
    ys.Perm xs ∧ ys.Pairwise (fun a b => key b ≤ key a) := by
  classical
  have h := sortM_eval (fun a b => Method.ask (R := OpRet ℝ) (.le (key b) (key a)))
    (fun a b => decide (key b ≤ key a)) (fun _ _ => rfl)
    (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hbc)
      (of_decide_eq_true hab))) (fun a b => by
        rcases le_total (key b) (key a) with h | h <;> simp [h]) xs
  simpa only [sortDownM, decide_eq_true_eq] using h

/-- Ascending sorting uses at most n·clog₂ n scalar requests
on every possible reply path. -/
-- Sketch: Each comparison has fee one.
theorem sortByM_within {V : Type} (key : A → V) (xs : List A) (hCost : ℕ) :
    (sortByM key xs).Within (opFee hCost) (xs.length * Nat.clog 2 xs.length) := by
  simpa only [sortByM, Nat.one_mul] using Method.sortM_within
    (fun a b => Method.ask (R := OpRet V) (.le (key a) (key b))) (opFee hCost) 1
    (fun _ _ => Method.within_ask _ _) xs

/-- Descending sorting has the same uniform request bound. -/
-- Sketch: Only the argument order of each comparison changes.
theorem sortDownM_within {V : Type} (key : A → V) (xs : List A) (hCost : ℕ) :
    (sortDownM key xs).Within (opFee hCost) (xs.length * Nat.clog 2 xs.length) := by
  simpa only [sortDownM, Nat.one_mul] using Method.sortM_within
    (fun a b => Method.ask (R := OpRet V) (.le (key b) (key a))) (opFee hCost) 1
    (fun _ _ => Method.within_ask _ _) xs

end BlockFlow.Spec
