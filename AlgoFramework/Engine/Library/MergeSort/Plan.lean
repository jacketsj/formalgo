import Engine.AllowancePost
import Engine.Charged
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-!
# Comparison sorting over an opaque method

A top-down merge sort gets its ordering only by an opaque
comparison method. The input length is computed by a charged
list traversal. Each recursive split visits only its left
half and is charged per list cell. Merge consumes exactly one
input cell at each comparison. Lists and the integer lengths
are executable, and the recorded local work is independent
of the scalar comparison fee.
-/

namespace Engine.Method

variable {Q A : Type} {R : Q → Type}

/-- Charged list length, without a hidden traversal. -/
def listLengthPlan : List A → Charged ℕ
  | [] => Charged.pay 1 0
  | _ :: xs => (listLengthPlan xs).thenDo fun n => Charged.pay 2 (n + 1)

/-- Its value is the exact input length. -/
-- Sketch: Induct over the list.
@[simp] theorem listLengthPlan_value (xs : List A) :
    (listLengthPlan xs).value = xs.length := by
  induction xs <;> simp [listLengthPlan, *]

/-- Its recorded work counts every visited cell. -/
-- Sketch: Sum the fixed visit fee recursively.
@[simp] theorem listLengthPlan_cost (xs : List A) :
    (listLengthPlan xs).cost = 2 * xs.length + 1 := by
  induction xs <;> simp [listLengthPlan, *, Nat.mul_succ]

/-- Split off at most k entries in one charged traversal. The
right suffix is retained directly. -/
def splitListPlan : ℕ → List A → Charged (List A × List A)
  | 0, xs => Charged.pay 1 ([], xs)
  | _ + 1, [] => Charged.pay 1 ([], [])
  | k + 1, a :: xs =>
    (splitListPlan k xs).thenDo fun z => Charged.pay 3 (a :: z.1, z.2)

/-- Its two returned lists are the prefix and suffix of the
specified length. -/
-- Sketch: Each step removes exactly one prefix cell.
theorem splitListPlan_value (k : ℕ) (xs : List A) :
    (splitListPlan k xs).value = (xs.take k, xs.drop k) := by
  induction k generalizing xs with
  | zero => simp [splitListPlan]
  | succ k ih => cases xs <;> simp [splitListPlan, ih]

/-- The explicit work of the split is at most 3k+1. -/
-- Sketch: There is one local visit until either the count
-- or the list is exhausted.
theorem splitListPlan_cost (k : ℕ) (xs : List A) :
    (splitListPlan k xs).cost ≤ 3 * k + 1 := by
  induction k generalizing xs with
  | zero => simp [splitListPlan]
  | succ k ih =>
    cases xs with
    | nil => simp [splitListPlan]
    | cons a xs =>
      simp only [splitListPlan, Charged.thenDo_cost, Charged.pay_cost, Nat.mul_succ]
      have := ih xs
      omega

/-- Merge two lists with an opaque comparison. A request consumes
one input cell and the local meter accounts for its insertion. -/
def mergePlanM (cmp : A → A → Method R Bool) : List A → List A → Method R (Charged (List A))
  | [], ys => pure (Charged.pay 1 ys)
  | xs, [] => pure (Charged.pay 1 xs)
  | a :: xs, b :: ys => do
    let first ← cmp a b
    if first then
      let rest ← mergePlanM cmp xs (b :: ys)
      pure (rest.thenDo fun z => Charged.pay 4 (a :: z))
    else
      let rest ← mergePlanM cmp (a :: xs) ys
      pure (rest.thenDo fun z => Charged.pay 4 (b :: z))
termination_by xs ys => xs.length + ys.length

/-- Sort using a known size, splitting at half that size. The
supplied size decreases on both recursive subcalls. -/
def sortSizedPlanM (cmp : A → A → Method R Bool) :
    ℕ → List A → Method R (Charged (List A))
  | 0, xs => pure (Charged.pay 1 xs)
  | 1, xs => pure (Charged.pay 1 xs)
  | k + 2, xs => do
    let split := splitListPlan ((k + 2) / 2) xs
    let left ← sortSizedPlanM cmp ((k + 2) / 2) split.value.1
    let right ← sortSizedPlanM cmp ((k + 2) - (k + 2) / 2) split.value.2
    let out ← mergePlanM cmp left.value right.value
    pure (split.thenDo fun _ => left.thenDo fun _ => right.thenDo fun _ =>
      (Charged.pay 2 ()).thenDo fun _ => out)
termination_by n _ => n
decreasing_by all_goals omega

/-- Actual sorting plan, retaining local traversal work. -/
def sortPlanM (cmp : A → A → Method R Bool) (xs : List A) :
    Method R (Charged (List A)) := do
  let len := listLengthPlan xs
  let sorted ← sortSizedPlanM cmp len.value xs
  pure (len.thenDo fun _ => sorted)

/-- Sort using only the supplied comparison method. The charged
plan supplies the independent local-storage work accounting. -/
def sortM (cmp : A → A → Method R Bool) (xs : List A) : Method R (List A) := do
  let sorted ← sortPlanM cmp xs
  pure sorted.value

end Engine.Method
