import Engine.Charged
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Charged list filtering and flattening

Each inspected input cell and each emitted output cell receives a
local charge. The callbacks carry their own work, so a sparse scan
may expand the actual incidence list of each supplied vertex without
an unmetered concatenation or filter.
-/

namespace Engine.Library
open Engine

variable {A B : Type}

/-- Prepend a supplied list by visiting its cells exactly once. -/
def appendPlan : List A → List A → Charged (List A)
  | [], ys => Charged.free ys
  | x :: xs, ys => (appendPlan xs ys).thenDo fun zs => Charged.pay 2 (x :: zs)

/-- The actual list prepend agrees with append. -/
-- Sketch: Induct over the prepended cells.
theorem appendPlan_value (xs ys : List A) :
    (appendPlan xs ys).value = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendPlan, ih]

/-- Only the prepended list is visited. -/
-- Sketch: Sum the constant cell charges.
theorem appendPlan_cost (xs ys : List A) :
    (appendPlan xs ys).cost = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendPlan, ih, Nat.mul_succ]

/-- Filter and optionally transform one input cell at a time. -/
def filterMapPlan (f : A → Charged (Option B)) : List A → Charged (List B)
  | [] => Charged.free []
  | x :: xs =>
    (f x).thenDo fun o => (filterMapPlan f xs).thenDo fun ys =>
      Charged.pay 3 (match o with | none => ys | some y => y :: ys)

/-- The charged filter is extensional in the callback values. -/
-- Sketch: Split the result of the first callback.
theorem filterMapPlan_value (f : A → Charged (Option B)) (xs : List A) :
    (filterMapPlan f xs).value = xs.filterMap (fun x => (f x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [filterMapPlan, Charged.thenDo_value, Charged.pay_value,
      List.filterMap_cons, ih]
    cases (f x).value <;> rfl

/-- Sum the callback costs and the constant loop charge. -/
-- Sketch: The emitted result is at most one cell.
theorem filterMapPlan_cost (f : A → Charged (Option B)) (xs : List A) :
    (filterMapPlan f xs).cost = (xs.map fun x => (f x).cost + 3).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [filterMapPlan, Charged.thenDo_cost, Charged.pay_cost, ih, List.map_cons, List.sum_cons]
    omega

/-- Filter using a charged predicate. -/
def filterPlan (f : A → Charged Bool) (xs : List A) : Charged (List A) :=
  filterMapPlan (fun x => (f x).map fun b => if b then some x else none) xs

/-- Erasure recovers the ordinary predicate filter. -/
-- Sketch: Identify the option test at every cell.
theorem filterPlan_value (f : A → Charged Bool) (xs : List A) :
    (filterPlan f xs).value = xs.filter (fun x => (f x).value) := by
  simp only [filterPlan, filterMapPlan_value, Charged.map_value]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, List.filter_cons, Charged.map_value]
    cases (f x).value <;> simp [ih]

/-- Filtering costs the callback charges and the same loop fee. -/
theorem filterPlan_cost (f : A → Charged Bool) (xs : List A) :
    (filterPlan f xs).cost = (xs.map fun x => (f x).cost + 3).sum := by
  simp only [filterPlan, filterMapPlan_cost, Charged.map_cost]

/-- Flatten charged child lists by a charged prepend per child. -/
def flatMapPlan (f : A → Charged (List B)) : List A → Charged (List B)
  | [] => Charged.free []
  | x :: xs =>
    (f x).thenDo fun ys => (flatMapPlan f xs).thenDo fun zs =>
      (appendPlan ys zs).thenDo fun out => Charged.pay 2 out

/-- The flattened list preserves both input and child ordering. -/
-- Sketch: Substitute the prepend value and apply induction.
theorem flatMapPlan_value (f : A → Charged (List B)) (xs : List A) :
    (flatMapPlan f xs).value = xs.flatMap (fun x => (f x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [flatMapPlan, appendPlan_value, ih]

/-- Account for the child callback, emitted cells, and loop control. -/
-- Sketch: Apply the exact prepend cost at each actual child.
theorem flatMapPlan_cost (f : A → Charged (List B)) (xs : List A) :
    (flatMapPlan f xs).cost =
      (xs.map fun x => (f x).cost + 2 * (f x).value.length + 2).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [flatMapPlan, Charged.thenDo_cost, Charged.pay_cost, appendPlan_cost,
      ih, List.map_cons, List.sum_cons]
    omega

/-- A uniform local fee bounds a complete filter scan. -/
-- Sketch: Sum the per-cell cost over the input list.
theorem filterMapPlan_cost_le (f : A → Charged (Option B)) (xs : List A)
    (fee : ℕ) (h : ∀ x, (f x).cost ≤ fee) :
    (filterMapPlan f xs).cost ≤ (fee + 3) * xs.length := by
  rw [filterMapPlan_cost]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    have := h x
    omega

/-- The same uniform fee bound applies to a predicate filter. -/
theorem filterPlan_cost_le (f : A → Charged Bool) (xs : List A)
    (fee : ℕ) (h : ∀ x, (f x).cost ≤ fee) :
    (filterPlan f xs).cost ≤ (fee + 3) * xs.length :=
  filterMapPlan_cost_le _ _ fee h

/-- A flattened scan can use a separate allowance at each input cell. -/
-- Sketch: Add the actual child charge bounds over the supplied list.
theorem flatMapPlan_cost_le (f : A → Charged (List B)) (xs : List A)
    (fee : A → ℕ)
    (h : ∀ x, (f x).cost + 2 * (f x).value.length + 2 ≤ fee x) :
    (flatMapPlan f xs).cost ≤ (xs.map fee).sum := by
  rw [flatMapPlan_cost]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h x
    omega

end Engine.Library
