import Engine.Library.MergeSort.Plan
import Engine.Library.Buckets

/-!
# Charged array and vector materialization

Build an array by visiting a supplied list once and pushing into
a preallocated array. A finite vector tabulation uses its known
dimension, while freezing an arbitrary list first computes its length.
The callback itself carries a charged value.
-/

namespace Engine.Library

open Engine
open scoped BigOperators

variable {A B : Type}

/-- Execute one charged callback and one array insertion per input cell. -/
def arrayFillPlan (f : A → Charged B) : List A → Array B → Charged (Array B)
  | [], a => Charged.free a
  | x :: xs, a =>
      (f x).thenDo fun y =>
        (Charged.pay 2 (a.push y)).thenDo (arrayFillPlan f xs)

/-- The charged array traversal appends the callback's values in order. -/
-- Sketch: Induct over input positions and use the array push list view.
theorem arrayFillPlan_toList (f : A → Charged B) (xs : List A) (a : Array B) :
    (arrayFillPlan f xs a).value.toList = a.toList ++ xs.map (fun x => (f x).value) := by
  induction xs generalizing a with
  | nil => simp [arrayFillPlan]
  | cons x xs ih =>
    simp only [arrayFillPlan, Charged.thenDo_value, Charged.pay_value,
      ih, Array.toList_push, List.map_cons, List.append_assoc, List.singleton_append]

/-- The array traversal sums the callback's charges and two
indexed insertion/control operations per input cell. -/
-- Sketch: Sum the constant-size insertion fee by induction.
theorem arrayFillPlan_cost (f : A → Charged B) (xs : List A) (a : Array B) :
    (arrayFillPlan f xs a).cost = (xs.map fun x => (f x).cost).sum + 2 * xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [arrayFillPlan, Charged.thenDo_cost, Charged.pay_cost, ih,
      List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

/-- Materialize a vector of known size without requiring a dummy element. -/
def tabulatePlan {n : ℕ} (f : Fin n → Charged B) : Charged (Vector B n) :=
  let t := (Charged.pay (2 * n + 1) (Array.emptyWithCapacity n : Array B)).thenDo
    (arrayFillPlan f (List.finRange n))
  ⟨⟨t.value, by
    have h := arrayFillPlan_toList f (List.finRange n) (Array.emptyWithCapacity n)
    have hs := congrArg List.length h
    simpa [t, Array.emptyWithCapacity_eq] using hs⟩, t.cost + 1⟩

/-- The finite tabulation has exactly the standard Vector.ofFn value. -/
-- Sketch: Read its array list view and identify the finite enumeration.
theorem tabulatePlan_value {n : ℕ} (f : Fin n → Charged B) :
    (tabulatePlan f).value = Vector.ofFn (fun i => (f i).value) := by
  apply Vector.toList_inj.mp
  have h := arrayFillPlan_toList f (List.finRange n) (Array.emptyWithCapacity n)
  simpa [tabulatePlan, Vector.toList, Array.emptyWithCapacity_eq, Vector.toList_ofFn,
    List.finRange, List.map_ofFn, Function.comp_def] using h

/-- The known-size tabulation has a single allocation and enumeration,
plus the total charged callbacks and indexed insertions. -/
-- Sketch: Specialize the array fill charge to all finite indices.
theorem tabulatePlan_cost {n : ℕ} (f : Fin n → Charged B) :
    (tabulatePlan f).cost = 4 * n + 2 + ∑ i, (f i).cost := by
  simp only [tabulatePlan, Charged.thenDo_cost, Charged.pay_cost, Charged.pay_value,
    arrayFillPlan_cost, List.length_finRange, Buckets.sum_finRange]
  omega

/-- Freeze a list with an explicitly metered length pass, allocation,
and one charged array insertion per element. -/
def freezeListPlan (xs : List A) : Charged (Array A) :=
  (Method.listLengthPlan xs).thenDo fun n =>
    (Charged.pay (n + 1) (Array.emptyWithCapacity n : Array A)).thenDo
      (arrayFillPlan Charged.free xs)

/-- The frozen array has precisely the original list as its view. -/
-- Sketch: Apply the array fill theorem to the empty allocated array.
theorem freezeListPlan_value (xs : List A) : (freezeListPlan xs).value = xs.toArray := by
  apply Array.toList_inj.mp
  simp [freezeListPlan, arrayFillPlan_toList]

/-- The list length, allocation and indexed insertion passes are
linear in the supplied row length. -/
-- Sketch: Add the three actual metered traversals.
theorem freezeListPlan_cost (xs : List A) : (freezeListPlan xs).cost = 5 * xs.length + 2 := by
  simp [freezeListPlan, arrayFillPlan_cost]
  omega

end Engine.Library
