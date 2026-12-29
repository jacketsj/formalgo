import Engine.Library.ArrayPlan
import Engine.Library.ForwardBuckets
import Engine.Library.IndexRows

/-!
# Charged row reversal and variable-length array packing

Close open buckets by reversing each actual list once. Freeze each
row into an indexed array using the checked charged length,
allocation and insertion scans. Materialize the outer vector
without any extra searches or dummy elements.
-/

namespace Engine.Library
open Engine

variable {A : Type}

/-- Reverse the supplied list onto an accumulator with charged cons steps. -/
def reverseListPlan : List A → List A → Charged (List A)
  | [], a => Charged.free a
  | x :: xs, a => (Charged.pay 2 (x :: a)).thenDo (reverseListPlan xs)

/-- The charged list reversal computes the standard reverse onto a suffix. -/
-- Sketch: Induct over the list and associate append.
theorem reverseListPlan_value (xs a : List A) :
    (reverseListPlan xs a).value = xs.reverse ++ a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [reverseListPlan, Charged.thenDo_value, Charged.pay_value, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

/-- Every list cell is visited exactly once by charged reversal. -/
-- Sketch: Sum the constant-size cons fee.
theorem reverseListPlan_cost (xs a : List A) :
    (reverseListPlan xs a).cost = 2 * xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [reverseListPlan, Charged.thenDo_cost, Charged.pay_cost,
      ih, List.length_cons, Nat.mul_succ]
    omega

end Engine.Library

namespace Engine.Buckets

open Engine Engine.Library

variable {n : ℕ} {α : Type}

/-- Materialize the forward form of the actual bucket-head array. -/
def closePlan (a : Vector (List α) n) : Charged (Vector (List α) n) :=
  tabulatePlan (fun i => reverseListPlan (row a i) [])

/-- The charged close returns the original physical forward rows. -/
-- Sketch: Each finite slot receives the exact reversed list.
theorem closePlan_value (a : Vector (List α) n) :
    (closePlan a).value = close a := by
  simp only [closePlan, tabulatePlan_value, reverseListPlan_value, List.append_nil, close]
  apply Vector.ext
  intro i hi
  simp [row]

/-- Closing all rows pays only their actual list volume and
one known-size outer materialization. -/
-- Sketch: Sum the exact reversal costs over finite row indices.
theorem closePlan_cost (a : Vector (List α) n) :
    (closePlan a).cost = 4 * n + 2 + 2 * size a := by
  simp only [closePlan, tabulatePlan_cost, reverseListPlan_cost, size, Finset.mul_sum]

end Engine.Buckets

namespace Engine.IndexRows

open Engine Engine.Library

variable {n : ℕ} {α : Type}

/-- Freeze every supplied list into an indexed array, charging both
the outer row table and all individually sized arrays. -/
def packPlan (r : Fin n → List α) : Charged (Table α n) :=
  tabulatePlan (fun i => freezeListPlan (r i))

/-- The charged row packing agrees with the existing indexed representation. -/
-- Sketch: Each known outer index receives the exact frozen list array.
theorem packPlan_value (r : Fin n → List α) :
    (packPlan r).value = pack r := by
  simp only [packPlan, tabulatePlan_value, freezeListPlan_value, pack]

/-- Packing charges one outer table and all inner row entries. -/
-- Sketch: Sum the exact list packing charges.
theorem packPlan_cost (r : Fin n → List α) :
    (packPlan r).cost = 6 * n + 2 + 5 * ∑ i, (r i).length := by
  simp only [packPlan, tabulatePlan_cost, freezeListPlan_cost,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  change 4 * n + 2 + (5 * ∑ i, (r i).length + n * 2) = _
  omega

end Engine.IndexRows
