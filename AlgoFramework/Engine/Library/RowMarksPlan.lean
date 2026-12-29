import Engine.Library.RowMarks
import Engine.Charged

/-!
# Charged row-local membership passes

A single scratch allocation supports every row. Both mark and clear
operations use one indexed fold over the corresponding input row.
Charge the callback according to its own represented plan.
-/

namespace Engine.RowMarks
open Engine

variable {n m : ℕ} {α : Type}

/-- One charged indexed write per row entry, with list-loop work. -/
def paintPlan (b : Bool) : List (Fin m) → Vector Bool m → Charged (Vector Bool m)
  | [], a => Charged.free a
  | i :: xs, a => (Charged.pay 2 (a.set i.val b)).thenDo (paintPlan b xs)

/-- The charged paint pass is the original indexed fold. -/
-- Sketch: Induct over the touched positions.
theorem paintPlan_value (b : Bool) (xs : List (Fin m)) (a : Vector Bool m) :
    (paintPlan b xs a).value = paint b xs a := by
  induction xs generalizing a with
  | nil => rfl
  | cons i xs ih => exact ih _

/-- Every touched position is charged exactly twice. -/
-- Sketch: Sum the constant-sized steps.
theorem paintPlan_cost (b : Bool) (xs : List (Fin m)) (a : Vector Bool m) :
    (paintPlan b xs a).cost = 2 * xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons i xs ih =>
    simp [paintPlan, ih, Nat.mul_succ]
    omega

/-- Form, evaluate and clear one membership row. -/
def stepPlan (r : Fin n → List (Fin m)) (f : Fin n → (Fin m → Bool) → Charged α)
    (i : Fin n) (state : Vector Bool m × Vector α n) :
    Charged (Vector Bool m × Vector α n) :=
  (paintPlan true (r i) state.1).thenDo fun marked =>
    (f i (fun j => marked[j.val])).thenDo fun y =>
      (paintPlan false (r i) marked).thenDo fun cleared =>
        Charged.pay 3 (cleared, state.2.set i.val y)

/-- The charged row callback is exactly the original row step. -/
-- Sketch: Substitute both paint values.
theorem stepPlan_value (r : Fin n → List (Fin m)) (f : Fin n → (Fin m → Bool) → Charged α)
    (i : Fin n) (s : Vector Bool m × Vector α n) :
    (stepPlan r f i s).value = step r (fun j marked => (f j marked).value) i s := by
  simp only [stepPlan, Charged.thenDo_value, Charged.pay_value, paintPlan_value, step]

/-- The row overhead consists of both paints and one result update. -/
-- Sketch: Apply the assumed callback budget at the actual marked array.
theorem stepPlan_cost (r : Fin n → List (Fin m)) (f : Fin n → (Fin m → Bool) → Charged α)
    (i : Fin n) (s : Vector Bool m × Vector α n) (fee : ℕ)
    (hf : ∀ b, (f i b).cost ≤ fee) :
    (stepPlan r f i s).cost ≤ 4 * (r i).length + fee + 3 := by
  have h := hf (fun j => (paintPlan true (r i) s.1).value[j.val])
  simp only [stepPlan, Charged.thenDo_cost, paintPlan_cost, Charged.pay_cost]
  omega

/-- Execute the same right fold as the row tabulation. -/
def foldPlan (r : Fin n → List (Fin m)) (f : Fin n → (Fin m → Bool) → Charged α) :
    List (Fin n) → (Vector Bool m × Vector α n) → Charged (Vector Bool m × Vector α n)
  | [], s => Charged.free s
  | i :: is, s => (foldPlan r f is s).thenDo (stepPlan r f i)

/-- The charged fold evaluates all callbacks in the original order. -/
-- Sketch: Induct on the index enumeration.
theorem foldPlan_value (r : Fin n → List (Fin m)) (f : Fin n → (Fin m → Bool) → Charged α)
    (is : List (Fin n)) (s : Vector Bool m × Vector α n) :
    (foldPlan r f is s).value = is.foldr (step r (fun j b => (f j b).value)) s := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [foldPlan, Charged.thenDo_value, stepPlan_value, ih, List.foldr_cons]

/-- The fold's cost is bounded by the sum of its row-specific charges. -/
-- Sketch: Apply the row bound after executing the tail.
theorem foldPlan_cost (r : Fin n → List (Fin m)) (f : Fin n → (Fin m → Bool) → Charged α)
    (is : List (Fin n)) (s : Vector Bool m × Vector α n) (fee : Fin n → ℕ)
    (hf : ∀ i b, (f i b).cost ≤ fee i) :
    (foldPlan r f is s).cost ≤
      (is.map (fun i => 4 * (r i).length + fee i + 3)).sum := by
  induction is with
  | nil => simp [foldPlan]
  | cons i is ih =>
    have h := stepPlan_cost r f i (foldPlan r f is s).value (fee i) (hf i)
    simp only [foldPlan, Charged.thenDo_cost, List.map_cons, List.sum_cons]
    omega

/-- Allocate shared scratch once and charge the actual row traversal. -/
def tabulatePlan (r : Fin n → List (Fin m)) (f : Fin n → (Fin m → Bool) → Charged α)
    (empty : α) : Charged (Vector α n) :=
  (Charged.pay (m + 2*n) (Vector.replicate m false, Vector.replicate n empty)).thenDo fun s =>
    (foldPlan r f (List.finRange n) s).map Prod.snd

/-- The charged result matches the existing row-array traversal. -/
-- Sketch: Unfold the allocation and substitute the fold value.
theorem tabulatePlan_value (r : Fin n → List (Fin m)) (f : Fin n → (Fin m → Bool) → Charged α)
    (empty : α) :
    (tabulatePlan r f empty).value = tabulate r (fun i b => (f i b).value) empty := by
  simp only [tabulatePlan, Charged.thenDo_value, Charged.pay_value, Charged.map_value,
    foldPlan_value, tabulate]

/-- The complete plan has a row-sum allowance and a single allocation. -/
-- Sketch: Sum the local bounds over all finite indices.
theorem tabulatePlan_cost (r : Fin n → List (Fin m)) (f : Fin n → (Fin m → Bool) → Charged α)
    (empty : α) (fee : Fin n → ℕ) (hf : ∀ i b, (f i b).cost ≤ fee i) :
    (tabulatePlan r f empty).cost ≤ m + 2*n + ∑ i, (4 * (r i).length + fee i + 3) := by
  have h := foldPlan_cost r f (List.finRange n)
    (Vector.replicate m false, Vector.replicate n empty) fee hf
  rw [Buckets.sum_finRange] at h
  simp only [tabulatePlan, Charged.thenDo_cost, Charged.pay_cost, Charged.pay_value, Charged.map_cost]
  omega

end Engine.RowMarks
