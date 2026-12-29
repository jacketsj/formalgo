import Engine.Library.FiberPlan
import Engine.Library.ArrayPlan

/-!
# Charged inverse lookup and fiber-size tables

Construct the inverse of a surjective finite key map from the actual
stable fiber buckets. The existing nonempty certificate allows a
head lookup without a dummy value or a linear search. Group-size
tables charge each bucket's list-length traversal.
-/

namespace Engine.Fibers
open Engine Engine.Library

variable {n m : ℕ}

/-- Materialize one natural length for each existing fiber bucket. -/
def sizesPlan (a : Vector (List (Fin n)) m) : Charged (Vector ℕ m) :=
  tabulatePlan (fun i => Method.listLengthPlan (Buckets.row a i))

/-- The charged size pass is the existing vector map. -/
-- Sketch: Each finite entry is the exact length of the bucket.
theorem sizesPlan_value (a : Vector (List (Fin n)) m) :
    (sizesPlan a).value = a.map List.length := by
  simp only [sizesPlan, tabulatePlan_value, Method.listLengthPlan_value]
  apply Vector.ext
  intro i hi
  simp [Buckets.row]

/-- The measured size pass is linear in its bucket heads and payload. -/
-- Sketch: Sum the individual list-length charges.
theorem sizesPlan_cost (a : Vector (List (Fin n)) m) :
    (sizesPlan a).cost = 5 * m + 2 + 2 * Buckets.size a := by
  simp only [sizesPlan, tabulatePlan_cost, Method.listLengthPlan_cost,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Buckets.size]
  change 4 * m + 2 + (2 * ∑ i, (Buckets.row a i).length + m * 1) = _
  omega

/-- Build an inverse lookup table from the already charged fiber scatter,
using only the first stored element in each nonempty bucket. -/
def inversePlan (key : Fin n → Fin m) (hb : Function.Surjective key) :
    Charged (Vector (Fin n) m) :=
  let a := rowsPlan key
  let z := tabulatePlan fun i =>
    Charged.pay 2 ((Buckets.row a.value i).head (by
      rw [rowsPlan_value]
      exact nonempty key hb i))
  ⟨z.value, a.cost + z.cost⟩

/-- The charged inverse is the existing fiber inverse table. -/
-- Sketch: Substitute the exact scatter and finite tabulation values.
theorem inversePlan_value (key : Fin n → Fin m) (hb : Function.Surjective key) :
    (inversePlan key hb).value = inverse key hb := by
  simp only [inversePlan, tabulatePlan_value, Charged.pay_value, inverse, rowsPlan_value]

/-- Constructing the inverse charges the input scatter and one
constant-size head lookup per destination slot. -/
-- Sketch: Add the known-size materialization cost.
theorem inversePlan_cost (key : Fin n → Fin m) (hb : Function.Surjective key) :
    (inversePlan key hb).cost = 7 * n + 7 * m + 2 := by
  simp only [inversePlan, rowsPlan_cost, tabulatePlan_cost, Charged.pay_cost,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  change m + 7 * n + (4 * m + 2 + m * 2) = _
  omega

end Engine.Fibers
