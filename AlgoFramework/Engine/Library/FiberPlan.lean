import Engine.Library.Fibers
import Engine.Charged

/-!
# Charged indexed singleton scatter

A fiber table is the sparse transpose of singleton rows. Each input
position performs one constant-size indexed bucket operation. Charge
the bucket allocation and the enumeration of all input positions.
-/

namespace Engine.Fibers
open Engine

variable {n m : ℕ}

/-- Insert one record per supplied position in stable order. -/
def foldPlan (key : Fin n → Fin m) : List (Fin n) → Vector (List (Fin n)) m →
    Charged (Vector (List (Fin n)) m)
  | [], a => Charged.free a
  | i :: is, a => (foldPlan key is a).thenDo fun b =>
      Charged.pay 6 (Buckets.fresh (key i, i) b)

/-- The charged scatter has the same value as the stable transpose fold. -/
-- Sketch: Induct on the input positions.
theorem foldPlan_value (key : Fin n → Fin m) (is : List (Fin n))
    (a : Vector (List (Fin n)) m) :
    (foldPlan key is a).value = (is.map fun i => (key i, i)).foldr Buckets.fresh a := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [foldPlan, Charged.thenDo_value, Charged.pay_value, ih,
      List.map_cons, List.foldr_cons]

/-- The charge sums six operations per visited position. -/
-- Sketch: Induct on the supplied positions.
theorem foldPlan_cost (key : Fin n → Fin m) (is : List (Fin n))
    (a : Vector (List (Fin n)) m) :
    (foldPlan key is a).cost = 6 * is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [foldPlan, Charged.thenDo_cost, Charged.pay_cost, ih, List.length_cons, Nat.mul_succ]

/-- Allocate the fiber table and enumerate each input position once. -/
def rowsPlan (key : Fin n → Fin m) : Charged (Vector (List (Fin n)) m) :=
  (Charged.pay (m + n) (Vector.replicate m [])).thenDo (foldPlan key (List.finRange n))

/-- The charged fiber table is the existing represented singleton transpose. -/
-- Sketch: Singleton transpose records are just the key/position pairs.
theorem rowsPlan_value (key : Fin n → Fin m) :
    (rowsPlan key).value = rows key := by
  simp only [rowsPlan, Charged.thenDo_value, Charged.pay_value, foldPlan_value,
    rows, Buckets.transpose, Buckets.collect, Buckets.entries, List.map_cons, List.map_nil]
  congr 1
  induction List.finRange n with
  | nil => rfl
  | cons i is ih => simp [ih]

/-- The actual table construction uses a single allocation and stable scatter. -/
-- Sketch: Specialize the charged fold to the complete enumeration.
theorem rowsPlan_cost (key : Fin n → Fin m) :
    (rowsPlan key).cost = m + 7 * n := by
  simp only [rowsPlan, Charged.thenDo_cost, Charged.pay_cost, foldPlan_cost, List.length_finRange]
  omega

end Engine.Fibers
