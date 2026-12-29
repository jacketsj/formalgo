import Engine.Library.SparseScatterPlan

/-!
# Charged stable scatter retaining duplicates

Fused row tagging and bucket insertion, with all input occurrences
retained. Use one destination head vector and a bounded number of
local operations per inspected list cell.
-/

namespace Engine.Buckets

open Engine

variable {n m : ℕ}

/-- Scatter the supplied row keys while storing their source labels. -/
def buildRowsPlan (r : Fin n → List (Fin m)) :
    Charged (Vector (List (Fin n)) m) :=
  (Charged.pay m (Vector.replicate m [])).thenDo
    (scatterRowsPlan r (fun i j z => Charged.pay 4 (put (j,i) z)))

/-- The fused scatter agrees with the stable tagged-record build. -/
-- Sketch: Fuse the two right folds over the row and key lists.
theorem buildRowsPlan_value (r : Fin n → List (Fin m)) :
    (buildRowsPlan r).value = build (entries r) := by
  simp only [buildRowsPlan, Charged.thenDo_value, Charged.pay_value,
    scatterRowsPlan_value, foldRows_tagged, build, entries]

/-- The destination allocation, row visits and actual list records
give the full charge. -/
-- Sketch: Apply the constant local insertion charge.
theorem buildRowsPlan_cost (r : Fin n → List (Fin m)) :
    (buildRowsPlan r).cost ≤ m + 3 * n + 4 * ∑ i, (r i).length := by
  have h := scatterRowsPlan_cost r (fun i j z => Charged.pay 4 (put (j,i) z))
    (Vector.replicate m []) 4 (fun _ _ _ => le_rfl)
  simp only [buildRowsPlan, Charged.thenDo_cost, Charged.pay_cost, Charged.pay_value]
  omega

end Engine.Buckets
