import BlockFlow.Impl.Layout.Index
import Engine.Library.SparseScatterPlan
import Engine.Library.InverseFiberPlan

/-!
# Charged static IPM incidence and group indices

Build the static indexing layout through actual indexed scatters,
a group-size pass, and the represented inverse lookup. Only the
original two endpoints of each edge and its group/block records
are visited. No dense incidence or matrix table is constructed.
-/

namespace BlockFlow.Impl.Layout
open Engine Engine.Library

variable {n m J K : ℕ}

/-- Actual charged preparation of all static index fields. -/
def indexPlan (tail head : Fin m → Fin n) (group : Fin m → Fin J)
    (block : Fin J → Fin K) (hb : Function.Surjective block) : Charged (Index n m J K) :=
  let inc := Buckets.transposePlan (fun e => [tail e, head e])
  let gs := Fibers.rowsPlan group
  let sizes := Fibers.sizesPlan gs.value
  let inverse := Fibers.inversePlan block hb
  ⟨⟨inc.value, gs.value, sizes.value, inverse.value⟩,
    inc.cost + gs.cost + sizes.cost + inverse.cost + 1⟩

/-- The charged index preparation has exactly the existing layout value. -/
-- Sketch: Substitute the checked scatter, length and inverse table results.
theorem indexPlan_value (tail head : Fin m → Fin n) (group : Fin m → Fin J)
    (block : Fin J → Fin K) (hb : Function.Surjective block) :
    (indexPlan tail head group block hb).value = build tail head group block hb := by
  simp only [indexPlan, Buckets.transposePlan_value, Fibers.rowsPlan_value,
    Fibers.sizesPlan_value, Fibers.inversePlan_value, build]

/-- Preparation time is linear in the original graph, group and
block dimensions, including the actual list-length traversals.
The incidence transpose sees exactly two records per edge. -/
-- Sketch: Sum the explicit scatter and inverse bounds, using the
-- group-fiber total-size theorem to price its list-length pass.
theorem indexPlan_cost (tail head : Fin m → Fin n) (group : Fin m → Fin J)
    (block : Fin J → Fin K) (hb : Function.Surjective block) :
    (indexPlan tail head group block hb).cost ≤ n + 24 * m + 13 * J + 7 * K + 5 := by
  have hi := Buckets.transposePlan_cost (fun e => [tail e, head e])
  simp only [List.length_cons, List.length_nil, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin] at hi
  change (Buckets.transposePlan (fun e => [tail e, head e])).cost ≤ n + 3*m + 6 * (m*2) at hi
  have hs := Fibers.size_le group
  simp only [indexPlan, Fibers.rowsPlan_cost, Fibers.sizesPlan_cost, Fibers.inversePlan_cost,
    Fibers.rowsPlan_value]
  omega

end BlockFlow.Impl.Layout
