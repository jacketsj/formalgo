import BlockFlow.Impl.Fair.RowWork
import BlockFlow.Impl.PackedGraph.Correct
import BlockFlow.Gen.BinaryRounding.IntegerPlan
import BlockFlow.Approx.AuxDefs

/-!
# Represented auxiliary graph and row preprocessing

Prepare the three terminal-edge blocks and original packed endpoints
once for both fair callbacks. The existing row-array representation
supplies the vertex rows; an incidence scatter and row-local scan
produce the sparse crossing-edge lists.
-/

namespace BlockFlow.Impl.Fair

open Engine Engine.Library BlockFlow.Gen BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.IncidentPack BlockFlow.Approx BlockFlow.Impl.PackedGraph Finset

variable {V : Type} {n m a k l : ℕ}

/-- Stored auxiliary endpoints, built by two explicit edge scans. -/
def packedAuxPlan (d : Data V n m a k l) :
    Charged (Euler.Input (k + 3) (l + (k + (k + k)))) :=
  let G := auxGraph d.geometry.graph
  (vectorPlan (fun e => Charged.pay 1 (G.tail e)) (Fin.natAdd k 0)).thenDo fun tail =>
    (vectorPlan (fun e => Charged.pay 1 (G.head e)) (Fin.natAdd k 0)).thenDo fun head =>
      Charged.pay (l + (k + (k + k)) + 1)
        ⟨tail, head, Vector.replicate _ true⟩

/-- Both graph endpoint arrays equal the auxiliary graph. -/
-- Sketch: The charged finite fills materialize each endpoint exactly.
theorem packedAuxPlan_graph (d : Data V n m a k l) :
    storedGraph (packedAuxPlan d).value = auxGraph d.geometry.graph := by
  unfold packedAuxPlan
  simp only [Charged.thenDo_value, Charged.pay_value, vectorPlan_value]
  simp [storedGraph, Euler.Input.graph]

/-- Two charged vector fills and the enabled mask allocation. -/
-- Sketch: Each endpoint lookup costs one, so its fill has fee four per edge.
theorem packedAuxPlan_cost (d : Data V n m a k l) :
    (packedAuxPlan d).cost ≤ 9 * (l + (k + (k + k))) + 1 := by
  let G := auxGraph d.geometry.graph
  have ht := vectorPlan_cost_le (fun e => Charged.pay 1 (G.tail e))
    (Fin.natAdd k 0) (fee := 1) (fun _ => le_rfl)
  have hh := vectorPlan_cost_le (fun e => Charged.pay 1 (G.head e))
    (Fin.natAdd k 0) (fee := 1) (fun _ => le_rfl)
  simp only [packedAuxPlan, Charged.thenDo_cost, Charged.pay_cost]
  change (vectorPlan (fun e => Charged.pay 1 (G.tail e)) _).cost +
    ((vectorPlan (fun e => Charged.pay 1 (G.head e)) _).cost +
      (l + (k + (k + k)) + 1)) ≤ _
  omega

/-- Use the actual stored row count and list vectors, and preprocess
crossings in the represented auxiliary endpoint graph. -/
def packedRowData (d : Data V n m a k l) :
    RowData (k + 3) (l + (k + (k + k))) d.rowCount :=
  let G := storedGraph (packedAuxPlan d).value
  RowData.make G (Incidence.make G) d.rows

/-- Row preprocessing with an arbitrary representation length cast. -/
-- Sketch: Eliminate the dimension equality and apply the checked sparse
-- row-construction theorem.
theorem rowMake_rep_cast {j b L : ℕ} (G : Digraph j b)
    (inc : Incidence G) {cuts : List (Finset (Fin j))}
    (rs : Vector (List (Fin j)) L) (hL : cuts.length = L)
    (h : BlockFlow.Impl.Layout.Rows cuts (rs.cast hL.symm)) :
    (RowData.make G inc rs).Rep G cuts hL := by
  subst L
  exact RowData.make_rep G inc rs h

/-- The represented packed family survives crossing-index preparation. -/
-- Sketch: The packed layout proof validates the same stored rows, and
-- the generic row theorem accounts for every emitted crossing.
theorem packedRowData_rep {G : Digraph n m} {A : Finset (Fin n)}
    {d : Data V n m a k l} {p : IncidentPack G A k l} {P : Fin n → ℕ}
    {c : Fin m → V} {cuts : List (Finset (Fin n))} {L : ℕ}
    (h : Rep p d P c cuts L) :
    (packedRowData d).Rep (storedGraph (packedAuxPlan d).value) d.cuts d.cuts_length := by
  exact rowMake_rep_cast _ _ d.rows d.cuts_length h.rowRep

end BlockFlow.Impl.Fair
