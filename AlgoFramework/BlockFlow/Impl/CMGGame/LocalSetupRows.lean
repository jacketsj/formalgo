import BlockFlow.Impl.CMGGame.LocalGeometryExact
import BlockFlow.Impl.Fair.Rows
import Engine.RationalSegmentData

/-! The physical crossing tables agree in order with the
original represented fair-row preprocessing, while retaining
the exact materialized local geometry. -/
namespace BlockFlow.Impl.CMGGame.LocalSetupWords

open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open BlockFlow.Gen.IncidentPack BlockFlow.Approx
open BlockFlow.Impl.CMGPrep NaturalDegree BlockFlow.Impl.Fair

variable {n₀ m₀ a k l L : Nat}
variable (c : Control) (d : BlockFlow.Gen.IncidentPack.Materialized ℚ n₀ m₀ a k l)
    (rs : Vector (List (Fin (k+3))) L)
local notation "I" => sourceInput c d rs

variable {v e : Nat} (G : Digraph v e)

theorem boundary_source (r : List (Fin v)) :
    OrderedCrossings.boundary G.tail G.head r =
      (crossingRow G (Incidence.make G) r (fun v => decide (v∈r))).map Fin.val := by
  unfold OrderedCrossings.boundary crossingRow
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro j hj
  unfold OrderedCrossings.chunk crossingChunk OrderedCrossings.outgoing OrderedCrossings.incoming
    Incidence.outgoing Incidence.incoming
  simp only [Incidence.make,Fibers.row_eq]
  simp

private theorem vector_rows {v L : Nat} (rs : Vector (List (Fin v)) L) :
    rs.toList=List.ofFn (Buckets.row rs) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [Buckets.row]

theorem shared_rows :
    let G := auxGraph d.graph
    let rows := RowData.make G (Incidence.make G) rs
    shared I=(NaturalIncidence.Endpoint.finiteInput G.tail G.head,
      PrependSegment.pack (SegmentSums.keys (Buckets.row rows.vertices)),
      PrependSegment.pack (SegmentSums.keys (Buckets.row rows.edges))) := by
  let G := auxGraph d.graph
  let R := RowData.make G (Incidence.make G) rs
  have ht : tableInput I=OrderedCrossings.sourceInput G.tail G.head rs.toList := by
    unfold tableInput OrderedCrossings.sourceInput OrderedCrossings.memberRows
    rw [auxiliary_source]
    rfl
  have hv : OrderedCrossings.memberRows rs.toList=SegmentSums.keys (Buckets.row R.vertices) := by
    rw [vector_rows]
    simp [OrderedCrossings.memberRows,SegmentSums.keys,R,RowData.make,List.map_ofFn]
    rfl
  have he : rs.toList.map (OrderedCrossings.boundary G.tail G.head)=
      SegmentSums.keys (Buckets.row R.edges) := by
    rw [vector_rows,List.map_ofFn]
    unfold SegmentSums.keys
    congr 1
    funext j
    change OrderedCrossings.boundary G.tail G.head (Buckets.row rs j)=_
    rw [boundary_source]
    change _ = List.map Fin.val ((RowMarks.tabulate (Buckets.row rs)
      (fun i flags => crossingRow G (Incidence.make G) (Buckets.row rs i) flags)
      ([] : List (Fin (l+(k+(k+k))))))[j.val])
    rw [RowMarks.get_tabulate]
  unfold shared
  rw [auxiliary_source,ht,OrderedCrossings.output_source,hv,he]
  simp only [convertTables,SegmentLayout.unpack_encode]
  rfl

/-- On the actual materialized local graph and member lists,
both sparse tables and every common-grid capacity are exact. -/
theorem output_rows (u : Fin l → Nat) (hD : 0<D c)
    (hc : ∀ e, d.cap e=numValue (D c) (u e)) :
    let G := auxGraph d.graph
    let rows := RowData.make G (Incidence.make G) rs
    output I=(c,NaturalWeightsWords.source d.graph (D c) u d.labels (fun v => on v a),
      NaturalIncidence.Endpoint.finiteInput G.tail G.head,
      PrependSegment.pack (SegmentSums.keys (Buckets.row rows.vertices)),
      PrependSegment.pack (SegmentSums.keys (Buckets.row rows.edges))) := by
  unfold output
  rw [graph_source c d rs u hD hc,shared_rows]
  rfl

end BlockFlow.Impl.CMGGame.LocalSetupWords
