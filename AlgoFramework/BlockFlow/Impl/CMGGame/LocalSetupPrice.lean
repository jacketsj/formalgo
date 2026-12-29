import BlockFlow.Impl.CMGGame.LocalSetupRows
import BlockFlow.Impl.Fair.RowWork

/-! The compact setup's actual stable incidence grouping and sparse
boundary join charge only membership volume and traversed incidences,
using logarithmic radix keys. This source price has no original-graph
scan. -/

namespace BlockFlow.Impl.CMGGame.LocalSetupWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open BlockFlow.Gen.IncidentPack BlockFlow.Approx BlockFlow.Impl.Fair

variable {n₀ m₀ a k l L : Nat} (c : Control)
    (d : BlockFlow.Gen.IncidentPack.Materialized ℚ n₀ m₀ a k l)
    (rs : Vector (List (Fin (k+3))) L)

/-- Physical setup fee in terms of the actual directed incidence
visits of its represented local row lists. -/
theorem setup_price :
    let G := auxGraph d.graph
    work (sourceInput c d rs)=
      16*l+33*k+26+
        (OrderedIncidence.work (OrderedIncidence.finiteInput G.tail G.head)+2+
          ((L*((k+3)+1)).log2+1)*(5*(rs.toList.flatten.length+OrderedCrossings.visits G.tail G.head rs.toList)+18)+
          40*(rs.toList.flatten.length+OrderedCrossings.visits G.tail G.head rs.toList)+20*L+120)+6*L+11 := by
  let G := auxGraph d.graph
  have ht : tableInput (sourceInput c d rs)=OrderedCrossings.sourceInput G.tail G.head rs.toList := by
    unfold tableInput OrderedCrossings.sourceInput OrderedCrossings.memberRows
    rw [auxiliary_source]; rfl
  unfold work
  rw [ht,OrderedCrossings.work_source]
  simp [sourceInput,prepareWork,n,m,BlockFlow.Impl.PackedGraph.ParentWords.materializedWords]
  rfl

-- Sketch: For the represented cut rows, the actual flattened
-- membership count is exactly the sparse row data's vertex volume.
theorem member_volume :
    rs.toList.flatten.length=(RowData.make (auxGraph d.graph) (Incidence.make (auxGraph d.graph)) rs).vertexSize := by
  rw [List.length_flatten]
  unfold RowData.vertexSize RowData.make
  change (rs.toList.map List.length).sum=_
  rw [show rs.toList=List.ofFn (Buckets.row rs) by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp [Buckets.row],List.map_ofFn,List.sum_ofFn]
  rfl

-- Sketch: The physical boundary scan's outgoing and incoming
-- counts coincide with those of the represented graph incidence.
theorem incidence_volume :
    let G := auxGraph d.graph
    OrderedCrossings.visits G.tail G.head rs.toList=(RowData.make G (Incidence.make G) rs).incidenceVisits (Incidence.make G) := by
  let G := auxGraph d.graph
  unfold OrderedCrossings.visits RowData.incidenceVisits RowData.make
  change ((rs.toList.map _).sum)=_
  rw [show rs.toList=List.ofFn (Buckets.row rs) by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp [Buckets.row],List.map_ofFn,List.sum_ofFn]
  simp only [OrderedCrossings.outgoing,OrderedCrossings.incoming,Incidence.outgoing,Incidence.incoming,Incidence.make,Fibers.row_eq]
  rfl

-- Sketch: Radix incidence keys are bounded by the product of
-- vertex and incidence dimensions plus one source position.
theorem incidence_price {n m b : Nat} (f g : Fin m → Fin n)
    (hb : (n*(2*m+1)+2*m).log2≤b) :
    OrderedIncidence.work (OrderedIncidence.finiteInput f g)≤100*(b+1)*(n+m+1) := by
  unfold OrderedIncidence.work NaturalIncidence.work Radix.work Radix.bits
    NaturalIncidence.len NaturalIncidence.bound NaturalIncidence.radix OrderedIncidence.keys
    OrderedIncidence.finiteInput
  simp only [NaturalIncidence.Endpoint.finiteInput,NaturalIncidence.len,List.length_map,List.length_range]
  change ((n*(2*m+1)+2*m).log2+1)*(5*(2*m)+18)+3*(2*m)+11+10*(2*m)+2*n+24+12*m+12≤_
  calc
    _ ≤ (b+1)*(5*(2*m)+18)+3*(2*m)+11+10*(2*m)+2*n+24+12*m+12 := by
      have h := Nat.mul_le_mul_right (5*(2*m)+18) (Nat.add_le_add_right hb 1)
      omega
    _ ≤ _ := by nlinarith [Nat.zero_le (b*n),Nat.zero_le (b*m)]

end BlockFlow.Impl.CMGGame.LocalSetupWords
