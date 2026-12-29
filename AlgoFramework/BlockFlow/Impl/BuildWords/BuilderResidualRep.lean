import BlockFlow.Impl.BuildWords.BuilderResiduals
import BlockFlow.Impl.BuildWords.BuilderFrameRep
import BlockFlow.Impl.BuildWords.BuilderCaps

/-! Actual frame projection into the three existing checked residual
batches. The source frame contains no residual values; the returned
tables are identified by the independent rational batch theorems. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
variable {n₀ m₀ J L K P D W V C₀ : Nat} (x : IpmIn ℚ n₀ m₀ J L K)

theorem balanceInput_pack :
    balanceInput (pack x C₀)=BalanceBatch.pack x C₀ := by
  have hs (v : Fin n₀) : Segments.size (BalanceBatch.segments x) v.val=(x.inc v).length := by
    unfold BalanceBatch.segments
    rw [Segments.size_encode (by simp [BalanceBatch.keyRows,v.isLt])]
    simp [BalanceBatch.keyRows]
  have he : (List.range m₀).map (balanceEdge (pack x C₀))=Balance.edgeTable x := by
    apply range_map_ofFn
    intro e
    simp [balanceEdge,edgeRecord,tail,head,flow,Balance.edgeRecord]
  have hh : (List.range n₀).map (balanceHeader (pack x C₀))=List.ofFn (BalanceBatch.rowHeader x) := by
    apply range_map_ofFn
    intro v
    unfold balanceHeader
    rw [vertex_pack]
    simp [vertexRecord,incidence,pack,BalanceBatch.rowHeader,hs v]
  change (C₀,((List.range m₀).map (balanceEdge (pack x C₀)),(BalanceBatch.segments x).2),
    n₀,(List.range n₀).map (balanceHeader (pack x C₀)))=_
  rw [he,hh]
  rfl

theorem capacityInput_pack :
    capacityInput (pack x C₀)=CapacityBatch.pack x C₀ := by
  have hh : (List.range m₀).map (capacityHeader (pack x C₀))=List.ofFn (CapacityBatch.rowHeader x) := by
    apply range_map_ofFn
    intro e
    simp [capacityHeader,edgeRecord,flow,slack,capacity,CapacityBatch.rowHeader]
  change (C₀,0,m₀,(List.range m₀).map (capacityHeader (pack x C₀)))=_
  rw [hh]
  rfl

theorem loadInput_pack :
    loadInput (pack x C₀)=LoadBatch.pack x C₀ := by
  have hs (j : Fin J) : Segments.size (LoadBatch.segments x) j.val=(x.members j).length := by
    unfold LoadBatch.segments
    rw [Segments.size_encode (by simp [LoadBatch.keyRows,j.isLt])]
    simp [LoadBatch.keyRows]
  have hf : (List.range m₀).map (flowWord (pack x C₀))=LoadBatch.flowTable x := by
    apply range_map_ofFn
    intro e
    simp [flowWord,edgeRecord,flow]
  have hh : (List.range J).map (loadHeader (pack x C₀))=List.ofFn (LoadBatch.rowHeader x) := by
    apply range_map_ofFn
    intro j
    unfold loadHeader
    rw [group_pack]
    simp [groupRecord,load,members,pack,LoadBatch.rowHeader,hs j]
  change (C₀,((List.range m₀).map (flowWord (pack x C₀)),(LoadBatch.segments x).2),
    J,(List.range J).map (loadHeader (pack x C₀)))=_
  rw [hf,hh]
  rfl

abbrev rawResidual {a : Nat} (f : Fin a→ℚ) : Residual := (1,List.ofFn (fun i => encode (f i)))

def sourceResiduals : Residuals :=
  (rawResidual (BalanceBatch.exactResidual x),rawResidual (CapacityBatch.exactResidual x),
    rawResidual (LoadBatch.exactResidual x))

theorem residualStage_pack (h : BuildRat.SourceWidth x P D W)
    (hi : ∀ v, (x.inc v).length≤2^W) (hj : ∀ j, (x.members j).length≤2^W)
    (hc : SufficientCap W V C₀) :
    residualStage (pack x C₀)=(pack x C₀,sourceResiduals x) := by
  have hc' : 2^(8*W+4)≤C₀ :=
    (Nat.pow_le_pow_right (by decide) (by omega)).trans hc.residual
  unfold residualStage balanceStage balanceRows capacityStage capacityRows loadStage loadRows
  rw [balanceInput_pack,capacityInput_pack,loadInput_pack,
    BalanceBatch.build_exact x h hi hc',CapacityBatch.build_exact x h hc.residual,
    LoadBatch.build_exact x h hj hc',AccTable.output_ofFn,AccTable.output_ofFn,AccTable.output_ofFn]
  rfl

end BlockFlow.Impl.BuildWords.BuilderFrame
