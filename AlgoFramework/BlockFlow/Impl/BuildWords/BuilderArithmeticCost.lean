import BlockFlow.Impl.BuildWords.BuilderCutCost
import BlockFlow.Impl.BuildWords.BuilderColumnsRep
import BlockFlow.Impl.BuildWords.BuilderCoefficientRep

/-! Costs of the fixed register tapes, measured at the original sparse
source. The number of tape rows is the actual coordinate, column or
entry count; the cap controls only the scalar arithmetic price. -/
namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords Engine.Library Engine.Library.FlatRuns BlockFlow.Spec BlockFlow.Gen

variable {n₀ m₀ J L K C₀ : Nat} (x : IpmIn ℚ n₀ m₀ J L K)

theorem coefficientWork_pack_le :
    coefficientWork (pack x C₀) ≤ 40*sourceSpan x*scalarFee C₀ := by
  unfold coefficientWork CoefficientBatch.work RegisterBatch.buildWork
  change Guard.work (C₀,0,zero,zero)+3*(m₀+(m₀+J))+8+
    (3*10+4+(19+1)+(m₀+(m₀+J)+1)+1+(m₀+(m₀+J))*
      (2*19+3+10*(Guard.work (C₀,0,zero,zero)+4)+3+5)+3) ≤ _
  unfold sourceSpan scalarFee
  nlinarith

theorem columnWork_source_le :
    columnWork (sourceCuts x C₀) ≤ 20*sourceSpan x*scalarFee C₀ := by
  unfold columnWork
  rw [columnInput_pack]
  unfold ColumnBatch.work NormalizeBatch.work RegisterBatch.buildWork ColumnBatch.prepare
  have hc : ColumnBatch.count (ColumnBatch.pack x (BalanceBatch.exactResidual x)
      (CapacityBatch.exactResidual x) (LoadBatch.exactResidual x) C₀) = L+J := by
    simp [ColumnBatch.count,ColumnBatch.cuts,ColumnBatch.groups,ColumnBatch.pack]
  simp only [hc]
  change 3*J+6+(3*(L+J)+6+(3*3+4+(7+1)+(L+J+1)+1+
    (L+J)*(2*7+3+3*(Guard.work (C₀,0,zero,zero)+4)+3+5)+3)) ≤ _
  unfold sourceSpan scalarFee
  nlinarith

private theorem recordVolume :
    RecordBatch.volume (RecordBatch.pack x (BalanceBatch.exactResidual x)
      (CapacityBatch.exactResidual x) (LoadBatch.exactResidual x) C₀) = crossingCells x := by
  unfold RecordBatch.volume RecordBatch.expandInput RecordBatch.rowQueries RecordBatch.pack
  rw [show (Segments.encode (CutCrossingRep.crossingTags x)).1.length =
      (CutCrossingRep.crossingTags x).length from by simp]
  have hq : (List.range (CutCrossingRep.crossingTags x).length).map (fun i => (i,i)) =
      Expand.rowQueries (CutCrossingRep.crossingTags x) 0 := by simp [Expand.rowQueries]
  rw [hq]
  change Expand.volume (RecordBatch.tagBase m₀, Segments.encode (CutCrossingRep.crossingTags x),
    Expand.rowQueries (CutCrossingRep.crossingTags x) 0) = crossingCells x
  rw [Expand.volume_rows]
  unfold crossingCells
  simp [Segments.encode_length,List.length_flatten]

theorem recordWork_source_le :
    recordWork (sourceNormalized x C₀) ≤ 60*sourceSpan x*scalarFee C₀ := by
  let y := RecordBatch.pack x (BalanceBatch.exactResidual x)
      (CapacityBatch.exactResidual x) (LoadBatch.exactResidual x) C₀
  have hv : RecordBatch.volume y = crossingCells x := recordVolume x
  have hc : RecordBatch.count (RecordBatch.expanded y) = crossingCells x+m₀+J := by
    unfold RecordBatch.count
    rw [RecordBatch.expanded_length,hv]
    simp [y,RecordBatch.expanded,RecordBatch.pack,RecordBatch.groupCount,RecordBatch.blockTable]
  have hl : y.2.2.2.1.1.length = L := by simp [y,RecordBatch.pack,CutCrossingRep.crossingTags]
  have hcap : (RecordBatch.prepare (RecordBatch.expanded y)).1.1=C₀ := rfl
  have hlen : (RecordBatch.prepare (RecordBatch.expanded y)).1.2.2.1=
      RecordBatch.count (RecordBatch.expanded y) := rfl
  unfold recordWork
  rw [recordInput_pack]
  change 9*m₀+3*J+14+RecordBatch.work y ≤ _
  unfold RecordBatch.work RecordBatch.arithmeticWork RatioAbsBatch.work RegisterBatch.buildWork
  rw [hv,hl,hcap,hlen,hc]
  have hb := crossingCells_le x
  unfold sourceSpan scalarFee
  nlinarith

end BlockFlow.Impl.BuildWords.BuilderFrame
