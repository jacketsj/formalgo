import BlockFlow.Impl.BuildWords.BuilderResidualCost
import BlockFlow.Impl.BuildWords.CutNumeratorBatchBounds

/-! Actual source-volume bounds for guarded cut numerator and width
summations. The ordered crossing stream has no more occurrences
than the sparse candidate expansion. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords Engine.Library BlockFlow.Spec BlockFlow.Gen
variable {n₀ m₀ J L K P D W V C₀ : Nat} (x : IpmIn ℚ n₀ m₀ J L K)

def crossingCells : Nat := (Segments.encode (CutCrossingRep.crossingTags x)).2.length

theorem crossingCells_le : crossingCells x≤2*Point.volume x := by
  have hc := crossingCandidateVolume_le (C₀ := 0) x
  rw [crossingCandidateVolume] at hc
  apply le_trans _ hc
  unfold crossingCells
  rw [Segments.encode_length]
  simp only [CutCrossingRep.crossingTags,List.map_ofFn,Function.comp_def,List.length_map,List.sum_ofFn]
  apply Finset.sum_le_sum
  intro k _
  unfold CutCrossingRep.crossingEvents CutEvents.crossings
  exact List.length_filter_le _ _

theorem entries_length : (RecordSpecs.entries x).length=crossingCells x+m₀+J := by
  unfold RecordSpecs.entries crossingCells RecordSpecs.cutEntries
  rw [List.length_append,List.length_append,List.length_flatMap,Segments.encode_length]
  simp [List.length_ofFn,Function.comp_def,CutCrossingRep.crossingTags,
    List.map_ofFn,List.sum_ofFn,Buckets.sum_finRange]

theorem entries_length_le : (RecordSpecs.entries x).length≤2*sourceSpan x := by
  rw [entries_length]
  have hc := crossingCells_le x
  unfold sourceSpan
  omega

private theorem numeratorWork_le :
    numeratorWork (pack x C₀,sourceResiduals x)≤10*sourceSpan x*scalarFee C₀ := by
  unfold numeratorWork
  rw [numeratorInput_pack,CutNumeratorBatch.work_pack]
  have htop := topologyWork_pack_le (C₀ := C₀) x
  have hv : VertexNumerator.volume x=Build.incidenceVolume x := by
    simp [VertexNumerator.volume,Build.incidenceVolume,List.sum_ofFn]
  have hn : SegmentSums.count x.cuts=∑ k, (x.cuts k).length := by simp [SegmentSums.count,List.sum_ofFn]
  rw [hv,hn]
  have hm := cutMemberVolume_le x
  unfold sourceSpan scalarFee at *
  nlinarith

private theorem widthWork_le :
    widthWork (crossingStage (pack x C₀))≤10*sourceSpan x*scalarFee C₀ := by
  rw [crossingStage_pack]
  unfold widthWork
  rw [widthInput_pack]
  unfold CutWidthBatch.work
  rw [SegmentCSR.work_eq]
  have htags : CutWidthBatch.tags (CutWidthBatch.pack x C₀)=4*m₀+1 := by
    simp [CutWidthBatch.tags,CutWidthBatch.pack,CutWidthBatch.halfValues]
    omega
  rw [htags]
  have hcount : SegmentCSR.count (CutWidthBatch.prepare (CutWidthBatch.pack x C₀))=L := by
    simp [SegmentCSR.count,CutWidthBatch.prepare,CutWidthBatch.pack,CutCrossingRep.crossingTags]
  have hv : SegmentCSR.volume (CutWidthBatch.prepare (CutWidthBatch.pack x C₀)).2.2=crossingCells x := by
    exact SegmentCSR.volume_encode _
  rw [hcount,hv]
  have hc := crossingCells_le x
  have hl : (CutWidthBatch.pack x C₀).2.2.1.length=L := by
    simp [CutWidthBatch.pack,CutCrossingRep.crossingTags]
  rw [hl]
  change 6*m₀+6+(3*(4*m₀+1)+4+1+(4*L+10+crossingCells x*(Guard.work (C₀,0,zero,zero)+4)+
    L*(Guard.work (C₀,0,zero,zero)+8))+4*L+9) ≤ _
  unfold scalarFee sourceSpan
  nlinarith

/-- Sparse cut work is controlled by the guarded arithmetic fee and
the logarithmic crossing dictionary. -/
theorem cutWork_pack_le :
    cutWork (pack x C₀,sourceResiduals x) ≤
      500*sourceSpan x*(scalarFee C₀+familyLog x) := by
  have hn := numeratorWork_le (C₀ := C₀) x
  have hw := widthWork_le (C₀ := C₀) x
  have hc := crossingWork_pack_le (C₀ := C₀) x
  have hS : 1 ≤ sourceSpan x := by unfold sourceSpan; omega
  have hf : 1 ≤ scalarFee C₀ := by unfold scalarFee; omega
  have hs := Nat.mul_le_mul hS hf
  unfold cutWork
  nlinarith

end BlockFlow.Impl.BuildWords.BuilderFrame
