import BlockFlow.Impl.BuildWords.BuilderArithmeticCost
import BlockFlow.Impl.BuildWords.BuilderExact
import Engine.Library.IndexedSortCSRCost
import Engine.Library.CSRMapLeadingExact

/-! Sparse index storage, column prefixes and final payload are
charged on the actual record stream. Both ordered CSR views contain
at most one occurrence per original record. The logarithmic radix
charge uses a public compound-key bound. -/
namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords Engine.Library BlockFlow.Spec BlockFlow.Gen

variable {n₀ m₀ J L K C₀ : Nat} (x : IpmIn ℚ n₀ m₀ J L K)

def sortLog : Nat :=
  ((L+J+1)*(m₀+(m₀+K)+1)*((RecordSpecs.entries x).length+1)).log2+1

private theorem log2_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a=0
  · simp [ha]
  · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega)).trans h)

private theorem storeWork_le :
    RecordStorage.work (RecordStorage.pack (RecordSpecs.entries x)) ≤
      400*sourceSpan x*sortLog x := by
  let t := (RecordSpecs.entries x).length
  have ht : t ≤ 2*sourceSpan x := entries_length_le x
  have hspan : 1 ≤ sourceSpan x := by unfold sourceSpan; omega
  have hlog : 1 ≤ sortLog x := by unfold sortLog; omega
  unfold RecordStorage.work
  rw [IndexedSortCSR.work_eq,IndexedSortCSR.work_eq]
  have h₁ : IndexedSortCSR.len (RecordStorage.rowInput (RecordStorage.pack (RecordSpecs.entries x)))=t := by
    simp [IndexedSortCSR.len,RecordStorage.rowInput,RecordStorage.pack,t]
  have h₂ : IndexedSortCSR.len (RecordStorage.colInput (RecordStorage.pack (RecordSpecs.entries x)))=t := by
    simp [IndexedSortCSR.len,RecordStorage.colInput,RecordStorage.pack,t]
  rw [h₁,h₂]
  have hb₁ : IndexedSortCSR.bound (RecordStorage.rowInput (RecordStorage.pack (RecordSpecs.entries x)))=
      (m₀+(m₀+K))*1*(t+1) := by
    unfold IndexedSortCSR.bound IndexedSortCSR.base
    rw [h₁]
    rfl
  have hb₂ : IndexedSortCSR.bound (RecordStorage.colInput (RecordStorage.pack (RecordSpecs.entries x)))=
      (L+J)*(m₀+(m₀+K)+1)*(t+1) := by
    unfold IndexedSortCSR.bound IndexedSortCSR.base
    rw [h₂]
    rfl
  rw [hb₁,hb₂]
  change (((m₀+(m₀+K))*1*(t+1)).log2+1)*(5*t+18)+25*t+2*(m₀+(m₀+K))+61+
    ((((L+J)*(m₀+(m₀+K)+1)*(t+1)).log2+1)*(5*t+18)+25*t+2*(L+J)+61)+6*t+12 ≤ _
  have hl₁ : ((m₀+(m₀+K))*1*(t+1)).log2+1 ≤ sortLog x := by
    unfold sortLog
    apply Nat.add_le_add_right
    apply log2_mono
    apply Nat.mul_le_mul_right
    rw [Nat.mul_comm (L+J+1) (m₀+(m₀+K)+1)]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hl₂ : ((L+J)*(m₀+(m₀+K)+1)*(t+1)).log2+1 ≤ sortLog x := by
    unfold sortLog
    apply Nat.add_le_add_right
    apply log2_mono
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hu₁ := Nat.mul_le_mul_right (5*t+18) hl₁
  have hu₂ := Nat.mul_le_mul_right (5*t+18) hl₂
  have hr : m₀+(m₀+K)+L+J≤2*sourceSpan x := by unfold sourceSpan; omega
  have hprod := Nat.mul_le_mul hspan hlog
  have hside := Nat.mul_le_mul_left (sourceSpan x) hlog
  have hside' := Nat.mul_le_mul_right (sortLog x) hspan
  have htlog := Nat.mul_le_mul_right (sortLog x) ht
  nlinarith

private theorem rowCells_le :
    (Segments.encode (RecordStorage.rowRows (RecordSpecs.entries x))).2.length≤(RecordSpecs.entries x).length := by
  have h := IndexedSortCSR.payload_length_le (RecordStorage.rowInput (RecordStorage.pack (RecordSpecs.entries x)))
  change (RecordStorage.output (RecordStorage.pack (RecordSpecs.entries x))).2.1.2.length ≤
    IndexedSortCSR.len (RecordStorage.rowInput _) at h
  rw [RecordStorage.output_pack] at h
  simpa [IndexedSortCSR.len,RecordStorage.rowInput,RecordStorage.pack] using h

private theorem colCells_le :
    (Segments.encode (RecordStorage.colRows (RecordSpecs.entries x))).2.length≤(RecordSpecs.entries x).length := by
  have h := IndexedSortCSR.payload_length_le (RecordStorage.colInput (RecordStorage.pack (RecordSpecs.entries x)))
  change (RecordStorage.output (RecordStorage.pack (RecordSpecs.entries x))).2.2.2.length ≤
    IndexedSortCSR.len (RecordStorage.colInput _) at h
  rw [RecordStorage.output_pack] at h
  simpa [IndexedSortCSR.len,RecordStorage.colInput,RecordStorage.pack] using h

private theorem prefixWork_le :
    StoragePrefix.work (prefixInput (storeStage (sourceRecords x C₀,sourceCoefficients x)))≤
      20*sourceSpan x*scalarFee C₀ := by
  let rs := RecordStorage.colRows (RecordSpecs.entries x)
  let y := Segments.encode rs
  have hr : y.1.length=L+J := by
    simp [y,rs,RecordStorage.colRows,IndexedSortCSR.orderedRows,IndexedSortCSR.pack]
  have hv : CSRMapLeading.volume y=y.2.length := by
    unfold CSRMapLeading.volume CSRMapLeading.count
    rw [← Segments.total_sizes rs]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hlt : i<rs.length := by simpa [y] using hi
    rw [CSRMapLeading.size_encode hlt,Segments.size_encode hlt]
  have hc : y.2.length≤2*sourceSpan x := (colCells_le x).trans (entries_length_le x)
  have he : prefixInput (storeStage (sourceRecords x C₀,sourceCoefficients x)) =
      (C₀,RecordStorage.pack (RecordSpecs.entries x),
        Segments.encode (RecordStorage.rowRows (RecordSpecs.entries x)),y) := by
    unfold prefixInput storeStage sourceRecords
    rw [RecordStorage.output_pack]
  rw [he]
  unfold StoragePrefix.work CSRLeadingEvents.work
  rw [CSRMapLeading.work_eq]
  have hy : StoragePrefix.colIndices (C₀,RecordStorage.pack (RecordSpecs.entries x),
        Segments.encode (RecordStorage.rowRows (RecordSpecs.entries x)),y)=y := rfl
  rw [hy]
  have htotal : CSRMapLeading.total y = y.2.length+(L+J) := by
    rw [CSRMapLeading.total_eq,hv]
    rw [CSRMapLeading.count,hr]
  change 3*CSRMapLeading.volume y+16*CSRMapLeading.count y+20+
    3*CSRMapLeading.total y+8+
    (CSRMapLeading.total y*(Guard.work (C₀,0,zero,zero)+7)+9) ≤ _
  rw [hv,htotal,CSRMapLeading.count,hr]
  have hp := Nat.mul_le_mul_right (Guard.work (C₀,0,zero,zero)+7) hc
  unfold sourceSpan at hc hp ⊢
  unfold scalarFee
  nlinarith

private theorem projectionWork_le :
    PayloadProjection.work (payloadInput (prefixStage (storeStage
      (sourceRecords x C₀,sourceCoefficients x)))) ≤ 100*sourceSpan x := by
  let r := (Segments.encode (RecordStorage.rowRows (RecordSpecs.entries x))).2.length
  let c := (Segments.encode (RecordStorage.colRows (RecordSpecs.entries x))).2.length
  have hr : r≤2*sourceSpan x := (rowCells_le x).trans (entries_length_le x)
  have hc : c≤2*sourceSpan x := (colCells_le x).trans (entries_length_le x)
  have ht := entries_length_le x
  let z := payloadInput (prefixStage (storeStage (sourceRecords x C₀,sourceCoefficients x)))
  have hs : PayloadProjection.store z =
      (RecordStorage.pack (RecordSpecs.entries x),Segments.encode (RecordStorage.rowRows (RecordSpecs.entries x)),
        Segments.encode (RecordStorage.colRows (RecordSpecs.entries x))) := by
    change RecordStorage.output (RecordStorage.pack (RecordSpecs.entries x))=_
    exact RecordStorage.output_pack _
  have hcol : z.2.1.length=L+J := by
    change (RecordBatch.columns x _ _ _).length=_
    simp [RecordBatch.columns]
  have hcoef : z.2.2.1.length=m₀+(m₀+J) := by
    change (sourceCoefficients x).2.length=_
    simp [sourceCoefficients]
  change PayloadProjection.work z≤_
  unfold PayloadProjection.work PayloadProjection.flagCount PayloadProjection.p PayloadProjection.q
    PayloadProjection.colCells PayloadProjection.rowCells PayloadProjection.rowTable PayloadProjection.colTable
  rw [hs,hcol,hcoef]
  simp only [RecordStorage.pack,List.length_map]
  change 2*((RecordSpecs.entries x).length+(L+J)+(m₀+(m₀+J)))+
    9*(L+J)+6*(m₀+(m₀+K))+6*c+3*r+50 ≤ _
  unfold sourceSpan at hr hc ht ⊢
  omega

theorem finishWork_source_le :
    finishWork (sourceRecords x C₀,sourceCoefficients x) ≤
      500*sourceSpan x*(scalarFee C₀+sortLog x) := by
  have h₁ := storeWork_le x
  have h₂ := prefixWork_le (C₀ := C₀) x
  have h₃ := projectionWork_le (C₀ := C₀) x
  have hS : 1 ≤ sourceSpan x := by unfold sourceSpan; omega
  have hf : 1 ≤ scalarFee C₀ := by unfold scalarFee; omega
  have hL : 1 ≤ sortLog x := by unfold sortLog; omega
  have hmul := Nat.mul_le_mul_left (sourceSpan x) hf
  unfold finishWork
  change RecordStorage.work (RecordStorage.pack (RecordSpecs.entries x))+
    StoragePrefix.work (prefixInput (storeStage (sourceRecords x C₀,sourceCoefficients x)))+
    PayloadProjection.work (payloadInput (prefixStage (storeStage (sourceRecords x C₀,sourceCoefficients x))))+4≤_
  nlinarith

end BlockFlow.Impl.BuildWords.BuilderFrame
