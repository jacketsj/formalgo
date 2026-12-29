import BlockFlow.Impl.BuildWords.BuilderCrossingCost

/-! Work of the actual residual batches on a represented source
frame. Each incidence and each group member is visited once; capacity
rows have two fixed input terms. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
variable {n₀ m₀ J L K P D W V C₀ : Nat} (x : IpmIn ℚ n₀ m₀ J L K)

/-- One guarded exact arithmetic call plus a fixed local allowance. -/
def scalarFee (C₀ : Nat) := Guard.work (C₀,0,zero,zero)+100

private theorem balanceVolume :
    RowBatch.volume Balance.size BalanceBatch.view (BalanceBatch.allocated (BalanceBatch.pack x C₀)) =
      Build.incidenceVolume x := by
  have hrow (v : Fin n₀) :
      Balance.size (BalanceBatch.view (BalanceBatch.pack x C₀).2.1
        (RowBatch.header (BalanceBatch.pack x C₀) v.val)) = (x.inc v).length := by
    have hs : v.val < (BalanceBatch.keyRows x).length := by simp [BalanceBatch.keyRows,v.isLt]
    have he := Segments.stop_le_payload (xs := BalanceBatch.keyRows x) hs
    rw [Segments.stop_eq_start_add hs] at he
    have hsize : (BalanceBatch.keyRows x)[v.val].length=(x.inc v).length := by simp [BalanceBatch.keyRows]
    have hh : RowBatch.header (BalanceBatch.pack x C₀) v.val=BalanceBatch.rowHeader x v := by
      simp [RowBatch.header,BalanceBatch.pack,Coordinates.read,v.isLt]
    rw [hh]
    change min (x.inc v).length
      ((BalanceBatch.segments x).2.length-Segments.start (BalanceBatch.segments x) v.val)=_
    rw [min_eq_left]
    change (x.inc v).length≤(Segments.encode (BalanceBatch.keyRows x)).2.length-
      Segments.start (Segments.encode (BalanceBatch.keyRows x)) v.val
    omega
  unfold RowBatch.volume
  change ((List.range n₀).map (fun i => Balance.size
    (BalanceBatch.view (BalanceBatch.pack x C₀).2.1 (RowBatch.header (BalanceBatch.pack x C₀) i)))).sum=_
  rw [range_map_ofFn hrow,List.sum_ofFn]
  rfl

private theorem loadVolume :
    RowBatch.volume LoadBatch.size LoadBatch.view (RowBatch.allocated (LoadBatch.pack x C₀)) =
      Build.memberVolume x := by
  have hrow (j : Fin J) :
      LoadBatch.size (LoadBatch.view (LoadBatch.pack x C₀).2.1
        (RowBatch.header (LoadBatch.pack x C₀) j.val)) = (x.members j).length := by
    have hs : j.val < (LoadBatch.keyRows x).length := by simp [LoadBatch.keyRows,j.isLt]
    have he := Segments.stop_le_payload (xs := LoadBatch.keyRows x) hs
    rw [Segments.stop_eq_start_add hs] at he
    have hsize : (LoadBatch.keyRows x)[j.val].length=(x.members j).length := by simp [LoadBatch.keyRows]
    have hh : RowBatch.header (LoadBatch.pack x C₀) j.val=LoadBatch.rowHeader x j := by
      simp [RowBatch.header,LoadBatch.pack,Coordinates.read,j.isLt]
    rw [hh]
    change min (x.members j).length
      ((LoadBatch.segments x).2.length-Segments.start (LoadBatch.segments x) j.val)=_
    rw [min_eq_left]
    change (x.members j).length≤(Segments.encode (LoadBatch.keyRows x)).2.length-
      Segments.start (Segments.encode (LoadBatch.keyRows x)) j.val
    omega
  unfold RowBatch.volume
  change ((List.range J).map (fun i => LoadBatch.size
    (LoadBatch.view (LoadBatch.pack x C₀).2.1 (RowBatch.header (LoadBatch.pack x C₀) i)))).sum=_
  rw [range_map_ofFn hrow,List.sum_ofFn]
  rfl

private theorem capacityVolume :
    RowBatch.volume CapacityBatch.size CapacityBatch.view (RowBatch.allocated (CapacityBatch.pack x C₀)) =
      2*m₀ := by
  unfold RowBatch.volume
  change ((List.range m₀).map (fun _ => 2)).sum=_
  simp [List.map_const',Nat.mul_comm]

private theorem balanceCost :
    BalanceBatch.buildWork (balanceInput (pack x C₀)) =
      n₀+1+Build.incidenceVolume x*(Guard.work (C₀,0,zero,zero)+4)+
        n₀*(Guard.work (C₀,0,zero,zero)+8)+3 := by
  rw [balanceInput_pack,BalanceBatch.buildWork,BalanceBatch.work_eq,balanceVolume]
  change n₀+1+(Build.incidenceVolume x*(Guard.work (C₀,0,zero,zero)+4)+
        n₀*(Guard.work (C₀,0,zero,zero)+8)+3)=_
  omega

private theorem capacityCost :
    CapacityBatch.work (capacityInput (pack x C₀)) =
      m₀+1+2*m₀*(Guard.work (C₀,0,zero,zero)+4)+
        m₀*(Guard.work (C₀,0,zero,zero)+8)+3 := by
  rw [capacityInput_pack,CapacityBatch.work,RowBatch.buildWork,RowBatch.work_eq,capacityVolume]
  change m₀+1+(2*m₀*(Guard.work (C₀,0,zero,zero)+4)+m₀*(Guard.work (C₀,0,zero,zero)+8)+3)=_
  omega

private theorem loadCost :
    LoadBatch.work (loadInput (pack x C₀)) =
      J+1+Build.memberVolume x*(Guard.work (C₀,0,zero,zero)+4)+
        J*(Guard.work (C₀,0,zero,zero)+8)+3 := by
  rw [loadInput_pack,LoadBatch.work,RowBatch.buildWork,RowBatch.work_eq,loadVolume]
  change J+1+(Build.memberVolume x*(Guard.work (C₀,0,zero,zero)+4)+J*(Guard.work (C₀,0,zero,zero)+8)+3)=_
  omega

/-- Actual residual work is linear in source incidence/member volume
and the guarded arithmetic fee. -/
theorem residualWork_pack_le (h : BuildRat.SourceWidth x P D W)
    (hi : ∀ v, (x.inc v).length≤2^W) (hj : ∀ j, (x.members j).length≤2^W)
    (hc : SufficientCap W V C₀) :
    residualWork (pack x C₀)≤10*sourceSpan x*scalarFee C₀ := by
  have hc' : 2^(8*W+4)≤C₀ :=
    (Nat.pow_le_pow_right (by decide) (by omega)).trans hc.residual
  have hbal : (balanceRows (pack x C₀)).length=n₀ := by
    unfold balanceRows
    rw [balanceInput_pack,BalanceBatch.build_exact x h hi hc']
    simp
  have hcap : (capacityRows (pack x C₀)).length=m₀ := by
    unfold capacityRows
    rw [capacityInput_pack,CapacityBatch.build_exact x h hc.residual]
    simp
  have hload : (loadRows (pack x C₀)).length=J := by
    unfold loadRows
    rw [loadInput_pack,LoadBatch.build_exact x h hj hc']
    simp
  unfold residualWork balanceWork capacityWork loadWork
  rw [balanceCost,capacityCost,loadCost,incidence_length,members_length]
  simp only [AccTable.work,hbal,hcap,hload]
  simp only [m,n,groups,pack]
  unfold sourceSpan scalarFee
  nlinarith

end BlockFlow.Impl.BuildWords.BuilderFrame
