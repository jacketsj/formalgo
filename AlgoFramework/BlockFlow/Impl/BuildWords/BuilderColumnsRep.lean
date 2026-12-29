import BlockFlow.Impl.BuildWords.BuilderColumns
import BlockFlow.Impl.BuildWords.BuilderCutsRep
import BlockFlow.Impl.BuildWords.BuilderSourceExact

/-! The raw frame's computed cuts and residuals feed the original
normalization and signed insertion record formulas; all arrays are
identified in the exact physical order. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
variable {n₀ m₀ J L K P D W V C₀ : Nat} (x : IpmIn ℚ n₀ m₀ J L K)

local notation "b" => BalanceBatch.exactResidual x
local notation "u" => CapacityBatch.exactResidual x
local notation "l" => LoadBatch.exactResidual x
local notation "cross" => Segments.encode (CutCrossingRep.crossingTags x)

def sourceCuts (C₀ : Nat) : CutOut :=
  (pack x C₀,cross,rawResidual (sourceMass x),rawResidual l,rawResidual (sourceNumerator x))

theorem columnInput_pack :
    columnInput (sourceCuts x C₀)=ColumnBatch.pack x b u l C₀ := by
  have hl : (List.range J).map (columnLoad (pack x C₀))=List.ofFn (fun j => encode (x.load j)) := by
    apply range_map_ofFn
    intro j
    simp [columnLoad,groupRecord,load]
  change (C₀,encode x.h,List.ofFn (fun k => encode (sourceMass x k)),
    List.ofFn (fun k => encode (sourceNumerator x k)),
    (List.range J).map (columnLoad (pack x C₀)),List.ofFn (fun j => encode (l j)))=_
  rw [hl]
  rfl

def sourceNormalized (C₀ : Nat) : Normalized :=
  (pack x C₀,cross,1,RecordBatch.columns x b u l)

theorem columnStage_pack (h : BuildRat.SourceWidth x P D W)
    (hi : ∀ v, (x.inc v).length≤2^W) (hj : ∀ j, (x.members j).length≤2^W)
    (hcap : Build.capacity x≤2^V) (hc : SufficientCap W V C₀) :
    columnStage (sourceCuts x C₀)=sourceNormalized x C₀ := by
  unfold columnStage
  rw [columnInput_pack,ColumnBatch.output_exact x b u l h (BuildRat.residualCaps h hi hj) hi hcap hc.columns]
  rfl

theorem recordInput_pack :
    recordInput (sourceNormalized x C₀)=RecordBatch.pack x b u l C₀ := by
  have hg : (List.range m₀).map (groupKey (pack x C₀))=RecordBatch.groupTable x := by
    apply range_map_ofFn
    intro e
    simp [groupKey,edgeRecord,groupOf]
  have hb : (List.range J).map (blockKey (pack x C₀))=RecordBatch.blockTable x := by
    apply range_map_ofFn
    intro j
    simp [blockKey,groupRecord,blockOf]
  change (C₀,m₀,L,cross,halfValues (pack x C₀),RecordBatch.columns x b u l,
    (List.range m₀).map (groupKey (pack x C₀)),(List.range J).map (blockKey (pack x C₀)))=_
  rw [hg,hb,halfValues_pack]
  rfl

def sourceRecords (C₀ : Nat) : RecordsOut :=
  (RecordStorage.pack (RecordSpecs.entries x),C₀,1,RecordBatch.columns x b u l,
    List.ofFn (fun i => (l3a_coordOfBlock x i).val))

theorem recordStage_pack (h : BuildRat.SourceWidth x P D W)
    (hcap : Build.capacity x≤2^V) (hc : SufficientCap W V C₀) :
    recordStage (sourceNormalized x C₀)=sourceRecords x C₀ := by
  unfold recordStage
  rw [recordInput_pack,RecordBatch.output_exact x b u l h hcap hc.records,RecordSpecs.entries_word]
  simp [sourceNormalized,sourceRecords,RecordStorage.pack,q,p,C,pack,coordinates,blocks,m,cuts,groups]

end BlockFlow.Impl.BuildWords.BuilderFrame
