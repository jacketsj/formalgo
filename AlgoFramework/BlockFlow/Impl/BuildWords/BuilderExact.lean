import BlockFlow.Impl.BuildWords.BuilderProgram
import BlockFlow.Impl.BuildWords.BuilderCoefficientRep
import BlockFlow.Impl.BuildWords.BuilderColumnsRep
import BlockFlow.Impl.BuildWords.PayloadProjectionExact

/-! Complete value theorem for the physical sparse rational builder.
It evaluates every phase from the original raw frame, combines the
checked success flags, and returns precisely the raw serializer input
of the actual counted rational builder. The row-order condition is a
structural block/coordinate relation, supplied by the singleton
reduced layout. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.Finite.Serialization
variable {n₀ m₀ J L K P D W V C₀ : Nat} (x : IpmIn ℚ n₀ m₀ J L K)

def actualF0 (c : Fin (m₀+(m₀+J))) : ℚ :=
  let z := actualCoefs x c
  |z.1*(z.2.1-z.2.2)|

def RowRelation : Prop :=
  ∀ r∈RecordSpecs.entries x,∀ i, r.block=i ↔ r.coord=l3a_coordOfBlock x i

theorem finishStage_pack (h : BuildRat.SourceWidth x P D W)
    (hi : ∀ v, (x.inc v).length≤2^W) (hj : ∀ j, (x.members j).length≤2^W)
    (hcap : Build.capacity x≤2^V) (hc : SufficientCap W V C₀)
    (hrow : RowRelation x) :
    finishStage (sourceRecords x C₀,sourceCoefficients x)=(1,actualRaw x) := by
  let rs := RecordSpecs.entries x
  have hsafe := RecordStorage.prefixes_safe h (BuildRat.residualCaps h hi hj) hcap hc.prefixes
  have hpre := RecordStorage.output_prefix rs C₀ hsafe
  let y := StoragePrefix.output (C₀,RecordStorage.output (RecordStorage.pack rs))
  -- Keep the stored record table grouped as the prefix output's first field.
  have hy' : y=((RecordStorage.pack rs,Segments.encode (RecordStorage.rowRows rs),
        Segments.encode (RecordStorage.colRows rs)),1,Segments.encode (RecordStorage.prefixRows rs)) := by
    unfold y
    rw [hpre,RecordStorage.output_pack]
  let z := PayloadProjection.packFull rs (actualOffset x) (actualCoefs x)
    (l3a_coordOfBlock x) (ColumnBatch.denominator x) (actualF0 x)
  have he := PayloadProjection.output_exact rs (actualOffset x) (actualCoefs x)
    (l3a_coordOfBlock x) (ColumnBatch.denominator x) (actualF0 x) hrow
  change (min 1 (PayloadProjection.output
      (y,RecordBatch.columns x (BalanceBatch.exactResidual x) (CapacityBatch.exactResidual x)
        (LoadBatch.exactResidual x),(sourceCoefficients x).2,
        List.ofFn (fun b => (l3a_coordOfBlock x b).val))).1,
    (PayloadProjection.output
      (y,RecordBatch.columns x (BalanceBatch.exactResidual x) (CapacityBatch.exactResidual x)
        (LoadBatch.exactResidual x),(sourceCoefficients x).2,
        List.ofFn (fun b => (l3a_coordOfBlock x b).val))).2)=_
  rw [hy']
  change (min 1 (PayloadProjection.output z).1,(PayloadProjection.output z).2)=_
  rw [he]
  rfl

theorem output_pack (h : BuildRat.SourceWidth x P D W)
    (hi : ∀ v, (x.inc v).length≤2^W) (hj : ∀ j, (x.members j).length≤2^W)
    (hg : ∀ j, x.groupSize j≤2^W) (hcap : Build.capacity x≤2^V)
    (hc : SufficientCap W V C₀) (hrow : RowRelation x) :
    output (pack x C₀)=(1,actualRaw x) := by
  unfold output records prepare
  rw [residualStage_pack x h hi hj hc,coefficientStage_pack x h hg hc]
  dsimp only
  rw [cutStage_pack x h hi hj hcap hc]
  change finishStage (recordStage (columnStage (sourceCuts x C₀)),sourceCoefficients x)=_
  rw [columnStage_pack x h hi hj hcap hc,recordStage_pack x h hcap hc]
  exact finishStage_pack x h hi hj hcap hc hrow

/-- The compiled builder's source function returns exactly the raw
serializer input of the successful counted builder, without an
additional downstream payload-width premise. -/
theorem output_build (h : BuildRat.SourceWidth x P D W)
    (hi : ∀ v, (x.inc v).length≤2^W) (hj : ∀ j, (x.members j).length≤2^W)
    (hg : ∀ j, x.groupSize j≤2^W) (hcap : Build.capacity x≤2^V)
    (hc : SufficientCap W V C₀) (hrow : RowRelation x) {z}
    (hz : BuildRat.build x=some z) :
    output (pack x C₀)=(1,PayloadWords.pack z.value.1 z.value.2) := by
  rw [output_pack x h hi hj hg hcap hc hrow,build_raw x h hz]

end BlockFlow.Impl.BuildWords.BuilderFrame
