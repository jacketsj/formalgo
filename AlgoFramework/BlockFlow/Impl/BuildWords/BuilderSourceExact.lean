import BlockFlow.Impl.BuildRat.CoefficientWidthTrace
import BlockFlow.Impl.BuildWords.PayloadSource
import BlockFlow.Impl.BuildWords.SweepRecordExact

/-! The exact rational builder, including its measured entry point,
has the raw sparse payload described by the physical record stream.
This bridge discards only fields the existing raw serializer itself
does not consume. -/

namespace BlockFlow.Impl.BuildWords
open Engine BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.Finite.Serialization

variable {n m J L K P D W : Nat} (x : IpmIn ℚ n m J L K)

def actualOffset := ColumnBatch.offset x (BalanceBatch.exactResidual x)
  (CapacityBatch.exactResidual x) (LoadBatch.exactResidual x)

def actualCoefs := BuildRat.coefficientVal x (x.alpha*x.h)

def actualRaw : PayloadWords.Raw :=
  PayloadProjection.raw (RecordSpecs.entries x) (actualOffset x) (actualCoefs x) (l3a_coordOfBlock x)

theorem data_raw (h : BuildRat.SourceWidth x P D W) :
    RatPost (Build.data x) (fun z => PayloadWords.pack z.1 z.2=actualRaw x) := by
  unfold Build.data
  refine RatPost.atValue (p := l3a_const _) (0:ℚ) rfl ?_
  refine RatPost.atValue (p := l3a_const _) (1:ℚ) rfl ?_
  refine RatPost.atValue (p := l3a_const _) (-1:ℚ) rfl ?_
  refine RatPost.atValue (p := l3a_const _) (4:ℚ) rfl ?_
  refine RatPost.atValue (p := l3a_const _) (1/4:ℚ) rfl ?_
  refine RatPost.atValue (p := l3a_mul _ _) (x.alpha*x.h) rfl ?_
  refine RatPost.atValue (BalanceBatch.exactResidual x) (evalRat_gather (BalanceBatch.eval_residual x)) ?_
  refine RatPost.atValue (CapacityBatch.exactResidual x) (evalRat_gather (CapacityBatch.eval_residual x)) ?_
  refine RatPost.atValue (LoadBatch.exactResidual x) (evalRat_gather (LoadBatch.eval_residual x h)) ?_
  refine RatPost.atValue (actualCoefs x) (evalRat_gather (BuildRat.eval_coefficient (x := x) (x.alpha*x.h))) ?_
  apply RatPost.next
  intro sums
  apply RatPost.next
  intro f0
  refine (RecordSpecs.sweeps_exact x _ _ _ h.coeff_one).bind ?_
  intro s hs
  exact PayloadProjection.finish_raw x _ _ _ f0 s (by rw [hs.1,RecordSpecs.fold_empty]) hs.2

/-- Exact payload at the actual counted rational entry point. -/
theorem build_raw (h : BuildRat.SourceWidth x P D W) {z}
    (hz : BuildRat.build x=some z) :
    PayloadWords.pack z.value.1 z.value.2=actualRaw x := by
  have hv := congrArg (Option.map Charged.value) hz
  rw [BuildRat.build,← BuildRat.eval_map,Build.dataWork_erase] at hv
  exact data_raw x h z.value hv

end BlockFlow.Impl.BuildWords
