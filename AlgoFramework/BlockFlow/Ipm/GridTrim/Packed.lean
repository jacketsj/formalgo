import BlockFlow.Ipm.GridTrim.Metric
import Engine.FixedGridTrimBatchPackedMetric

/-! The rounded batch can receive row lengths and make their cumulative
ends inside the verified word program. The original state representation
supplies the length metadata and flat member indices, without any scalar
arithmetic precomputed in the input. -/

namespace BlockFlow.Ipm.GridTrim

open Engine Engine.FixedGridTrim BlockFlow.Impl BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver Formalgo Formalgo.Lib.IR MachineKit.Control

variable {I : BlockInstance} {n m J C K : Nat}

/-- The structural input before computing cumulative ends. -/
def countedInput (x : IpmIn Nat n m J C K) (S nb : Nat) : Batch.Input :=
  (S, nb, List.ofFn x.load, List.ofFn (fun e => (x.coeff e,x.flow e)),
    Segments.countEncode (memberRows x))

@[simp] theorem pack_countedInput (x : IpmIn Nat n m J C K) (S nb : Nat) :
    Batch.packInput (countedInput x S nb) = batchInput x S nb := by
  simp [Batch.packInput, countedInput, batchInput]

/-- The computed offset representation preserves the word count. -/
theorem counted_words (x : IpmIn Nat n m J C K) (S nb : Nat) :
    (words (countedInput x S nb)).length = (words (batchInput x S nb)).length := by
  simp only [Batch.words_length, countedInput, batchInput]
  simp [Segments.countEncode, Segments.encode]

/-- The complete packed program's certified budget is the shared-table
trim budget plus a prefix-scan charge of J+3. -/
theorem counted_total {x : IpmIn Nat I.n I.m I.J C I.K} (h : Members I x.members) (S nb : Nat) :
    total Batch.packedWork (countedInput x S nb) =
      total Batch.work (batchInput x S nb) + I.J + 3 := by
  rw [batch_total h]
  unfold total
  rw [counted_words, batch_words h]
  have hlen : (memberRows x).length = I.J := by simp [memberRows]
  have hpayload := memberRows_length h
  unfold Batch.packedWork countedInput Segments.countEncode
  simp only [List.length_map, List.length_ofFn, hlen, hpayload]
  ring

/-- The packing overhead is absorbed in the same active-state
logarithmic budget. -/
theorem active_counted_total {x : IpmIn Nat I.n I.m I.J C I.K} (h : Members I x.members)
    {R : ℝ} (hR : 2 ≤ R) (hm : 1 ≤ I.m) :
    total Batch.packedWork (countedInput x (gridScale R) (depth R)) ≤ 1304 * I.m * scaleBits R := by
  rw [counted_total h]
  have hJ : I.J ≤ I.m := by simpa using Fintype.card_le_of_surjective I.group I.group_nonempty
  have hbits : 1 ≤ scaleBits R := scaleBits_pos hR
  have hp : I.J + 3 ≤ 4 * I.m := by omega
  have hp' : I.J + 3 ≤ 4 * I.m * scaleBits R := hp.trans (by
    simpa using Nat.mul_le_mul_left (4 * I.m) hbits)
  calc
    _ ≤ 1300 * I.m * scaleBits R + 4 * I.m * scaleBits R :=
      Nat.add_le_add (active_batch_total h hR hm) hp'
    _ = _ := by ring

/-- The packed word output establishes the original active-state trim
contract. The packing computation establishes the canonical row view. -/
theorem active_packed_good {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    {p : Phase} {r : Nat} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s)
    {x : IpmIn Nat I.n I.m I.J C I.K} (hr : Rounded I s.X x (gridScale R))
    (rs : List Nat) (hv : Batch.PackedValid (countedInput x (gridScale R) (depth R)) rs) :
    TrimOK s (decodeBatch (gridScale R) rs) := by
  apply active_batch_good hf0 hcurv hm h hs hr
  simpa only [Batch.PackedValid, pack_countedInput] using hv

/-- The input before packing has at most the packed view's word metric.
Its compiled TD word size is therefore still logarithmic. -/
theorem active_counted_wordSize_le {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    {p : Phase} {r : Nat} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s)
    {x : IpmIn Nat I.n I.m I.J C I.K} (hr : Rounded I s.X x (gridScale R))
    {Instruction : Nat → Type*} {PC : Type*} [Fintype PC]
    (a : TDAlgorithm Instruction PC Batch.Input (List Nat))
    {scale : Nat} (hbits : ∀ z, a.wordBits z ≤ scale * TDMachine.logInputSize z) :
    a.wordSize (countedInput x (gridScale R) (depth R)) ≤
      a.width + scale * (64 * scaleBits R + 1) := by
  apply WordMetric.wordSize_le a hbits
  have hmetric := Batch.packedInput_metric_le (countedInput x (gridScale R) (depth R))
  rw [pack_countedInput] at hmetric
  exact hmetric.trans (active_metric_le hf0 hcurv hm h hs hr)

end BlockFlow.Ipm.GridTrim
