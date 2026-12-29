import BlockFlow.Ipm.GridTrim.Batch
import Engine.FixedGridTrimBatchCost

/-! The member partition in the actual instance pays for every group
scan exactly once. The rounded word trim has O(m log R) work and a
linear-size shared input representation. -/

namespace BlockFlow.Ipm.GridTrim

open Engine Engine.FixedGridTrim BlockFlow.Impl BlockFlow.Gen
open BlockFlow.Ipm.Driver Finset MachineKit.Control

variable {I : BlockInstance} {L : Nat}

/-- Canonical member payload is exactly the edge count. -/
theorem memberRows_length {x : IpmIn Nat I.n I.m I.J L I.K} (h : Members I x.members) :
    (memberRows x).flatten.length = I.m := by
  rw [List.length_flatten, memberRows, List.map_ofFn, List.sum_ofFn]
  simp only [List.length_map, Function.comp_apply, h.length]
  exact_mod_cast groupSize_sum I

theorem batch_visits {x : IpmIn Nat I.n I.m I.J L I.K} (h : Members I x.members) (S nb : Nat) :
    Batch.visits (batchInput x S nb) = I.m := by
  unfold batchInput
  rw [Batch.canonical_visits (h := by simp [memberRows]), memberRows_length h]

/-- The full input word count has no multiplicative group/edge term. -/
theorem batch_words {x : IpmIn Nat I.n I.m I.J L I.K} (h : Members I x.members) (S nb : Nat) :
    (words (batchInput x S nb)).length = 3 * I.m + 2 * I.J + 6 := by
  rw [Batch.words_length]
  change (List.ofFn x.load).length + 2 * (List.ofFn (fun e => (x.coeff e,x.flow e))).length +
    (Segments.encode (memberRows x)).1.length + (Segments.encode (memberRows x)).2.length + 6 = _
  have hp : (Segments.encode (memberRows x)).2.length = I.m := memberRows_length h
  rw [hp]
  simp [memberRows]
  omega

/-- The compiled plan's total work includes input reading once. -/
theorem batch_total {x : IpmIn Nat I.n I.m I.J L I.K} (h : Members I x.members) (S nb : Nat) :
    total Batch.work (batchInput x S nb) =
      (nb + 1) * (2 * I.m + 13 * I.J) + 3 * I.m + 13 * I.J + 12 := by
  unfold total Batch.work
  rw [batch_visits h, batch_words h]
  change (nb + 1) * (2 * I.m + 13 * (List.ofFn x.load).length) +
    11 * (List.ofFn x.load).length + 5 + (3 * I.m + 2 * I.J + 6) + 1 = _
  simp only [List.length_ofFn]
  ring

/-- At the public dyadic depth the total word budget is linear in the
edge count times the logarithmic data scale. -/
theorem active_batch_total {x : IpmIn Nat I.n I.m I.J L I.K} (h : Members I x.members)
    {R : ℝ} (hR : 2 ≤ R) (hm : 1 ≤ I.m) :
    total Batch.work (batchInput x (gridScale R) (depth R)) ≤ 1300 * I.m * scaleBits R := by
  have hJ : I.J ≤ I.m := by simpa using Fintype.card_le_of_surjective I.group I.group_nonempty
  have hb : 1 ≤ scaleBits R := scaleBits_pos hR
  rw [batch_total h]
  have hsize : 2 * I.m + 13 * I.J ≤ 15 * I.m := by omega
  have hd : depth R + 1 ≤ 79 * scaleBits R := by
    have h := depth_le hR
    omega
  have hbase : 3 * I.m + 13 * I.J + 12 ≤ 28 * I.m := by omega
  have hmul := Nat.mul_le_mul hd hsize
  have hrest := Nat.mul_le_mul_left (28 * I.m) hb
  simp only [Nat.mul_one] at hrest
  calc
    _ = (depth R + 1) * (2 * I.m + 13 * I.J) + (3 * I.m + 13 * I.J + 12) := by omega
    _ ≤ (79 * scaleBits R) * (15 * I.m) + 28 * I.m := Nat.add_le_add hmul hbase
    _ ≤ (79 * scaleBits R) * (15 * I.m) + 28 * I.m * scaleBits R := Nat.add_le_add_left hrest _
    _ = 1213 * I.m * scaleBits R := by ring
    _ ≤ _ := by
      gcongr
      norm_num

end BlockFlow.Ipm.GridTrim
