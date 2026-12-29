import BlockFlow.Ipm.GridTrim.SharpWord
import BlockFlow.Ipm.GridTrim.CompleteCost

/-! The sharper grid only changes the magnitudes of the scalar words.
The extra input slack list and downward slack / load passes are linear. -/

namespace BlockFlow.Ipm.GridTrim

open Engine Engine.FixedGridTrim BlockFlow.Impl BlockFlow.Gen MachineKit.Control

variable {I : BlockInstance} {C : Nat}

private theorem natListWords (xs : List Nat) : (words xs).length = xs.length + 1 := by
  change ([xs.length] ++ xs.flatMap (fun x => [x])).length = xs.length + 1
  simp

/-- Exact serialized word count including the slack array. -/
theorem lower_words {x : IpmIn Nat I.n I.m I.J C I.K} (h : Members I x.members) (S nb : Nat) :
    (words (lowerInput x S nb)).length = 5 * I.m + 2 * I.J + 8 := by
  change (words (completeInput x S nb) ++ words (List.ofFn x.slack)).length = _
  rw [List.length_append, complete_words h, natListWords, List.length_ofFn]
  omega

/-- All packing, bisection and coordinate-output work, including input
reading once. -/
theorem lower_total {x : IpmIn Nat I.n I.m I.J C I.K} (h : Members I x.members) (S nb : Nat) :
    total LowerComplete.work (lowerInput x S nb) =
      total Batch.packedWork (countedInput x S nb) + 6 * I.m + I.J + 17 := by
  unfold total LowerComplete.work
  rw [lower_words h, counted_words, batch_words h]
  change Batch.packedWork (countedInput x S nb) +
    3 * (List.ofFn (fun e => (x.coeff e,x.flow e))).length + (List.ofFn x.slack).length +
      (List.ofFn x.load).length + 15 + (5 * I.m + 2 * I.J + 8) + 1 = _
  simp only [List.length_ofFn]
  omega

/-- The sharper-grid machine has the same asymptotic work as the original
trim, including every conservative coordinate update. -/
theorem active_lower_total {x : IpmIn Nat I.n I.m I.J C I.K} (h : Members I x.members)
    {R : ℝ} (hR : 2 ≤ R) (hm : 1 ≤ I.m) :
    total LowerComplete.work (lowerInput x (sharpGrid R) (depth R)) ≤ 1328 * I.m * scaleBits R := by
  rw [lower_total h]
  have hJ : I.J ≤ I.m := by simpa using Fintype.card_le_of_surjective I.group I.group_nonempty
  have hbits : 1 ≤ scaleBits R := scaleBits_pos hR
  have hp : 6 * I.m + I.J + 17 ≤ 24 * I.m := by omega
  have hp' : 6 * I.m + I.J + 17 ≤ 24 * I.m * scaleBits R := hp.trans (by
    simpa using Nat.mul_le_mul_left (24 * I.m) hbits)
  calc
    _ = total Batch.packedWork (countedInput x (sharpGrid R) (depth R)) +
        (6 * I.m + I.J + 17) := by omega
    _ ≤ 1304 * I.m * scaleBits R + 24 * I.m * scaleBits R :=
      Nat.add_le_add (active_counted_total h hR hm) hp'
    _ = _ := by ring

end BlockFlow.Ipm.GridTrim
