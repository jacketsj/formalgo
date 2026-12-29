import BlockFlow.Impl.Finite.ReadoutWords.CutEvents.Plan

/-! Sparse cut-event work, measured by the actual original
member volume and the emitted candidate volume. The only
additional factor is the actual radix digit count; all
temporary output lengths are bounded by these same volumes. -/

namespace BlockFlow.Impl.Finite.Outer.CutEventsWords
open Engine Engine.Library Engine.Library.FlatRuns MachineKit.Control

/-- Number of binary digits of the two supplied key bounds. -/
def radixBits (x : Input) :=
  max ((cutCount x*memberBase x).log2+1) ((cutCount x*edgeBase x).log2+1)

/-- The actual expansion length equals its requested-cell count. -/
-- Sketch: The exact flatMap output has the summed row lengths.
theorem expanded_length (x : Expand.Input) :
    (Expand.output x).length=Expand.volume x := by
  rw [Expand.output_eq,Expand.expansion_length]
  rfl

/-- The actual sparse-run bound consists of the digit passes
and linear dictionary and frequency work. -/
-- Sketch: Expand the fixed radix, compression and histogram bills.
theorem runs_work_eq (x : FlatRuns.Input) :
    FlatRuns.work x=(5*x.2.length+18)*(x.1.log2+1)+12*x.2.length+31 := by
  unfold FlatRuns.work Compression.work Radix.work Radix.bits FlatRuns.len
  ring

private theorem runLength_expand (B : ℕ) (x : Expand.Input) :
    (FlatRuns.output (B,Expand.output x)).length≤Expand.volume x :=
  (FlatRuns.output_length_le (B,Expand.output x)).trans_eq (expanded_length x)

private theorem singleton_length (x : FlatRuns.Input) :
    (FlatRuns.singles (FlatRuns.output x)).length≤(FlatRuns.output x).length := by
  rw [singles_eq,List.length_map]
  exact List.length_filter_le ..

set_option maxHeartbeats 2000000 in
/-- Candidate and member runs, decoded queries and singleton
events never exceed their actual input table lengths. -/
-- Sketch: Each compression preserves only distinct keys, and
-- the final compaction keeps a subset of those keys.
theorem lengths_le (x : Input) :
    (memberRuns x).length≤Expand.volume (memberInput x) ∧
    (eventQueries x).length≤Expand.volume (memberInput x) ∧
    (candidateRuns x).length≤Expand.volume (candidateInput x) ∧
    (crossingKeys x).length≤Expand.volume (candidateInput x) := by
  have hm : (memberRuns x).length≤Expand.volume (memberInput x) :=
    runLength_expand (cutCount x*memberBase x) (memberInput x)
  have hc : (candidateRuns x).length≤Expand.volume (candidateInput x) :=
    runLength_expand (cutCount x*edgeBase x) (candidateInput x)
  have hs : (crossingKeys x).length≤(candidateRuns x).length :=
    singleton_length (candidateRunInput x)
  exact ⟨hm,by simpa only [eventQueries,List.length_map] using hm,hc,hs.trans hc⟩

theorem runBill_expand (B D : ℕ) (x : Expand.Input) (hd : B.log2+1≤D) :
    FlatRuns.work (B,Expand.output x)≤(5*Expand.volume x+18)*D+12*Expand.volume x+31 := by
  rw [runs_work_eq]
  change (5*(Expand.output x).length+18)*(B.log2+1)+12*(Expand.output x).length+31≤_
  rw [expanded_length]
  gcongr

end BlockFlow.Impl.Finite.Outer.CutEventsWords
