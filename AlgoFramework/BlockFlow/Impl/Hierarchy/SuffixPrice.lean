import BlockFlow.Impl.Hierarchy.SuffixShape

/-! # Step charge for the sparse suffix accumulator

Pay for two frame reads, a sparse sort and a copy of the
accumulated table including its newly prepended layer.
-/

namespace BlockFlow.Impl.Hierarchy.SuffixWords
open Engine Engine.Library MachineKit.Control

def price (s : State) :=
  LayerWords.budget (width s) (radix (width s) (cap s)) +
    12*width s+3*((table s).1.length+(table s).2.length)+20

-- Sketch: Both tables are copied, and the new table's
-- endpoint count and payload length are each at most N.
theorem plan_cost (s : State) : plan.cost s ≤ price s := by
  have h : LayerWords.work (request s) ≤
      LayerWords.budget (width s) (radix (width s) (cap s)) :=
    LayerWords.work_le (request s)
  let N := width s
  change N+1+(2*N+3)+(N+1+(2*N+3))+1 + LayerWords.work (request s) +
    (1 + JoinSegments.work ((LayerWords.output (request s)).2,table s) + 1) ≤ _
  rw [out]
  have hc := count_le s
  simp only [JoinSegments.work,JoinSegments.count,JoinSegments.volume,Segments.encode_count]
  change _ + (1+(3*((records s).length+(table s).1.length+
    ((records s).flatten.length+(table s).2.length))+9)+1) ≤ _
  rw [volume_eq]
  unfold price
  dsimp only [N]
  omega

set_option synthInstance.maxSize 32768 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxHeartbeats 3000000 in
instance : Growth price := by
  unfold price LayerWords.budget radix width cap table
  infer_instance

end BlockFlow.Impl.Hierarchy.SuffixWords
