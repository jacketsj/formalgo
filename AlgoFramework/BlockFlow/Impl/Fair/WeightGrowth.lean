import BlockFlow.Impl.Fair.WeightCost
import Engine.RationalSegmentGrowth

/-! Growth estimates for one round on arbitrary encoded layouts. -/

namespace BlockFlow.Impl.Fair.WeightLoop

open Engine Engine.RationalWords MachineKit.Control

set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 5000000

instance copy_growth : Growth copyPrice := by
  haveI : Growth (ClonePlan.work (A := Static)) := by unfold Static Layouts Parameters; infer_instance
  unfold copyPrice rowCount
  infer_instance

set_option maxHeartbeats 3000000 in
-- Resolve projected sparse charges for the retained record layout.
instance update_growth : Growth (fun s => UpdateWords.work (updateShape s)) := by
  haveI : Growth (fun s => SegmentSums.work (updateShape s).1) := by
    refine @SegmentSums.projected Static _ (fun s => (updateShape s).1) ?_ ?_ ?_
    all_goals unfold updateShape cap; dsimp only; infer_instance
  unfold UpdateWords.work UpdateRows.work RegisterBatch.buildWork Guard.work Guard.cap
  unfold updateShape cap at *
  dsimp only at *
  infer_instance

set_option maxHeartbeats 3000000 in
-- Resolve the sparse transpose charge.
instance potential_growth : Growth (fun s => PotentialWords.work (responseShape s).1) := by
  haveI : Growth (fun s => SegmentSums.work (PotentialWords.shape (responseShape s).1)) := by
    refine @SegmentSums.projected Static _ (fun s => PotentialWords.shape (responseShape s).1) ?_ ?_ ?_
    all_goals unfold PotentialWords.shape responseShape cap; dsimp only; infer_instance
  unfold PotentialWords.work CoeffRows.work RegisterBatch.buildWork Guard.work Guard.cap
  unfold responseShape cap rowCount at *
  dsimp only at *
  infer_instance

set_option maxHeartbeats 5000000 in
-- Normalize all three arithmetic headers and graph dimensions.
instance response_growth : Growth (fun s => ResponseWords.work (responseShape s)) := by
  unfold ResponseWords.work ResponseWords.count Route.price Rank.ceiling Guard.work Guard.cap
  haveI := potential_growth
  unfold responseShape cap at *
  dsimp only at *
  infer_instance

instance sum_growth : Growth sumPrice := by
  unfold sumPrice Guard.work Guard.cap cap
  dsimp only
  infer_instance

attribute [charge_atom] fee
instance fee_growth : Growth fee := by
  unfold fee
  infer_instance

set_option maxHeartbeats 3000000 in
-- Compare layouts for the two projected frames.
instance state_growth : Growth (fun x : State => fee x.1.2.1) :=
  Growth.comp fee (fun x : State => x.1.2.1)
    (inferInstance : Growth.MetricPath (fun x : State => x.1.2.1)).le

end BlockFlow.Impl.Fair.WeightLoop
