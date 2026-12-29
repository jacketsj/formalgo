import BlockFlow.Impl.Fair.UpdatePlan

/-!
# Work of error gathers and signed updates

The second loop uses six registers and six instructions, with its
count and cap inherited from the segmented summation input.
-/

namespace BlockFlow.Impl.Fair.UpdateWords

open Engine Engine.RationalWords MachineKit.Control

def work (x : Input) :=
  SegmentSums.work x.1 + (x.1.2.2.1 + 1 + (2 * x.1.2.2.1 + 3)) +
    (1 + UpdateRows.work (x.1.1,x.2.1,x.1.2.2.1,[]))

-- Sketch: The immutable row count fixes both loop lengths.
theorem plan_cost (x : Input) : plan.cost x = work x := rfl

attribute [charge_atom] work
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 1000000 in
instance : Growth work := by
  haveI : Growth (fun x : Input => SegmentSums.work x.1) := Growth.fst _
  unfold work UpdateRows.work RegisterBatch.buildWork Guard.work Guard.cap
  dsimp only
  infer_instance

theorem solves : plan.kernel.Solves (fun x y => y = output x) work :=
  plan.correct.bound fun x => (plan_cost x).le

end BlockFlow.Impl.Fair.UpdateWords
