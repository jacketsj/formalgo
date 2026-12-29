import BlockFlow.Impl.Fair.ResponsePlan

/-! Count the generated potential records before charging both readers. -/

namespace BlockFlow.Impl.Fair.ResponseWords

open Engine Engine.RationalWords MachineKit.Control

def count (x : Input) := x.1.2.2.1

theorem rows_length (x : Input) : (rows x).1.length = count x := by
  simp only [rows,PotentialWords.output,SegmentSums.build,RowBatch.build]
  rw [RowBatch.output_rows _ _ _ _ _ (by simp [RowBatch.allocated]),List.length_map,
    List.length_range]
  rfl

def work (x : Input) :=
  PotentialWords.work x.1 + 1 + (4*count x+7+1) +
    Route.price x.2.1.length (count x) x.2.2.2.2.2.2.1.length
      x.2.2.1 x.2.2.2.1 x.2.2.2.2.1

-- Sketch: The actual transpose volume controls the reduction.
-- The subsequent passes depend only on the input lengths and caps.
theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  change PotentialWords.plan.cost x.1 + 1 + (AccTable.plan.cost (rows x).1 + 1) +
    Route.plan.cost (prepare (rows x)) ≤ _
  rw [PotentialWords.plan_cost]
  refine le_trans (Nat.add_le_add (Nat.add_le_add le_rfl
    (Nat.add_le_add (AccTable.plan_cost _) le_rfl)) (Route.plan_cost _)) ?_
  simp only [work,Route.work,AccTable.work,prepare,AccTable.output,List.length_map,
    rows_length]
  exact le_rfl

theorem solves : plan.kernel.Solves (fun x y => y = output x) work :=
  plan.correct.bound plan_cost

attribute [charge_atom] work

set_option synthInstance.maxSize 16384 in
set_option synthInstance.maxHeartbeats 2000000 in
-- Use the stored graph and segment fields for all growth estimates.
set_option maxHeartbeats 6000000 in
-- Instance search includes the radix price and all retained columns.
instance : Growth work := by
  haveI : Growth (fun x : Input => PotentialWords.work x.1) := Growth.fst _
  unfold work count Route.price Rank.ceiling Guard.work Guard.cap
  dsimp only
  infer_instance

end BlockFlow.Impl.Fair.ResponseWords
