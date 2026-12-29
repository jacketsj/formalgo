import BlockFlow.Impl.Fair.RoutingShadow

/-! # Polynomial envelopes for the composed routing budget

Use the two original segment headers to bound the sparse setup.
For the loop, the comparison layout and the known inverse length
suffice even when guards fail.
-/

namespace BlockFlow.Impl.Fair.RoutingWords
open Engine Engine.RationalWords WeightLoop MachineKit.Control

set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 3000000

instance stepsGrowth : Growth steps := by
  unfold steps HalfSum.work widths rate count cap Guard.work Guard.cap
  dsimp only
  infer_instance

instance scalesGrowth : Growth (fun x => SparseMaxQuotient.work (prepare x).1) := by
  haveI : Growth (fun x => SegmentSums.work (prepare x).1.1.1) := by
    refine @SegmentSums.projected Input _ (fun x => (prepare x).1.1.1) ?_ ?_ ?_
    all_goals unfold prepare request paired setup sums cap; dsimp only; infer_instance
  haveI : Growth (fun x => SegmentSums.work (prepare x).1.1.2) := by
    refine @SegmentSums.projected Input _ (fun x => (prepare x).1.1.2) ?_ ?_ ?_
    all_goals unfold prepare request paired setup sums cap; dsimp only; infer_instance
  unfold SparseMaxQuotient.work MaxQuotient.work Guard.work Guard.cap
  unfold prepare request paired setup sums cap at *
  dsimp only at *
  infer_instance

attribute [charge_atom] setupPrice
instance setupGrowth : Growth setupPrice := by
  unfold setupPrice
  infer_instance

def work (x : Input) := setupPrice x + Solve.work (initialState x)
def result (x : Input) := Solve.result (initialState x)
def program : Algorithm result := prefixPlan.thenDo Solve.program

theorem solves : program.kernel.Solves (fun x y => y = result x) work := by
  apply program.correct.bound
  intro x
  change prefixPlan.cost x + Solve.program.cost (initialState x) ≤ _
  rw [Solve.program_cost]
  exact Nat.add_le_add (prefix_price x) le_rfl

attribute [charge_atom] work
instance workGrowth : Growth work := by
  haveI : Growth (fun x => Solve.work (shadow x)) := Growth.comp Solve.work shadow shadow_metric
  unfold work
  simp only [solve_price]
  infer_instance

end BlockFlow.Impl.Fair.RoutingWords
