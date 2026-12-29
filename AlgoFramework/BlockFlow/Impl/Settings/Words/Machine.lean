import BlockFlow.Impl.Settings.Words.Execution.Geometry
import BlockFlow.Impl.Settings.Words.Execution.Iteration
import BlockFlow.Impl.Settings.Words.Execution.Finish

/-! Complete compiled public settings. Every fraction division
and comparison uses previously materialized operands. The only
variable-length computations are charged binary logarithms and
publicly capped powers. -/

namespace BlockFlow.Impl.Settings.Words.Execution
open Engine MachineKit.Control

instance : Growth (fun x : Input => rangeFee (geometryInput x)) :=
  geometryCode.nextGrowth geometrySolves rangeFee

def precisionPlan : Algorithm precisionInput :=
  (geometryPlan.thenDo ((rangePlan.first RangeInput).prepare
    (fun z : RangeInput => (z,z)))).map (fun z => (z.2.2.1,z.2.2.2,z.1))
def precisionFee (x : Input) := geometryFee x+rangeFee (geometryInput x)+2
instance : Growth precisionFee := by unfold precisionFee; infer_instance
attribute [charge_atom] precisionFee

-- Sketch: Preserve the two prepared records through each actual
-- range action, charging the surrounding projections once.
theorem precisionPlan_cost (x : Input) : precisionPlan.cost x≤precisionFee x := by
  change geometryPlan.cost x+(1+rangePlan.cost (geometryInput x))+1≤_
  have hg := geometryPlan_cost x
  have hr := rangePlan_cost (geometryInput x)
  unfold precisionFee rangeFee at *
  omega

theorem precisionSolves :
    precisionPlan.kernel.Solves (fun x y=>y=precisionInput x) precisionFee :=
  precisionPlan.correct.bound precisionPlan_cost
noncomputable def precisionTree : InvariantProgram precisionPlan.kernel :=
  .thenDo (.thenDo (.cached geometryCode geometryTree)
    (.thenDo (.infer _) (InvariantProgram.retain rangeCode rangeTree RangeInput))) (.infer _)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
noncomputable def precisionCode := compile_invariant_region(precisionTree)

instance : Growth (fun x : Input => iterationFee (precisionInput x)) :=
  precisionCode.nextGrowth precisionSolves iterationFee
instance : Growth (fun x : PrecisionInput => finishFee (iteration x,x)) :=
  iterationCode.nextGrowth iterationSolves finishFee
instance : Growth (fun x : Input => finishFee (iteration (precisionInput x),precisionInput x)) :=
  precisionCode.nextGrowth precisionSolves (fun x => finishFee (iteration x,x))

def plan : Algorithm settings :=
  ((precisionPlan.thenDo iterationPlan).thenDo
    ((finishPlan.first (Param × Geometry)).prepare
      (fun z : FinishInput => (z,z.2.1,z.2.2.1)))).map
    (fun z => (z.2.1,z.2.2,z.1))
def fee (x : Input) := precisionFee x+iterationFee (precisionInput x)+
  finishFee (iteration (precisionInput x),precisionInput x)+2
instance : Growth fee := by unfold fee; infer_instance
attribute [charge_atom] fee

-- Sketch: The precision, iteration and final width computations
-- are traversed once. The frame costs are included in each bill.
theorem plan_cost (x : Input) : plan.cost x≤fee x := by
  change precisionPlan.cost x+iterationPlan.cost (precisionInput x)+
    (1+finishPlan.cost (iteration (precisionInput x),precisionInput x))+1≤_
  have hp := precisionPlan_cost x
  have hi := iterationPlan_cost (precisionInput x)
  have hf := finishPlan_cost (iteration (precisionInput x),precisionInput x)
  unfold fee
  omega

-- Sketch: The extra local arithmetic frames cost only a fixed
-- additive constant over the original source logarithm bill.
theorem fee_eq (x : Input) : fee x=work x+24 := by
  unfold fee precisionFee geometryFee paramFee rangeFee iterationFee finishFee work
  omega

theorem solves : plan.kernel.Solves (fun x y=>y=settings x) fee := plan.correct.bound plan_cost
noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.thenDo (.cached precisionCode precisionTree)
    (.cached iterationCode iterationTree))
    (.thenDo (.infer _) (InvariantProgram.retain finishCode finishTree (Param × Geometry)))) (.infer _)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Settings.Words.Execution
