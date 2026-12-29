import Engine.FixedGridSelectedStep
import Engine.FixedGridEquationStaged

/-!
# Reuse the staged equation test in the selected-block transition

Only the local root test changes its implementation. The staged
plan returns the same root, represented rate and column updates.
Its constant-factor work bound is composed through the original
plan's sparse gather and shared storage writes.
-/

namespace Engine.FixedGrid.BlockTransition

def solveRatePlanStaged : Algorithm solveRate :=
  (BlockSolve.rootInputPlan.map (fun z => (z,rootRate z))).thenDo (Equation.autoPlanStaged.first Parts)

theorem solveRatePlanStaged_cost_le (x : BlockSolve.Input) :
    solveRatePlanStaged.cost x ≤ 2*solveRatePlan.cost x := by
  have h := Equation.autoPlanStaged_cost_le (BlockSolve.rootInput x)
  change BlockSolve.rootInputPlan.cost x+1+Equation.autoPlanStaged.cost (BlockSolve.rootInput x) ≤
    2*(BlockSolve.rootInputPlan.cost x+1+Equation.autoPlan.cost (BlockSolve.rootInput x))
  omega

def planStaged : Algorithm transition :=
  let first := solverInputPlan.thenDo solveRatePlanStaged
  let init := ((first.first Input).prepare (fun x : Input => (x,x))).map
    (fun z => ((z.2.1,updateHeader z.2.2 z.1),z.1.1))
  (init.thenDo (Updates.blockPlan.first Parts)).map Prod.swap

theorem planStaged_cost_le (x : Input) : planStaged.cost x ≤ 2*plan.cost x := by
  have h := solveRatePlanStaged_cost_le (solverInput x)
  change 1+(solverInputPlan.cost x+solveRatePlanStaged.cost (solverInput x))+1+
    Updates.blockPlan.cost (x.1,updateHeader x.2 (solveRate (solverInput x)))+1 ≤
      2*(1+(solverInputPlan.cost x+solveRatePlan.cost (solverInput x))+1+
        Updates.blockPlan.cost (x.1,updateHeader x.2 (solveRate (solverInput x)))+1)
  omega

end Engine.FixedGrid.BlockTransition

namespace Engine.FixedGrid.Storage

def blockStepPlanStaged : Algorithm blockStep :=
  let localPlan := gatherPlan.thenDo BlockTransition.planStaged
  let root := (localPlan.first BlockContext).prepare (fun x : SelectedInput =>
    (blockRequest x,(x.2.2.1,blockCoordinate x,selectedBlock x,x.2.2.2.1)))
  root.thenDo (applyBlockPlan.prepare (fun z : BlockTransition.Output × BlockContext =>
    (z.2.1,z.2.2.1,z.2.2.2.1,z.1,z.2.2.2.2)))

theorem blockStepPlanStaged_cost_le (x : SelectedInput) :
    blockStepPlanStaged.cost x ≤ 2*blockStepPlan.cost x := by
  have h := BlockTransition.planStaged_cost_le (gather (blockRequest x))
  change 1+(gatherPlan.cost (blockRequest x)+BlockTransition.planStaged.cost (gather (blockRequest x)))+
    (1+applyBlockPlan.cost (blockWriteInput x)) ≤
      2*(1+(gatherPlan.cost (blockRequest x)+BlockTransition.plan.cost (gather (blockRequest x)))+
        (1+applyBlockPlan.cost (blockWriteInput x)))
  omega

def selectedPlanStaged : Algorithm selectedStep :=
  Algorithm.branch (fun x : SelectedInput => x.2.2.2.2 < x.2.2.1.1) priceStepPlan
    (Algorithm.branch (fun x : SelectedInput => x.2.2.2.2 < x.2.2.1.1+x.2.2.1.2.1)
      blockStepPlanStaged (Algorithm.act (fun x : SelectedInput => x.2.2.2.1)))

theorem selectedPlanStaged_cost_le (x : SelectedInput) :
    selectedPlanStaged.cost x ≤ 2*selectedPlan.cost x := by
  have h := blockStepPlanStaged_cost_le x
  change 1+max (priceStepPlan.cost x) (1+max (blockStepPlanStaged.cost x) 1) ≤
    2*(1+max (priceStepPlan.cost x) (1+max (blockStepPlan.cost x) 1))
  omega

end Engine.FixedGrid.Storage
