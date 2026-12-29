import Engine.FixedGridTrialStagedRoot
import Engine.FixedGridEquationFlagPlan

/-!
# Parametric local arithmetic and sampler plans

The same finite mathematical transition can use a different certified
plan for its root search, selected block update or sampler. Expose
these independent plan boundaries rather than coupling representation
choices to the stopping controller.
-/

namespace Engine.FixedGrid.BlockTransition

def solveRatePlanWith (root : Algorithm Equation.autoSolve) : Algorithm solveRate :=
  (BlockSolve.rootInputPlan.map (fun z => (z,rootRate z))).thenDo (root.first Parts)

def planWithRoot (root : Algorithm Equation.autoSolve) : Algorithm transition :=
  let first := solverInputPlan.thenDo (solveRatePlanWith root)
  let init := ((first.first Input).prepare (fun x : Input => (x,x))).map
    (fun z => ((z.2.1,updateHeader z.2.2 z.1),z.1.1))
  (init.thenDo (Updates.blockPlan.first Parts)).map Prod.swap

end Engine.FixedGrid.BlockTransition

namespace Engine.FixedGrid.Storage

def blockStepPlanWith (localPlan : Algorithm BlockTransition.transition) : Algorithm blockStep :=
  let localPlan := gatherPlan.thenDo localPlan
  let root := (localPlan.first BlockContext).prepare (fun x : SelectedInput =>
    (blockRequest x,(x.2.2.1,blockCoordinate x,selectedBlock x,x.2.2.2.1)))
  root.thenDo (applyBlockPlan.prepare (fun z : BlockTransition.Output × BlockContext =>
    (z.2.1,z.2.2.1,z.2.2.2.1,z.1,z.2.2.2.2)))

def selectedPlanWith (block : Algorithm blockStep) : Algorithm selectedStep :=
  Algorithm.branch (fun x : SelectedInput => x.2.2.2.2 < x.2.2.1.1) priceStepPlan
    (Algorithm.branch (fun x : SelectedInput => x.2.2.2.2 < x.2.2.1.1+x.2.2.1.2.1)
      block (Algorithm.act (fun x : SelectedInput => x.2.2.2.1)))

def tickPlanWith (sampler : Algorithm sample) (selected : Algorithm selectedStep) :
    Algorithm (fun z : TickInput => tick z.1 z.2.1 z.2.2) :=
  let choose := (sampler.first AdvanceContext).prepare
    (fun z : TickInput => (sampleInput z.1 z.2.1 z.2.2,(z.1.1,z.1.2.1,z.1.2.2.1,z.2.1)))
  let advance := choose.thenDo (selected.prepare (fun z : Nat × AdvanceContext =>
    (z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2,z.1)))
  Algorithm.branch (fun z : TickInput => stopped z.1 z.2.1)
    (Algorithm.act (fun z : TickInput => z.2.1)) advance

def flatIterationPlanWith (body : Algorithm (fun z : TickInput => tick z.1 z.2.1 z.2.2)) :
    Algorithm flatLoopNext :=
  let flat := body.prepare (fun z : FlatEnv × Mutable × Nat => (z.1.2.2,z.2.1,drawAt z.1.2.1 z.2.2))
  ((flat.first (FlatEnv × Nat)).prepare
    (fun z : FlatLoopState => ((z.1.1,z.1.2,z.2),(z.1.1,z.2)))).map
      (fun y => ((y.2.1,y.1),y.2.2+1))

def flatIterationFlagPlan : Algorithm flatLoopNext :=
  flatIterationPlanWith (tickPlanWith samplePlanStaged
    (selectedPlanWith (blockStepPlanWith (BlockTransition.planWithRoot Equation.autoFlagPlan))))

/-- The word flag has exactly the same charge as the already staged
Boolean plan. The source result and explicit live invariant remain
the original flat trial. -/
theorem flatLoopFlagExpansion :
    Kernel.Expansion flatLoopBody flatIterationFlagPlan.kernel 8 := by
  constructor
  intro x y k h
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨z,i,hr,rfl,hi⟩ := flatIterationFlagPlan.correct x
  have h₁ := flatIterationPlanStagedRoot_cost_le x
  have h₂ := flatIterationPlanStaged_cost_le x
  change i ≤ flatIterationPlanStagedRoot.cost x at hi
  exact ⟨i,hr,by omega⟩

end Engine.FixedGrid.Storage
