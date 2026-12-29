import Engine.FixedGridTrialStaged
import Engine.FixedGridSelectedStaged

/-! Extend the staged sampler controller with the staged equation
test. Both changes preserve the mathematical update and its checked
outer iteration invariant. A constant expansion factor covers all
nested branch overhead. -/

namespace Engine.FixedGrid.Storage

def advancePlanStagedRoot : Algorithm (fun z : TickInput => advance z.1 z.2.1 z.2.2) :=
  let choose := (samplePlanStaged.first AdvanceContext).prepare
    (fun z : TickInput => (sampleInput z.1 z.2.1 z.2.2,(z.1.1,z.1.2.1,z.1.2.2.1,z.2.1)))
  choose.thenDo (selectedPlanStaged.prepare (fun z : Nat × AdvanceContext =>
    (z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2,z.1)))

def tickPlanStagedRoot : Algorithm (fun z : TickInput => tick z.1 z.2.1 z.2.2) :=
  Algorithm.branch (fun z : TickInput => stopped z.1 z.2.1)
    (Algorithm.act (fun z : TickInput => z.2.1)) advancePlanStagedRoot

theorem tickPlanStagedRoot_cost_le (z : TickInput) :
    tickPlanStagedRoot.cost z ≤ 2*tickPlanStaged.cost z := by
  have h := selectedPlanStaged_cost_le (selectedInput z.1 z.2.1 z.2.2)
  change 1+max 1 (1+samplePlanStaged.cost (sampleInput z.1 z.2.1 z.2.2)+
    (1+selectedPlanStaged.cost (selectedInput z.1 z.2.1 z.2.2))) ≤
    2*(1+max 1 (1+samplePlanStaged.cost (sampleInput z.1 z.2.1 z.2.2)+
      (1+selectedPlan.cost (selectedInput z.1 z.2.1 z.2.2))))
  omega

def flatTickPlanStagedRoot :
    Algorithm (fun z : FlatEnv × Mutable × Nat => flatStep z.1 z.2.1 z.2.2) :=
  tickPlanStagedRoot.prepare (fun z : FlatEnv × Mutable × Nat => (z.1.2.2,z.2.1,drawAt z.1.2.1 z.2.2))

def flatIterationPlanStagedRoot : Algorithm flatLoopNext :=
  ((flatTickPlanStagedRoot.first (FlatEnv × Nat)).prepare
    (fun z : FlatLoopState => ((z.1.1,z.1.2,z.2),(z.1.1,z.2)))).map
      (fun y => ((y.2.1,y.1),y.2.2+1))

theorem flatIterationPlanStagedRoot_cost_le (z : FlatLoopState) :
    flatIterationPlanStagedRoot.cost z ≤ 2*flatIterationPlanStaged.cost z := by
  have h := tickPlanStagedRoot_cost_le (z.1.1.2.2,z.1.2,drawAt z.1.1.2.1 z.2)
  change 1+(1+tickPlanStagedRoot.cost (z.1.1.2.2,z.1.2,drawAt z.1.1.2.1 z.2))+1 ≤
    2*(1+(1+tickPlanStaged.cost (z.1.1.2.2,z.1.2,drawAt z.1.1.2.1 z.2))+1)
  omega

theorem flatLoopStagedRootExpansion :
    Kernel.Expansion flatLoopBody flatIterationPlanStagedRoot.kernel 8 := by
  constructor
  intro x y k h
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨z,i,hr,rfl,hi⟩ := flatIterationPlanStagedRoot.correct x
  have h₁ := flatIterationPlanStagedRoot_cost_le x
  have h₂ := flatIterationPlanStaged_cost_le x
  exact ⟨i,hr,by omega⟩

end Engine.FixedGrid.Storage
