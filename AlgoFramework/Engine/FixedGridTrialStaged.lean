import Engine.FixedGridTrialInvariant
import Engine.NaturalMassTreeStaged

/-!
# Staged lookup in the explicit flat-trial controller

The same mathematical transition uses the same sampler trees and
same arithmetic writes. The two ticket guards are explicit branches,
so a caller retaining a larger immutable environment does not
materialize the guard result as an unrecognized decidable eliminator.
The added work is at most four scalar stages per actual tick.
-/

namespace Engine.FixedGrid.Storage
open Engine.NaturalMassTree

def columnPlanStaged : Algorithm columnPick :=
  (((Forest.selectAtPlanStaged.first ColumnReplyFrame).prepare (fun x : ColumnFrame =>
    (columnForestInput x,columnReplyFrame x))).map
      (fun z => columnFinish z.2 z.1)).prepare columnFrame

theorem columnPlanStaged_cost_le (x : ColumnRequest) :
    columnPlanStaged.cost x ≤ columnPlan.cost x+2 := by
  have h := Forest.selectAtPlanStaged_cost_le (columnForestInput (columnFrame x))
  change 1+(1+Forest.selectAtPlanStaged.cost (columnForestInput (columnFrame x))+1) ≤
    1+(1+Forest.selectAtPlan.cost (columnForestInput (columnFrame x))+1)+2
  omega

def finishPlanStaged : Algorithm finishPick :=
  Algorithm.branch (fun x : Nat × TopReplyFrame => x.1 < optionCount x.2)
    (Algorithm.act Prod.fst)
    (Algorithm.branch (fun x : Nat × TopReplyFrame => x.1 < optionCount x.2+x.2.1.1)
      (columnPlanStaged.prepare secondRequest)
      (Algorithm.act (fun x : Nat × TopReplyFrame => optionCount x.2)))

theorem finishPlanStaged_cost_le (x : Nat × TopReplyFrame) :
    finishPlanStaged.cost x ≤ finishPlan.cost x+2 := by
  have h := columnPlanStaged_cost_le (secondRequest x)
  change 1+max 1 (1+max (1+columnPlanStaged.cost (secondRequest x)) 1) ≤
    1+max 1 (1+max (1+columnPlan.cost (secondRequest x)) 1)+2
  omega

def samplePlanStaged : Algorithm sample :=
  ((selectPlanStaged.first TopReplyFrame).prepare (fun x : SampleInput =>
    (topInput x,topReplyFrame x))).thenDo finishPlanStaged

theorem samplePlanStaged_cost_le (x : SampleInput) :
    samplePlanStaged.cost x ≤ samplePlan.cost x+4 := by
  have h₁ := selectPlanStaged_cost_le (topInput x)
  have h₂ := finishPlanStaged_cost_le (select (topInput x),topReplyFrame x)
  change 1+selectPlanStaged.cost (topInput x)+
      finishPlanStaged.cost (select (topInput x),topReplyFrame x) ≤
    1+selectPlan.cost (topInput x)+finishPlan.cost (select (topInput x),topReplyFrame x)+4
  omega

def advancePlanStaged : Algorithm (fun z : TickInput => advance z.1 z.2.1 z.2.2) :=
  let choose := (samplePlanStaged.first AdvanceContext).prepare
    (fun z : TickInput => (sampleInput z.1 z.2.1 z.2.2,(z.1.1,z.1.2.1,z.1.2.2.1,z.2.1)))
  choose.thenDo (selectedPlan.prepare (fun z : Nat × AdvanceContext =>
    (z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2,z.1)))

def tickPlanStaged : Algorithm (fun z : TickInput => tick z.1 z.2.1 z.2.2) :=
  Algorithm.branch (fun z : TickInput => stopped z.1 z.2.1)
    (Algorithm.act (fun z : TickInput => z.2.1)) advancePlanStaged

theorem tickPlanStaged_cost_le (z : TickInput) : tickPlanStaged.cost z ≤ tickPlan.cost z+4 := by
  have h := samplePlanStaged_cost_le (sampleInput z.1 z.2.1 z.2.2)
  change 1+max 1 (1+samplePlanStaged.cost (sampleInput z.1 z.2.1 z.2.2)+
    (1+selectedPlan.cost (selectedInput z.1 z.2.1 z.2.2))) ≤
    1+max 1 (1+samplePlan.cost (sampleInput z.1 z.2.1 z.2.2)+
      (1+selectedPlan.cost (selectedInput z.1 z.2.1 z.2.2)))+4
  omega

def flatTickPlanStaged :
    Algorithm (fun z : FlatEnv × Mutable × Nat => flatStep z.1 z.2.1 z.2.2) :=
  tickPlanStaged.prepare (fun z : FlatEnv × Mutable × Nat => (z.1.2.2,z.2.1,drawAt z.1.2.1 z.2.2))

def flatIterationPlanStaged : Algorithm flatLoopNext :=
  ((flatTickPlanStaged.first (FlatEnv × Nat)).prepare
    (fun z : FlatLoopState => ((z.1.1,z.1.2,z.2),(z.1.1,z.2)))).map
      (fun y => ((y.2.1,y.1),y.2.2+1))

theorem flatIterationPlanStaged_cost_le (z : FlatLoopState) :
    flatIterationPlanStaged.cost z ≤ flatIterationPlan.cost z+4 := by
  have h := tickPlanStaged_cost_le (z.1.1.2.2,z.1.2,drawAt z.1.1.2.1 z.2)
  change 1+(1+tickPlanStaged.cost (z.1.1.2.2,z.1.2,drawAt z.1.1.2.1 z.2))+1 ≤
    1+(1+tickPlan.cost (z.1.1.2.2,z.1.2,drawAt z.1.1.2.1 z.2))+1+4
  omega

/-- The explicit invariant remains on the very same mathematical
body; only the compiler's implementation and constant work factor
are different. -/
theorem flatLoopStagedExpansion : Kernel.Expansion flatLoopBody flatIterationPlanStaged.kernel 5 := by
  constructor
  intro x y k h
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨z,i,hr,rfl,hi⟩ := flatIterationPlanStaged.correct x
  have hc := flatIterationPlanStaged_cost_le x
  exact ⟨i,hr,by omega⟩

end Engine.FixedGrid.Storage
