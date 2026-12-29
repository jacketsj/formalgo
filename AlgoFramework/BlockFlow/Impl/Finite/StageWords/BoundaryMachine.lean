import BlockFlow.Impl.Finite.StageWords.Boundary

/-! Complete compiled physical stage boundary. Its invariant
exit program is reused on the objective branch, while every
actual static copy, flat slice, penalty update and retry update
has its independent primitive work charge. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Boundary
open Engine Engine.Library MachineKit.Control

-- Sketch: The actual exit receives the same original static
-- arrays and three gathered flat slices of their declared sizes.
theorem exit_work_formula (x : Input) :
    PhysicalExit.work (exitInput x)=2*ArcRowsWords.work x.1.1.1+17*n x+18*m x+
      10*x.1.1.2.2.2.2.1.length+3*x.1.1.2.2.2.1.length+3*n x+4*x.1.1.2.2.1.length+
      (100*ell x)*(6*x.1.1.2.2.2.1.length+5*n x+13*m x+30)+3*originalEdges x+83 := by
  rw [PhysicalExit.work_formula]
  unfold exitInput PhysicalExit.graph PhysicalExit.upper PhysicalExit.lower PhysicalExit.balancePrices
    PhysicalExit.demand PhysicalExit.bits PhysicalExit.originalEdges
  simp only [balanceSlice,List.length_map,List.length_range,n,m]

attribute [charge_atom] work

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 4000000 in
instance : Growth work := by
  letI : Growth (fun x : Input => ArcRowsWords.work x.1.1.1) :=
    Growth.comp ArcRowsWords.work (fun x : Input => x.1.1.1)
      (fun x => Growth.MetricPath.le (u:=fun x : Input => x.1.1.1) x)
  let f := fun x : Input =>
    ClonePlan.work x+6*m x+3*n x+
      (2*ArcRowsWords.work x.1.1.1+17*n x+18*m x+
        10*x.1.1.2.2.2.2.1.length+3*x.1.1.2.2.2.1.length+3*n x+4*x.1.1.2.2.1.length+
        (100*ell x)*(6*x.1.1.2.2.2.1.length+5*n x+13*m x+30)+3*originalEdges x+83)+
      3*(Double.prices (ell x,x.2)).length+Penalty.work (ell x,x.2)+29
  haveI : Growth f := by
    unfold f m n ell originalEdges Double.prices Penalty.work Penalty.flowInput Penalty.slackInput
    dsimp only
    infer_instance
  apply Growth.of_le (g := f)
  intro x
  unfold work f
  rw [exit_work_formula]

/-- Objective exit retains a separately owned copy of the
original environment and cursor for the public retry branch. -/
noncomputable def consumingExitTree : InvariantProgram (preparePlan.thenDo PhysicalExit.plan).kernel :=
  .thenDo (.infer preparePlan.kernel) (.cached PhysicalExit.code PhysicalExit.tree)

noncomputable def objectiveExitTree : InvariantProgram objectiveExitPlan.kernel :=
  .thenDo (.infer clonePlan.kernel) (consumingExitTree.first Input)

noncomputable def objectiveTree : InvariantProgram objectivePlan.kernel :=
  .thenDo objectiveExitTree (.infer replyPlan.kernel)

noncomputable def tree : InvariantProgram plan.kernel :=
  .branch (fun x : Input => x.2.1.1=0) (.infer penaltyPlan.kernel) objectiveTree

set_option maxHeartbeats 20000000 in
set_option synthInstance.maxHeartbeats 3000000 in
set_option synthInstance.maxSize 8192 in
noncomputable def machineCode := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate machineCode solves)

end BlockFlow.Impl.Finite.Outer.StageWords.Boundary
