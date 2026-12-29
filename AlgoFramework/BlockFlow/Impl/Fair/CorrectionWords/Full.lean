import BlockFlow.Impl.Fair.CorrectionWords.Leaf

/-! # One program for all contractions and the final postorder scan -/

namespace BlockFlow.Impl.Fair.CorrectionWords.Full
open Engine MachineKit.Control

abbrev Input := Leaf.Input
def prefixRun (x : Input) : Input := (Loop.output x.1,x.2)
def output (x : Input) := Leaf.output (prefixRun x)
def prefixPlan : Algorithm prefixRun :=
  (⟨Loop.controller,Loop.work,Loop.solves⟩ : Algorithm Loop.output).first Leaf.Order
def plan : Algorithm output := prefixPlan.thenDo Leaf.plan
def work (x : Input) := Loop.work x.1 + Leaf.work (prefixRun x)

theorem solves : plan.kernel.Solves (fun x y => y = output x) work := plan.correct

set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

noncomputable def startCode := Loop.code.first Leaf.Order
noncomputable def startTree : InvariantProgram prefixPlan.kernel :=
  .retain Loop.code Loop.tree Leaf.Order

theorem starts : prefixPlan.kernel.Solves (fun x y => y = prefixRun x)
    (fun x => Loop.work x.1) := prefixPlan.correct

instance : Growth work := by
  letI := Growth.fst (B := Leaf.Order) Loop.work
  letI := startCode.nextGrowth starts Leaf.work
  unfold work
  infer_instance

attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.cached startCode startTree) (.cached Leaf.code Leaf.tree)

noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.CorrectionWords.Full
