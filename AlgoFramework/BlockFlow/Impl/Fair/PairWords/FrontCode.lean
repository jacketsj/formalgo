import BlockFlow.Impl.Fair.PairWords.Front
import MachineKit.MobileGrowth

/-! Keep the independently checked scalar parameter, residual
iteration and forest construction regions. The front end itself
only initializes arrays, moves their handles and projects scalars. -/
namespace BlockFlow.Impl.Fair.PairWords.Front
open Engine Engine.Library Engine.RationalWords MachineKit.Control
open BlockFlow.Impl.Fair BlockFlow.Impl.Fair.ForestWords

-- The residual iteration retains a concrete wide tuple.
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 3000000
set_option maxRecDepth 16000

noncomputable def prepareTree : InvariantProgram preparePlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain Params.code Params.tree Input)) (.infer _)
set_option maxHeartbeats 8000000 in
-- Compile singleton-mask and zero-flow initialization within the retained frame.
noncomputable def prepareCode := compile_invariant_region(prepareTree)

noncomputable def iterateTree : InvariantProgram iteratePlan.kernel :=
  InvariantProgram.retain IterationWords.code IterationWords.tree Scalars
noncomputable def iterateCode := IterationWords.code.first Scalars

def splitForestPlan : Algorithm (fun x : Iterated => (forestInput x,forestSaved x)) :=
  Algorithm.act _
noncomputable def splitTree : InvariantProgram splitForestPlan.kernel := .infer _
set_option maxHeartbeats 4000000 in
-- The split moves two owned arrays to the forest input and retains all others.
noncomputable def splitCode := compile_invariant_region(splitTree)

noncomputable def forestTree : InvariantProgram forestPlan.kernel :=
  .thenDo (.thenDo (.cached splitCode splitTree)
      (InvariantProgram.retain Maximum.retainedCode Maximum.retainedTree ForestSaved)) (.infer _)
set_option maxHeartbeats 4000000 in
-- Reassemble the live iteration state after the previously compiled forest.
noncomputable def forestCode := compile_invariant_region(forestTree)

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.cached prepareCode prepareTree) iterateTree) (.cached forestCode forestTree)

set_option maxHeartbeats 4000000 in
-- All substantial loops already carry their own separately checked code.
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

private instance prepGrowth : Growth prepareWork := by
  unfold prepareWork Params.work paramInput C runtime n m graph Guard.work Guard.cap
  simp only
  infer_instance
private instance : Growth preparePlan.cost :=
  Growth.of_le (g := prepareWork) preparePlan_cost
private instance : Growth splitForestPlan.cost := by
  change Growth (fun _ : Iterated => 1)
  infer_instance
private instance : Growth (fun z : Iterated => IterationWords.work z.1) := Growth.fst IterationWords.work
private instance : Growth iteratePlan.cost := by
  change Growth (fun z : Iterated => IterationWords.work z.1)
  infer_instance
private instance : Growth (fun z : Iterated => Maximum.retainedWork (forestInput z)) := by
  letI : Growth (fun z : Maximum.Input × ForestSaved => Maximum.retainedWork z.1) :=
    Growth.fst Maximum.retainedWork
  exact splitCode.nextGrowth splitForestPlan.correct
    (fun z : Maximum.Input × ForestSaved => Maximum.retainedWork z.1)
private instance : Growth (fun z : Iterated => Maximum.retainedWork (forestInput (iterationStage z))) :=
  iterateCode.nextGrowth iteratePlan.correct (fun z : Iterated => Maximum.retainedWork (forestInput z))

instance workGrowth : Growth work := by
  letI : Growth (fun x : Input => IterationWords.work (prepared x).1) :=
    prepareCode.nextGrowth preparePlan.correct (fun z : Iterated => IterationWords.work z.1)
  letI : Growth (fun x : Input => Maximum.retainedWork (forestInput (iterationStage (prepared x)))) :=
    prepareCode.nextGrowth preparePlan.correct
      (fun z : Iterated => Maximum.retainedWork (forestInput (iterationStage z)))
  unfold work
  infer_instance

attribute [charge_atom] work

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.PairWords.Front
