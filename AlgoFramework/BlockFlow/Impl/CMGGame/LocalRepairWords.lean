import BlockFlow.Impl.CMGGame.LocalSeedWords
import BlockFlow.Impl.CMGGame.LocalRoundWords
import BlockFlow.Impl.Repair.NaturalOuterWords
import MachineKit.Retain

/-! # Physical final repair split

Compute the surviving boundary degree from the same compact parent.
Switch to the repair capacity rule and repair quality parameter.
The fair cut is unioned into the old removal mask only inside the
parent. Its right child is marked complete. -/

namespace BlockFlow.Impl.CMGGame.LocalRepairWords

open Engine Engine.RationalWords MachineKit.Control
open BlockFlow.Impl.CMGPrep
open BlockFlow.Impl.Repair
open BlockFlow.Impl.Fair.PairWords
open LocalSetupWords
open LocalRoundWords

abbrev Input := LocalRoundWords.State × Control
/-- Success flag, recursive-right flag, local split bits. -/
abbrev Output := Nat × Nat × List Nat
abbrev OuterSaved := List Nat × List Nat × Retained.Shared × Control
abbrev Outer := NaturalOuterWords.Output × OuterSaved

def outerPrepare (x : Input) : NaturalOuterWords.Source × OuterSaved :=
  ((graph x.1,LocalFlagsWords.removed (flags x.1)),LocalFlagsWords.weight (flags x.1),LocalFlagsWords.parent (flags x.1),shared x.1,x.2)
def outerStage (x : Input) : Outer := (NaturalOuterWords.output (outerPrepare x).1,(outerPrepare x).2)
def outerCore : Algorithm NaturalOuterWords.output := ⟨NaturalOuterWords.plan.kernel,NaturalOuterWords.work,NaturalOuterWords.solves⟩
def outerPlan : Algorithm outerStage := (outerCore.first OuterSaved).prepare outerPrepare

def fairPrepare (z : Outer) : LocalFairWords.Input :=
  let G := z.1.1.1
  let c := z.2.2.2.2
  ((G,LocalSetupWords.params c,1,z.2.2.1,z.1.1.2,z.2.1,z.1.2),z.2.2.2.1,fairControls c (NaturalWeightsWords.n G) 1)
def fairStage (z : Outer) := LocalFairWords.output (fairPrepare z)
def fairCore : Algorithm LocalFairWords.output := ⟨LocalFairWords.plan.kernel,LocalFairWords.work,LocalFairWords.solves⟩
def fairPlan : Algorithm fairStage := fairCore.prepare fairPrepare

def commitInput (z : LocalFairWords.Output) : LocalFlagsWords.CommitInput :=
  let x := z.1.1
  ((NaturalCapsWords.n x,NaturalCapsWords.actual x,NaturalWeightsWords.parent (NaturalCapsWords.graph x),NaturalCapsWords.side x),z.2.1.2.1)
def finish (z : LocalFairWords.Output × List Nat) : Output := (if z.1.2.1.1=1 then 1 else 0,0,z.2)
def cell (z : LocalFairWords.Output) (i : Nat) := LocalFlagsWords.removedNext (commitInput z) i
def n (z : LocalFairWords.Output) := NaturalCapsWords.n z.1.1
def finishPlan := (Algorithm.fillRows n cell).map finish

def output (x : Input) : Output :=
  let z := fairStage (outerStage x)
  finish (z,LocalFlagsWords.removedTable (commitInput z))
def plan : Algorithm output := (outerPlan.thenDo fairPlan).thenDo finishPlan

def work (x : Input) := NaturalOuterWords.work (outerPrepare x).1+LocalFairWords.work (fairPrepare (outerStage x))+3*NaturalWeightsWords.n (graph x.1)+7

-- Sketch: The boundary scan, fair invocation and one final mask
-- traversal pay their checked fees with the fixed frame overhead.
theorem solves : plan.kernel.Solves (fun x y => y=output x) work := by
  apply plan.correct.bound
  intro x
  change (1+NaturalOuterWords.work (outerPrepare x).1)+(1+LocalFairWords.work (fairPrepare (outerStage x)))+
    (NaturalWeightsWords.n (graph x.1)+1+(2*NaturalWeightsWords.n (graph x.1)+3)+1)≤_
  unfold work
  omega

set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 4000000
set_option synthInstance.maxSize 65536

noncomputable def outerTree : InvariantProgram outerPlan.kernel := .thenDo (.infer _) (InvariantProgram.retain NaturalOuterWords.code NaturalOuterWords.tree OuterSaved)
noncomputable def fairTree : InvariantProgram fairPlan.kernel := .thenDo (.infer _) (.cached LocalFairWords.code LocalFairWords.tree)
noncomputable def tree : InvariantProgram plan.kernel := .thenDo (.thenDo outerTree fairTree) (.infer _)
noncomputable def code := compile_invariant_region(tree)

end BlockFlow.Impl.CMGGame.LocalRepairWords
