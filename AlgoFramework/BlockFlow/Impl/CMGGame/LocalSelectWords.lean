import BlockFlow.Impl.CMGGame.LocalFlagsWords
import BlockFlow.Impl.CMGSelector.SelectWordMachine
import Engine.RationalHistoryRetained
import MachineKit.Retain

/-! # Local physical rounded cut selection

For one actual round, replay the committed matching history
on its fresh sign row. Build the current active list in
source order and run the checked RST selector. Materialize
right membership with the returned logical cursor. The
original history and local removal state are retained for
the succeeding fair call. -/

namespace BlockFlow.Impl.CMGGame.LocalSelectWords

open Engine Engine.RationalWords MachineKit.Control
open LocalFlagsWords

/-- History environment, local structural weights and masks,
new sign row, and public selector guard cap. -/
abbrev Input := HistoryReplay.Env × LocalFlagsWords.Input × List Nat × Nat
abbrev FirstSaved := HistoryReplay.Env × List Nat × Nat
abbrev ReplaySaved := Active × Nat
abbrev SelectSaved := HistoryReplay.Env × LocalFlagsWords.Input × List Nat × Nat
abbrev ReplayOut := (HistoryReplay.Env × HistoryReplay.Acc) × ReplaySaved
abbrev Copied := ReplayOut × List Words
abbrev MarkSaved := SelectSaved × Nat
abbrev Output := HistoryReplay.Env × LocalFlagsWords.Input × List Nat × List Nat × Nat

def firstPrepare (x : Input) : LocalFlagsWords.Input × FirstSaved := (x.2.1,x.1,x.2.2.1,x.2.2.2)
def firstStage (x : Input) : Active × FirstSaved := (active x.2.1,x.1,x.2.2.1,x.2.2.2)
def activeCore : Algorithm active := ⟨activePlan.kernel,activeWork,active_solves⟩
def firstPlan : Algorithm firstStage := (activeCore.first FirstSaved).prepare firstPrepare

def replayPrepare (z : Active × FirstSaved) : HistoryReplay.Input × ReplaySaved := ((z.2.1,z.2.2.1),z.1,z.2.2.2)
def replayStage (z : Active × FirstSaved) : ReplayOut :=
  ((z.2.1,HistoryReplay.output (z.2.1,z.2.2.1)),z.1,z.2.2.2)
def replayCore : Algorithm (fun x : HistoryReplay.Input => (x.1,HistoryReplay.output x)) :=
  ⟨HistoryReplay.keepPlan.kernel,HistoryReplay.work,HistoryReplay.keep_solves⟩
def replayPlan : Algorithm replayStage := (replayCore.first ReplaySaved).prepare replayPrepare

def degreeCopy (z : ReplayOut) := (List.range (HistoryReplay.n z.1.1)).map (Coordinates.read (HistoryReplay.degree z.1.1))
def copyPlan : Algorithm (fun z : ReplayOut => (z,degreeCopy z)) := Algorithm.fillRows (fun z : ReplayOut => HistoryReplay.n z.1.1) (fun z => Coordinates.read (HistoryReplay.degree z.1.1))

def selectPrepare (z : Copied) : CMGSelector.SelectWords.Input × SelectSaved :=
  let p := z.1.1.1
  let acc := z.1.1.2
  let a := z.1.2.1
  ((z.1.2.2,(z.2,acc.2),a.2.2.length,a.2.2),p,a.1,a.2.1,acc.1)
def selectStage (z : Copied) : CMGSelector.SelectWords.Output × SelectSaved :=
  let a := selectPrepare z
  (CMGSelector.SelectWords.output a.1,a.2)
def selectCore : Algorithm CMGSelector.SelectWords.output := ⟨CMGSelector.SelectWords.plan.kernel,CMGSelector.SelectWords.fee,CMGSelector.SelectWords.solves⟩
def selectPlan : Algorithm selectStage := (selectCore.first SelectSaved).prepare selectPrepare

def markPrepare (z : CMGSelector.SelectWords.Output × SelectSaved) : MarkInput × MarkSaved :=
  ((n z.2.2.1,z.1.2.2.2.1,z.1.2.2.2.2),z.2,z.1.2.1)
def markStage (z : CMGSelector.SelectWords.Output × SelectSaved) : Output :=
  let a := markPrepare z
  (z.2.1,z.2.2.1,z.2.2.2.1,marks a.1,min z.2.2.2.2 z.1.2.1)
def markFinish (z : (MarkInput × List Nat) × MarkSaved) : Output :=
  (z.2.1.1,z.2.1.2.1,z.2.1.2.2.1,z.1.2,min z.2.1.2.2.2 z.2.2)
def markCore : Algorithm (fun x : MarkInput => (x,marks x)) := ⟨markPlan.kernel,markWork,marks_solves⟩
def finishPlan : Algorithm markStage := ((markCore.first MarkSaved).prepare markPrepare).map markFinish

def output (x : Input) : Output :=
  let z := replayStage (firstStage x)
  markStage (selectStage (z,degreeCopy z))
def plan : Algorithm output := (((firstPlan.thenDo replayPlan).thenDo copyPlan).thenDo selectPlan).thenDo finishPlan

def work (x : Input) :=
  let z := replayStage (firstStage x)
  activeWork x.2.1+HistoryReplay.work (x.1,x.2.2.1)+3*HistoryReplay.n x.1+CMGSelector.SelectWords.fee (selectPrepare (z,degreeCopy z)).1+
    markWork (markPrepare (selectStage (z,degreeCopy z))).1+9

-- Sketch: All fixed framing overheads are charged and
-- the only additional local copy is one degree vector.
theorem solves : plan.kernel.Solves (fun x y => y=output x) work := by
  apply plan.correct.bound
  intro x
  let z := replayStage (firstStage x)
  change (1+activeWork x.2.1)+(1+HistoryReplay.work (x.1,x.2.2.1))+
    (HistoryReplay.n x.1+1+(2*HistoryReplay.n x.1+3))+(1+CMGSelector.SelectWords.fee (selectPrepare (z,degreeCopy z)).1)+
    (1+markWork (markPrepare (selectStage (z,degreeCopy z))).1+1)≤_
  change _≤activeWork x.2.1+HistoryReplay.work (x.1,x.2.2.1)+3*HistoryReplay.n x.1+CMGSelector.SelectWords.fee (selectPrepare (z,degreeCopy z)).1+markWork (markPrepare (selectStage (z,degreeCopy z))).1+9
  omega

noncomputable def firstTree : InvariantProgram firstPlan.kernel :=
  .thenDo (.infer _) (InvariantProgram.retain activeCode activeTree FirstSaved)
noncomputable def replayTree : InvariantProgram replayPlan.kernel :=
  .thenDo (.infer _) (InvariantProgram.retain HistoryReplay.keepCode HistoryReplay.keepTree ReplaySaved)
noncomputable def selectTree : InvariantProgram selectPlan.kernel :=
  .thenDo (.infer _) (InvariantProgram.retain CMGSelector.SelectWords.code CMGSelector.SelectWords.tree SelectSaved)
noncomputable def finishTree : InvariantProgram finishPlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain markCode markTree MarkSaved)) (.infer _)
noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo firstTree replayTree) (.infer _)) selectTree) finishTree

set_option maxHeartbeats 18000000 in
-- Retain the actual history replay and selector regions.
noncomputable def code := compile_invariant_region(tree)

end BlockFlow.Impl.CMGGame.LocalSelectWords
