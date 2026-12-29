import BlockFlow.Impl.CMGGame.LocalSelectWork
import BlockFlow.Impl.CMGGame.LocalCommitWords
import MachineKit.Retain

/-! # One physical rounded cut-matching round

The round replays its sign row, selects the cut, runs the actual
fair solver on local common-grid capacities, and appends the
matching prefix. Only fixed-size controls and local sparse arrays
move between these precompiled regions. -/

namespace BlockFlow.Impl.CMGGame.LocalRoundWords

open Engine Engine.RationalWords MachineKit.Control
open BlockFlow.Impl.Fair.PairWords

/-- Graph, public ratios, fair geometry and controls, rational
scale guard, raw flow magnitude and selector cap. -/
abbrev Static := NaturalCapsWords.Graph × NaturalCapsWords.Params × Retained.Shared × Retained.Controls × Nat × Nat × Nat
abbrev State := Static × HistoryReplay.Env × LocalFlagsWords.Input × Nat
abbrev Input := State × List Nat
abbrev Output := State

def graph (s : State) := s.1.1
def params (s : State) := s.1.2.1
def shared (s : State) := s.1.2.2.1
def controls (s : State) := s.1.2.2.2.1
def guard (s : State) := s.1.2.2.2.2.1
def rawMass (s : State) := s.1.2.2.2.2.2.1
def selectorCap (s : State) := s.1.2.2.2.2.2.2
def hist (s : State) := s.2.1
def flags (s : State) := s.2.2.1
def status (s : State) := s.2.2.2

def selectPrepare (x : Input) : LocalSelectWords.Input × Static := ((hist x.1,flags x.1,x.2,selectorCap x.1),x.1.1)
def selectStage (x : Input) : LocalSelectWords.Output × Static := (LocalSelectWords.output (selectPrepare x).1,x.1.1)
def selectCore : Algorithm LocalSelectWords.output := ⟨LocalSelectWords.plan.kernel,LocalSelectWords.publicWork,LocalSelectWords.public_solves⟩
def selectPlan : Algorithm selectStage := (selectCore.first Static).prepare selectPrepare

abbrev SelectSaved := HistoryReplay.Env × List Nat × List Nat × Nat × Nat × Nat × Nat

def fairPrepare (z : LocalSelectWords.Output × Static) : LocalFairWords.Input × SelectSaved :=
  let f := z.1.2.1
  let s := z.2
  (((s.1,s.2.1,0,z.1.2.2.1,z.1.2.2.2.1,LocalFlagsWords.weight f,[]),s.2.2.1,s.2.2.2.1),
    z.1.1,LocalFlagsWords.parent f,LocalFlagsWords.removed f,s.2.2.2.2.1,s.2.2.2.2.2.1,s.2.2.2.2.2.2,z.1.2.2.2.2)
def fairStage (z : LocalSelectWords.Output × Static) : LocalFairWords.Output × SelectSaved :=
  (LocalFairWords.output (fairPrepare z).1,(fairPrepare z).2)
def fairCore : Algorithm LocalFairWords.output := ⟨LocalFairWords.plan.kernel,LocalFairWords.work,LocalFairWords.solves⟩
def fairFrame (z : (LocalSelectWords.Output × Static) × List Nat) : LocalFairWords.Input × SelectSaved :=
  let a := fairPrepare z.1
  let x := a.1.1
  (((x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,z.2),a.1.2),a.2)
def fairInit := (Algorithm.appendRowsDefault Nat (fun _ : LocalSelectWords.Output × Static => 0)).map fairFrame
def fairPlan : Algorithm fairStage := (fairInit.thenDo (fairCore.first SelectSaved)).congr (by intro z; rfl)

abbrev CommitSaved := List Nat × Nat × Nat × Nat × Nat

def commitPrepare (z : LocalFairWords.Output × SelectSaved) : LocalCommitWords.Input × CommitSaved :=
  ((z.1,z.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1),z.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1,z.2.2.2.2.2.2.1,z.2.2.2.2.2.2.2)
def finish (z : LocalCommitWords.Output × CommitSaved) : State :=
  let x := z.1.1
  let c := x.1
  ((NaturalCapsWords.graph c,NaturalCapsWords.params c,x.2.1,x.2.2,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1),
    z.1.2.1,(NaturalCapsWords.n c,NaturalCapsWords.actual c,z.2.1,z.1.2.2.1),if z.1.2.2.2=1 ∧ z.2.2.2.2.2=1 then 1 else 0)
def commitStage (z : LocalFairWords.Output × SelectSaved) : Output :=
  finish (LocalCommitWords.output (commitPrepare z).1,(commitPrepare z).2)
def commitCore : Algorithm LocalCommitWords.output := ⟨LocalCommitWords.plan.kernel,LocalCommitWords.work,LocalCommitWords.solves⟩
def commitPlan : Algorithm commitStage := ((commitCore.first CommitSaved).prepare commitPrepare).map finish

def output (x : Input) : Output := commitStage (fairStage (selectStage x))
def plan : Algorithm output := (selectPlan.thenDo fairPlan).thenDo commitPlan

def work (x : Input) := LocalSelectWords.publicWork (selectPrepare x).1+
  LocalFairWords.work (fairPrepare (selectStage x)).1+
  LocalCommitWords.work (commitPrepare (fairStage (selectStage x))).1+5

-- Sketch: The retained three-stage composition pays the checked
-- stage fees and four fixed frame actions.
theorem solves : plan.kernel.Solves (fun x y => y=output x) work := by
  apply plan.correct.bound
  intro x
  change (1+LocalSelectWords.publicWork (selectPrepare x).1)+(2+LocalFairWords.work (fairPrepare (selectStage x)).1)+
    (1+LocalCommitWords.work (commitPrepare (fairStage (selectStage x))).1+1)≤_
  unfold work
  omega

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 4000000
set_option synthInstance.maxSize 65536

noncomputable def selectTree : InvariantProgram selectPlan.kernel := .thenDo (.infer _) (InvariantProgram.retain LocalSelectWords.code LocalSelectWords.tree Static)
noncomputable def fairTree : InvariantProgram fairPlan.kernel := .thenDo (.infer _) (InvariantProgram.retain LocalFairWords.code LocalFairWords.tree SelectSaved)
noncomputable def commitTree : InvariantProgram commitPlan.kernel := .thenDo (.thenDo (.infer _) (InvariantProgram.retain LocalCommitWords.code LocalCommitWords.tree CommitSaved)) (.infer _)
noncomputable def tree : InvariantProgram plan.kernel := .thenDo (.thenDo selectTree fairTree) commitTree

noncomputable def code := compile_invariant_region(tree)

end BlockFlow.Impl.CMGGame.LocalRoundWords
