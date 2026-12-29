import BlockFlow.Impl.CMGGame.LocalRoundWords
import Engine.RationalHistoryGuard
import MachineKit.MobileGrowth

/-! Guard the sparse committed prefix before writing the history.
All replay arithmetic uses the original public guard. This wrapper
allows one uniform live-size invariant throughout the local game. -/

namespace BlockFlow.Impl.CMGGame.LocalGuardRound
open Engine Engine.RationalWords MachineKit.Control
open BlockFlow.Impl.CMGPrep
open LocalCommitWords
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

abbrev Input := LocalRoundWords.Input
abbrev Output := LocalRoundWords.State
abbrev Saved := LocalCommitWords.CommitSaved

def guardPrepare (z : MatchingWords.Output × Held) : HistoryReplay.CommitInput × Saved := commitPrepare z
def guardedFinish (z : (HistoryReplay.Env × List ReplayDelta.Edge × List ReplayDelta.Edge) × Saved) : LocalCommitWords.Output :=
  (z.2.1,z.1.1,z.2.2.2.1,if z.2.2.2.2.1=1 ∧ z.2.2.2.2.2=1 then 1 else 0)
def guardedCommit (z : MatchingWords.Output × Held) : LocalCommitWords.Output :=
  guardedFinish (HistoryReplay.guardedKeep (guardPrepare z).1,(guardPrepare z).2)
def guardedCore : Algorithm HistoryReplay.guardedKeep := ⟨HistoryReplay.guardedPlan.kernel,HistoryReplay.guardedWork,HistoryReplay.guarded_solves⟩
def guardedPlan : Algorithm guardedCommit := ((guardedCore.first Saved).prepare guardPrepare).map guardedFinish

def front (x : LocalCommitWords.Input) := matchingStage (columns x)
def frontPlan : Algorithm front := columnsPlan.thenDo matchingPlan
def frontWork (x : LocalCommitWords.Input) := 9*n x+3*m x+17+MatchingWords.work (LocalCommitWords.assemble (columns x)).1

theorem front_solves : frontPlan.kernel.Solves (fun x y => y=front x) frontWork := by
  apply frontPlan.correct.bound
  intro x
  change (n x+1+(2*n x+3))+(n x+1+(2*n x+3))+(n x+1+(2*n x+3))+(m x+1+(2*m x+3))+
    (1+MatchingWords.work (LocalCommitWords.assemble (columns x)).1)≤_
  unfold frontWork
  omega

def commit (x : LocalCommitWords.Input) := guardedCommit (front x)
def commitPlan : Algorithm commit := frontPlan.thenDo guardedPlan
def commitWork (x : LocalCommitWords.Input) := frontWork x+HistoryReplay.guardedWork (guardPrepare (front x)).1+2

theorem commit_solves : commitPlan.kernel.Solves (fun x y => y=commit x) commitWork := by
  -- The columns and matching plan carry their own charged costs.
  apply commitPlan.correct.bound
  intro x
  have h := front_solves x
  have hc : frontPlan.cost x≤frontWork x := by
    change (n x+1+(2*n x+3))+(n x+1+(2*n x+3))+(n x+1+(2*n x+3))+(m x+1+(2*m x+3))+
      (1+MatchingWords.work (LocalCommitWords.assemble (columns x)).1)≤_
    unfold frontWork; omega
  change frontPlan.cost x+(1+HistoryReplay.guardedWork (guardPrepare (front x)).1+1)≤_
  unfold commitWork; omega

open LocalRoundWords in
def endStage (z : LocalFairWords.Output × SelectSaved) : Output :=
  finish (commit (LocalRoundWords.commitPrepare z).1,(LocalRoundWords.commitPrepare z).2)
def endCore : Algorithm commit := ⟨commitPlan.kernel,commitWork,commit_solves⟩
def endPlan : Algorithm endStage := ((endCore.first LocalRoundWords.CommitSaved).prepare LocalRoundWords.commitPrepare).map LocalRoundWords.finish

def before (x : Input) := LocalRoundWords.fairStage (LocalRoundWords.selectStage x)
def beforePlan : Algorithm before := LocalRoundWords.selectPlan.thenDo LocalRoundWords.fairPlan
def output (x : Input) := endStage (before x)
def plan : Algorithm output := beforePlan.thenDo endPlan

def work (x : Input) := LocalSelectWords.publicWork (LocalRoundWords.selectPrepare x).1+
  LocalFairWords.work (LocalRoundWords.fairPrepare (LocalRoundWords.selectStage x)).1+
  commitWork (LocalRoundWords.commitPrepare (before x)).1+5

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := by
  apply plan.correct.bound
  intro x
  change (1+LocalSelectWords.publicWork (LocalRoundWords.selectPrepare x).1)+(2+LocalFairWords.work (LocalRoundWords.fairPrepare (LocalRoundWords.selectStage x)).1)+
    (1+commitWork (LocalRoundWords.commitPrepare (before x)).1+1)≤_
  unfold work; omega

set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 4000000
set_option synthInstance.maxSize 65536
noncomputable def frontTree : InvariantProgram frontPlan.kernel := .thenDo LocalCommitWords.columnsTree LocalCommitWords.matchingTree
noncomputable def guardTree : InvariantProgram guardedPlan.kernel := .thenDo (.thenDo (.infer _) (InvariantProgram.retain HistoryReplay.codeGuarded HistoryReplay.treeGuarded Saved)) (.infer _)
noncomputable def commitTree : InvariantProgram commitPlan.kernel := .thenDo frontTree guardTree
noncomputable def commitCode := compile_invariant_region(commitTree)
noncomputable def endTree : InvariantProgram endPlan.kernel := .thenDo (.thenDo (.infer _) (InvariantProgram.retain commitCode commitTree LocalRoundWords.CommitSaved)) (.infer _)
noncomputable def tree : InvariantProgram plan.kernel := .thenDo (.thenDo LocalRoundWords.selectTree LocalRoundWords.fairTree) endTree
noncomputable def code := compile_invariant_region(tree)
end BlockFlow.Impl.CMGGame.LocalGuardRound
