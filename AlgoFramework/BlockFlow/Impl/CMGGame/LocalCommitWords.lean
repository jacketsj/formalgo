import BlockFlow.Impl.CMGGame.LocalFairWords
import BlockFlow.Impl.CMGGame.LocalFlagsWords
import BlockFlow.Impl.CMGPrep.MatchingWordsWork
import Engine.RationalHistoryStore
import MachineKit.Retain

/-! # Commit a local fair answer to sparse matching history

The old removal mask is updated only after a successful matching.
The retained fair cut supplies three local vertex columns and the
old graph supplies a sparse endpoint copy. The exact matching
kernel then appends its occupied prefix to the fixed-stride arena. -/

namespace BlockFlow.Impl.CMGGame.LocalCommitWords

open Engine Engine.RationalWords MachineKit.Control
open BlockFlow.Impl.Fair.PairWords
open BlockFlow.Impl.CMGPrep
open LocalFlagsWords

/-- Fair reply, history, old removed bits, scale guard, raw mass cap. -/
abbrev Input := LocalFairWords.Output × HistoryReplay.Env × List Nat × Nat × Nat
abbrev Output := LocalFairWords.Input × HistoryReplay.Env × List Nat × Nat

def caps (x : Input) := x.1.1.1
def graph (x : Input) := NaturalCapsWords.graph (caps x)
def n (x : Input) := NaturalCapsWords.n (caps x)
def m (x : Input) := NaturalCapsWords.m (caps x)
def fair (x : Input) := x.1.2.1
def fairGrid (x : Input) := x.1.2.2
def cut (x : Input) := (fair x).2.1
def phi (x : Input) : Words := (((NaturalCapsWords.params (caps x)).1.1,0),(NaturalCapsWords.params (caps x)).1.2)
def flags (x : Input) : LocalFlagsWords.Input := (n x,NaturalCapsWords.actual (caps x),NaturalWeightsWords.parent (graph x),x.2.2.1)
def commitInput (x : Input) : LocalFlagsWords.CommitInput := (flags x,cut x)
def targetInput (x : Input) : LocalFlagsWords.TargetInput := (commitInput x,NaturalCapsWords.active (caps x),NaturalCapsWords.side (caps x))
def blockedCell (x : Input) (i : Nat) : Nat := if blocked (commitInput x) i then 1 else 0

def blockedPlan := Algorithm.fillRows n blockedCell
abbrev Blocked := Input × List Nat
def targetsPlan := Algorithm.fillRows (fun z : Blocked => n z.1) (fun z => targetCell (targetInput z.1))
abbrev Targeted := Blocked × List Nat
def removedPlan := Algorithm.fillRows (fun z : Targeted => n z.1.1) (fun z => removedNext (commitInput z.1.1))
abbrev Removed := Targeted × List Nat
def endsPlan := Algorithm.fillRows (fun z : Removed => m z.1.1.1) (fun z => Coordinates.read (NaturalWeightsWords.ends (graph z.1.1.1)))
abbrev Columns := Removed × List (Nat × Nat)

def columns (x : Input) : Columns :=
  ((((x,(List.range (n x)).map (blockedCell x)),targets (targetInput x)),removedTable (commitInput x)),
    (List.range (m x)).map (Coordinates.read (NaturalWeightsWords.ends (graph x))))
def columnsPlan : Algorithm columns := ((blockedPlan.thenDo targetsPlan).thenDo removedPlan).thenDo endsPlan

abbrev Held := LocalFairWords.Input × HistoryReplay.Env × List Nat × List Nat × Nat

def assemble (z : Columns) : MatchingWords.Input × Held :=
  let x := z.1.1.1.1
  let p := phi x
  let den := fairGrid x
  let rawCap := 2*m x*(den*(12*p.1.1+1)*x.2.2.2.2)
  (((x.2.2.2.1,p),(den,rawCap,n x,m x,z.2,z.1.1.1.2,(fair x).2.2),(24*NaturalWeightsWords.D (graph x),z.1.1.2)),
    x.1.1,x.2.1,x.2.2.1,z.1.2,(fair x).1)

def matchingCore : Algorithm MatchingWords.output := ⟨MatchingWords.plan.kernel,MatchingWords.work,MatchingWords.solves⟩
def matchingStage (z : Columns) : MatchingWords.Output × Held := (MatchingWords.output (assemble z).1,(assemble z).2)
def matchingPlan : Algorithm matchingStage := (matchingCore.first Held).prepare assemble

abbrev CommitSaved := LocalFairWords.Input × List Nat × List Nat × Nat × Nat

def commitPrepare (z : MatchingWords.Output × Held) : HistoryReplay.CommitInput × CommitSaved :=
  ((z.2.2.1,z.1.1),z.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2,z.1.2.1)
def committed (z : (HistoryReplay.Env × List ReplayDelta.Edge) × CommitSaved) : Output :=
  (z.2.1,z.1.1,z.2.2.2.1,if z.2.2.2.2.1=1 ∧ z.2.2.2.2.2=1 then 1 else 0)
def commitStage (z : MatchingWords.Output × Held) : Output :=
  let a := commitPrepare z
  committed ((HistoryReplay.commit a.1,a.1.2),a.2)
def commitCore : Algorithm (fun x : HistoryReplay.CommitInput => (HistoryReplay.commit x,x.2)) :=
  ⟨HistoryReplay.keepCommitPlan.kernel,HistoryReplay.keepWork,HistoryReplay.keepCommit_solves⟩
def commitPlan : Algorithm commitStage := ((commitCore.first CommitSaved).prepare commitPrepare).map committed

def output (x : Input) : Output := commitStage (matchingStage (columns x))
def plan : Algorithm output := (columnsPlan.thenDo matchingPlan).thenDo commitPlan

def work (x : Input) := 9*n x+3*m x+18+MatchingWords.work (assemble (columns x)).1+
  HistoryReplay.keepWork (commitPrepare (matchingStage (columns x))).1+3

-- Sketch: Four local indexed fills and two retained checked
-- kernels account for every read, allocation and write.
theorem solves : plan.kernel.Solves (fun x y => y=output x) work := by
  apply plan.correct.bound
  intro x
  change (n x+1+(2*n x+3))+(n x+1+(2*n x+3))+(n x+1+(2*n x+3))+(m x+1+(2*m x+3))+
    (1+MatchingWords.work (assemble (columns x)).1)+(1+HistoryReplay.keepWork (commitPrepare (matchingStage (columns x))).1+1)≤_
  unfold work
  omega

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 4000000
set_option synthInstance.maxSize 65536

noncomputable def columnsTree : InvariantProgram columnsPlan.kernel := .infer _
noncomputable def matchingTree : InvariantProgram matchingPlan.kernel := .thenDo (.infer _) (InvariantProgram.retain MatchingWords.code MatchingWords.tree Held)
noncomputable def commitTree : InvariantProgram commitPlan.kernel := .thenDo (.thenDo (.infer _) (InvariantProgram.retain HistoryReplay.commitCode HistoryReplay.commitTree CommitSaved)) (.infer _)
noncomputable def tree : InvariantProgram plan.kernel := .thenDo (.thenDo columnsTree matchingTree) commitTree

noncomputable def code := compile_invariant_region(tree)

end BlockFlow.Impl.CMGGame.LocalCommitWords
