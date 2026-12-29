import Engine.RationalHistoryReplayWord
import Engine.PlanAllocation
import Engine.RetainedFold
import MachineKit.QuoteInvariantProgram
import MachineKit.WordDispatch

/-! # Fixed-stride physical matching history

Allocate all round headers and the sparse matching arena
once per local game. Committing a matching writes only its
occupied prefix and one header, preserving old rows and
the fixed capacity. No dynamic append copies the prior
matching history. Malformed oversized replies are clipped
at the same sparse stride as the reference state. -/

namespace Engine.RationalWords.HistoryReplay

open Engine MachineKit.Control

abbrev SeedInput := Nat × Nat × Nat × Nat × Nat × List Words

def seed (x : SeedInput) : Env :=
  (x.1,x.2.1,x.2.2.1,x.2.2.2.1,0,x.2.2.2.2.2,List.replicate x.2.2.2.2.1 0,
    List.replicate (x.2.2.2.1*x.2.2.2.2.1) default)

def seedPlan : Algorithm seed :=
  (((Algorithm.appendRowsDefault Nat (fun x : SeedInput => x.2.2.2.2.1)).thenDo
    (Algorithm.appendRowsDefault ReplayDelta.Edge (fun z : SeedInput × List Nat => z.1.2.2.2.1*z.1.2.2.2.2.1))).map
      (fun z => (z.1.1.1,z.1.1.2.1,z.1.1.2.2.1,z.1.1.2.2.2.1,0,z.1.1.2.2.2.2.2,z.1.2,z.2)))

def seedWork (x : SeedInput) := x.2.2.2.2.1+x.2.2.2.1*x.2.2.2.2.1+3

-- Sketch: The two fixed-size allocations and a scalar
-- frame construction are the only initialization costs.
theorem seed_solves : seedPlan.kernel.Solves (fun x y => y=seed x) seedWork := by
  apply seedPlan.correct.bound
  intro x
  change x.2.2.2.2.1+1+(x.2.2.2.1*x.2.2.2.2.1+1)+1≤_
  unfold seedWork; omega

abbrev CommitInput := Env × List ReplayDelta.Edge
abbrev Write := Nat × List ReplayDelta.Edge
abbrev CommitSaved := Nat × Nat × Nat × Nat × Nat × List Words × List Nat
abbrev WriteInput := Write × List ReplayDelta.Edge

def commitLength (x : CommitInput) := min (stride x.1) x.2.length

def writeStep (p : Write) (s : List ReplayDelta.Edge) (i : Nat) := s.set (p.1+i) (Coordinates.read p.2 i)
def writeOutput (x : CommitInput) := (List.range (commitLength x)).foldl (writeStep (stride x.1*rounds x.1,x.2)) (history x.1)

def commit (x : CommitInput) : Env :=
  (cap x.1,grid x.1,n x.1,stride x.1,rounds x.1+1,degree x.1,(counts x.1).set (rounds x.1) (commitLength x),writeOutput x)

def commitPrepare (x : CommitInput) : (Nat × Write × List ReplayDelta.Edge) × CommitSaved :=
  ((commitLength x,(stride x.1*rounds x.1,x.2),history x.1),cap x.1,grid x.1,n x.1,stride x.1,rounds x.1+1,degree x.1,(counts x.1).set (rounds x.1) (commitLength x))

def writePlan := Algorithm.rangeFoldKeeping writeStep

def commitFinish (z : WriteInput × CommitSaved) : Env × List ReplayDelta.Edge :=
  ((z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1,z.2.2.2.2.2.2.1,z.2.2.2.2.2.2.2,z.1.2),z.1.1.2)

def markCount (x : CommitInput) : CommitInput :=
  ((cap x.1,grid x.1,n x.1,stride x.1,rounds x.1,degree x.1,(counts x.1).set (rounds x.1) (commitLength x),history x.1),x.2)

def move (x : CommitInput) : (Nat × Write × List ReplayDelta.Edge) × CommitSaved :=
  ((commitLength x,(stride x.1*rounds x.1,x.2),history x.1),cap x.1,grid x.1,n x.1,stride x.1,rounds x.1+1,degree x.1,counts x.1)

def keepCommitPlan : Algorithm (fun x : CommitInput => (commit x,x.2)) :=
  ((((Algorithm.act markCount).thenDo (Algorithm.act move)).thenDo (writePlan.first CommitSaved)).map commitFinish).congr (by intro x; rfl)

def commitPlan : Algorithm commit := keepCommitPlan.map Prod.fst

def commitWork (x : CommitInput) := 2*stride x.1+8

-- Sketch: Write at most one sparse-stride row prefix.
-- The two framing actions and the loop overhead are fixed.
theorem commit_solves : commitPlan.kernel.Solves (fun x y => y=commit x) commitWork := by
  apply commitPlan.correct.bound
  intro x
  change 1+1+(2*commitLength x+3+1)+1+1≤_
  unfold commitWork
  have h : commitLength x ≤ stride x.1 := min_le_left _ _
  omega

instance : Growth seedWork := by unfold seedWork; infer_instance
instance : Growth commitWork := by unfold commitWork stride; infer_instance

noncomputable def seedTree : InvariantProgram seedPlan.kernel := .infer _
def keepWork (x : CommitInput) := commitWork x

theorem keepCommit_solves : keepCommitPlan.kernel.Solves (fun x y => y=(commit x,x.2)) keepWork := by
  apply keepCommitPlan.correct.bound
  intro x
  change 1+1+(2*commitLength x+3+1)+1 ≤ _
  have h : commitLength x ≤ stride x.1 := min_le_left _ _
  unfold keepWork commitWork; omega

instance : Growth keepWork := by unfold keepWork; infer_instance

noncomputable def commitTree : InvariantProgram keepCommitPlan.kernel := .thenDo (.thenDo (.thenDo (.infer _) (.infer _)) (.infer _)) (.infer _)

noncomputable def seedCode := compile_invariant_region(seedTree)
noncomputable def commitCode := compile_invariant_region(commitTree)

build_word seedCompiled from (Mobile.certificate seedCode seed_solves)
build_word commitCompiled from (Mobile.certificate commitCode keepCommit_solves)

end Engine.RationalWords.HistoryReplay
