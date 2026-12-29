import BlockFlow.Impl.CMGGame.LocalSetupWords
import BlockFlow.Impl.CMGGame.NaturalCapsRetain
import BlockFlow.Impl.CMGGame.LocalFlagsWords
import Engine.RationalHistoryStore
import MachineKit.Retain

/-! # Shared degree and history initialization for a compact node

Scan the parent degrees once. Retain actual degree numerators,
reduce the padded column for replay, and allocate the sparse
history's public round/record slots. The initial removal mask
is zero. No allocation is sized by the global graph. -/

namespace BlockFlow.Impl.CMGGame.LocalSeedWords

open Engine Engine.RationalWords MachineKit.Control
open BlockFlow.Impl.CMGPrep
open LocalSetupWords

abbrev Input := LocalSetupWords.Output
/-- Initial state uses the same product layout as the subsequent
local round. The seed only depends on the primitive field types. -/
abbrev SeedStatic := NaturalCapsWords.Graph × NaturalCapsWords.Params × Shared × FairControls × Nat × Nat × Nat
abbrev SeedState := SeedStatic × HistoryReplay.Env × LocalFlagsWords.Input × Nat
abbrev Output := SeedState × Nat × Control
abbrev Weighted := NaturalWeightsWords.Output × (Control × Shared)

def prepare (x : Input) : NaturalWeightsWords.Input × (Control × Shared) := (x.2.1,x.1,x.2.2)
def weighted (x : Input) : Weighted := (NaturalWeightsWords.output x.2.1,x.1,x.2.2)
def weightCore : Algorithm NaturalWeightsWords.output := ⟨NaturalWeightsWords.plan.kernel,NaturalWeightsWords.work,NaturalWeightsWords.solves⟩
def weightPlan : Algorithm weighted := (weightCore.first (Control × Shared)).prepare prepare

abbrev Saved := NaturalWeightsWords.Input × List Nat × Nat × Control × Shared
abbrev Reduced := List Words × Saved

def reducePrepare (z : Weighted) : NaturalCapsWords.Output × Saved :=
  ((NaturalWeightsWords.D z.1.1,z.1.2.2.1),z.1.1,z.1.2.1,z.1.2.2.2,z.2)
def reduced (z : Weighted) : Reduced := (NaturalCapsWords.capWords (reducePrepare z).1,(reducePrepare z).2)
def batch : Algorithm NaturalCapsWords.capWords := ⟨NaturalCapsWords.capPlan.kernel,NaturalCapsWords.capWork,NaturalCapsWords.cap_solves⟩
def reducePlan : Algorithm reduced := (batch.first Saved).prepare reducePrepare

abbrev Seeded := HistoryReplay.Env × Saved

def seedPrepare (z : Reduced) : HistoryReplay.SeedInput × Saved :=
  let c := z.2.2.2.2.1
  let G := z.2.1
  ((cap c,F c,NaturalWeightsWords.n G,NaturalWeightsWords.m G+2*NaturalWeightsWords.n G,T c,z.1),z.2)
def seeded (z : Reduced) : Seeded := (HistoryReplay.seed (seedPrepare z).1,z.2)
def seedCore : Algorithm HistoryReplay.seed := ⟨HistoryReplay.seedPlan.kernel,HistoryReplay.seedWork,HistoryReplay.seed_solves⟩
def seedPlan : Algorithm seeded := (seedCore.first Saved).prepare seedPrepare

def n (z : Seeded) := NaturalWeightsWords.n z.2.1
def parentCopy (z : Seeded) := (List.range (n z)).map (Coordinates.read (NaturalWeightsWords.parent z.2.1))
def copyPlan := Algorithm.fillRows n (fun z => Coordinates.read (NaturalWeightsWords.parent z.2.1))
def removedPlan := Algorithm.appendRowsDefault Nat (fun z : Seeded × List Nat => n z.1)

def finish (z : (Seeded × List Nat) × List Nat) : Output :=
  let s := z.1.1.2
  let c := s.2.2.2.1
  let G := s.1
  let static : SeedStatic := (G,params c,s.2.2.2.2,fairControls c (NaturalWeightsWords.n G) 0,cap c,fairMass c*(φ c).2,cap c)
  ((static,z.1.1.1,(NaturalWeightsWords.n G,s.2.1,z.1.2,z.2),1),s.2.2.1,c)
def finishPlan : Algorithm (fun z : Seeded => finish ((z,parentCopy z),List.replicate (n z) 0)) := (copyPlan.thenDo removedPlan).map finish

def output (x : Input) : Output :=
  let z := seeded (reduced (weighted x))
  finish ((z,parentCopy z),List.replicate (n z) 0)
def plan : Algorithm output := ((weightPlan.thenDo reducePlan).thenDo seedPlan).thenDo finishPlan

def work (x : Input) := NaturalWeightsWords.work x.2.1+NaturalCapsWords.capWork (reducePrepare (weighted x)).1+
  HistoryReplay.seedWork (seedPrepare (reduced (weighted x))).1+4*NaturalWeightsWords.n x.2.1+10

-- Sketch: Add the degree scan, its one canonical reduction pass,
-- the public history allocation, and two vertex-wide mask arrays.
theorem solves : plan.kernel.Solves (fun x y => y=output x) work := by
  apply plan.correct.bound
  intro x
  change (1+NaturalWeightsWords.work x.2.1)+(1+NaturalCapsWords.capWork (reducePrepare (weighted x)).1)+
    (1+HistoryReplay.seedWork (seedPrepare (reduced (weighted x))).1)+
    (NaturalWeightsWords.n x.2.1+1+(2*NaturalWeightsWords.n x.2.1+3)+(NaturalWeightsWords.n x.2.1+1)+1)≤_
  unfold work
  omega

set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 4000000
set_option synthInstance.maxSize 65536

noncomputable def weightTree : InvariantProgram weightPlan.kernel := .thenDo (.infer _) (InvariantProgram.retain NaturalWeightsWords.code NaturalWeightsWords.tree (Control × Shared))
noncomputable def reduceTree : InvariantProgram reducePlan.kernel := .thenDo (.infer _) (InvariantProgram.retain NaturalCapsWords.capCode NaturalCapsWords.capTree Saved)
noncomputable def seedTree : InvariantProgram seedPlan.kernel := .thenDo (.infer _) (InvariantProgram.retain HistoryReplay.seedCode HistoryReplay.seedTree Saved)
noncomputable def tree : InvariantProgram plan.kernel := .thenDo (.thenDo (.thenDo weightTree reduceTree) seedTree) (.infer _)
noncomputable def code := compile_invariant_region(tree)

end BlockFlow.Impl.CMGGame.LocalSeedWords
