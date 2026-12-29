import Engine.Library.ShortcutControlWords
import Engine.PlanAllocation
import MachineKit.QuoteInvariantProgram
import MachineKit.WordDispatch

/-! # One-time storage allocation for shortcut elimination

A public pair budget P and merge depth H size the heap arena,
its reusable frame stack, the active-bit vector and the
notification buffer. The microstep fuel pays for at most n
seeds, n selections, each stale incidence, each actual
pairing and two endpoint notifications. No per-vertex arena
or global adjacency array is allocated during elimination. -/

namespace Engine.Library.ShortcutControlWords

open Engine Engine.Library MachineKit.Control

/-- Vertex count, record allowance, pairing allowance, heap
merge depth, and the already initialized sparse arc store. -/
abbrev SeedInput := Nat × Nat × Nat × Nat × ShortcutStoreWords.Store

def seedVertices (x : SeedInput) : Nat := x.1
def recordCap (x : SeedInput) : Nat := x.2.1
def pairCap (x : SeedInput) : Nat := x.2.2.1
def mergeDepth (x : SeedInput) : Nat := x.2.2.2.1
def seedStore (x : SeedInput) : ShortcutStoreWords.Store := x.2.2.2.2

def pushCap (x : SeedInput) : Nat := seedVertices x+2*pairCap x

def heapCap (x : SeedInput) : Nat := (2*mergeDepth x+1)*pushCap x

def initialFuel (x : SeedInput) : Nat := 4*seedVertices x+2*recordCap x+9*pairCap x+1

def seed (x : SeedInput) : State :=
  ((mergeDepth x,0,(0,List.replicate (heapCap x) default),List.replicate (mergeDepth x) default),
    (initialFuel x,0,0,0,seedVertices x,seedVertices x,0,0,0,0,0,0,0,0),
    seedStore x,List.replicate (seedVertices x) 1,List.replicate (2*pairCap x) 0)

abbrev Seed₁ := SeedInput × List HeapWords.Node
abbrev Seed₂ := Seed₁ × List HeapWords.Frame
abbrev Seed₃ := Seed₂ × List Nat
abbrev Seed₄ := Seed₃ × List Nat

def seedFinish (z : Seed₄) : State :=
  let x := z.1.1.1.1
  ((mergeDepth x,0,(0,z.1.1.1.2),z.1.1.2),
    (initialFuel x,0,0,0,seedVertices x,seedVertices x,0,0,0,0,0,0,0,0),seedStore x,z.1.2,z.2)

def seedPlan : Algorithm seed :=
  ((((Algorithm.appendRowsDefault HeapWords.Node heapCap).thenDo (Algorithm.appendRowsDefault HeapWords.Frame (fun z : Seed₁ => mergeDepth z.1))).thenDo
    (Algorithm.appendRowsNat (fun z : Seed₂ => seedVertices z.1.1) (fun _ => 1))).thenDo
      (Algorithm.appendRowsNat (fun z : Seed₃ => 2*pairCap z.1.1.1) (fun _ => 0))).map seedFinish

def seedWork (x : SeedInput) : Nat := heapCap x+mergeDepth x+seedVertices x+2*pairCap x+5

-- Sketch: Four fixed allocations initialize their default
-- rows and the last action installs their shared counters.
theorem seed_solves : seedPlan.kernel.Solves (fun x y => y=seed x) seedWork := by
  apply seedPlan.correct.bound
  intro x
  change (heapCap x+1)+(mergeDepth x+1)+(seedVertices x+1)+(2*pairCap x+1)+1 ≤ _
  unfold seedWork
  omega

set_option synthInstance.maxSize 8192 in
instance : Growth seedWork := by
  haveI : Growth (fun x : SeedInput => x.1) := by infer_instance
  haveI : Growth (fun x : SeedInput => x.2.2.1) := by infer_instance
  haveI : Growth (fun x : SeedInput => x.2.2.2.1) := by infer_instance
  unfold seedWork heapCap pushCap mergeDepth seedVertices pairCap
  infer_instance
attribute [charge_atom] seedWork

noncomputable def seedTree : InvariantProgram seedPlan.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo (.infer _) (.infer _)) (.infer _)) (.infer _)) (.infer _)

set_option maxHeartbeats 12000000 in
-- Preallocate the four independently indexed tables.
noncomputable def seedCode := compile_invariant_region(seedTree)

build_word seedCompiled from (Mobile.certificate seedCode seed_solves)

end Engine.Library.ShortcutControlWords
