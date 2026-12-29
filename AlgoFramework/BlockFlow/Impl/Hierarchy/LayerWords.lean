import Engine.Library.Compression.Canonical
import Engine.Library.Compression.Size
import Engine.Library.IndexedSortCSRExact
import MachineKit.Retain

/-! # Physical backward hierarchy refinement layer

Each local key pairs one retained level label with the
previous dense suffix rank. Sparse compression yields the
sorted encountered labels and original-index ranks. A
stable indexed CSR sort then emits the actual member
positions in each compact row. It never allocates the key
universe or scans all vertices once per row. -/

namespace BlockFlow.Impl.Hierarchy.LayerWords

open Engine Engine.Library MachineKit.Control

abbrev Input := Nat × Nat × List Nat × List Nat
abbrev Output := List Nat × IndexedSortCSR.Output

def n (x : Input) := x.1
def bound (x : Input) := x.2.1
def labels (x : Input) := x.2.2.1
def ranks (x : Input) := x.2.2.2

def key (x : Input) (i : Nat) :=
  let a := Coordinates.read (labels x) i
  let b := Coordinates.read (ranks x) i
  if a < b then b*b+a else a*a+a+b

-- Sketch: This is the arithmetic definition of Nat.pair.
theorem key_eq (x : Input) (i : Nat) : key x i=Nat.pair (Coordinates.read (labels x) i) (Coordinates.read (ranks x) i) := rfl

def compressed (x : Input) := Compression.compress n bound key x

def compactPlan : Algorithm (fun x : Input => compressed x) := (Compression.plan n bound key).map Prod.snd

def groupKeys (t : Compression.Table) : List (Nat × Nat) := (List.range t.2.length).map (fun i => (Coordinates.read t.2 i,0))
def groupInput (t : Compression.Table) : IndexedSortCSR.Input := (t.1.1,1,groupKeys t)
def grouped (t : Compression.Table) : Output := (t.2,IndexedSortCSR.output (groupInput t))
def groupPlan : Algorithm grouped :=
  (((Algorithm.fillRows (fun t : Compression.Table => t.2.length) (fun t i => (Coordinates.read t.2 i,0))).map
    (fun z => ((z.1.1.1,1,z.2),z.1.2))).thenDo (IndexedSortCSR.plan.first (List Nat))).map Prod.swap

def output (x : Input) : Output := grouped (compressed x)
def plan : Algorithm output := compactPlan.thenDo groupPlan

/-- Actual sparse grouping fee on its resulting compact
row count, bounded below by the public input volume. -/
def work (x : Input) := Compression.work n bound x+IndexedSortCSR.work (groupInput (compressed x))+3*n x+10

-- Sketch: The first plan is the checked compression followed by
-- one projection, without unfolding the radix loop.
theorem compact_cost (x : Input) : compactPlan.cost x=Compression.work n bound x+1 := by
  change (Compression.plan n bound key).cost x+1=_
  rw [Compression.plan_cost]

-- Sketch: Charge key generation and CSR grouping independently.
theorem group_cost (t : Compression.Table) : groupPlan.cost t≤IndexedSortCSR.work (groupInput t)+3*t.2.length+6 := by
  have h := IndexedSortCSR.plan_cost (groupInput t)
  change ((t.2.length+1+(2*t.2.length+3)+1)+IndexedSortCSR.plan.cost (groupInput t))+1≤_
  omega

-- Sketch: The compressed rank table has exactly n entries.
-- Compose the already bounded stages with that fact.
theorem solves : plan.kernel.Solves (fun x y => y=output x) work := by
  apply plan.correct.bound
  intro x
  have hs := Compression.compress_size n bound key x
  have hn : (compressed x).2.length=n x := hs.2.2
  have h := group_cost (compressed x)
  rw [hn] at h
  change compactPlan.cost x+groupPlan.cost (compressed x)≤_
  rw [compact_cost]
  unfold work
  omega

noncomputable def compactTree : InvariantProgram compactPlan.kernel := .infer _
noncomputable def groupTree : InvariantProgram groupPlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain IndexedSortCSR.code IndexedSortCSR.tree (List Nat))) (.infer _)
noncomputable def tree : InvariantProgram plan.kernel := .thenDo compactTree groupTree

set_option maxHeartbeats 16000000 in
-- The original dense rank vector is retained through the
-- sparse row materialization, sharing the checked radix code.
noncomputable def code := compile_invariant_region(tree)

end BlockFlow.Impl.Hierarchy.LayerWords
