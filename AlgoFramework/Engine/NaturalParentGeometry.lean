import Engine.NaturalParentRanks
import Engine.NaturalParentEdges
import Engine.RationalWords
import Engine.PlanAllocation

/-! # Compact parent graph from retained edge and rank scratch

Gather one local edge record containing its original ID, two
compact endpoint ranks, and canonical capacity. Gather the top
label of each active vertex once, with zero assigned to the dummy
exterior when present. The global arrays and rank scratch remain
available for the subsequent clear/child traversal.
-/

namespace Engine.NaturalParentGeometry

open Engine Engine.Library MachineKit.Control

abbrev Edge := Nat × Nat × Nat × RationalWords.Words
abbrev Input := Nat × Nat × List (Nat × Nat) × List RationalWords.Words × List Nat ×
  List Nat × NaturalParentRanks.Scratch × Radix.Cursor
abbrev Local := Nat × Nat × Nat × List Edge × List Nat

def n (x : Input) : Nat := x.1
def m (x : Input) : Nat := x.2.1
def ends (x : Input) : List (Nat × Nat) := x.2.2.1
def capacities (x : Input) : List RationalWords.Words := x.2.2.2.1
def labels (x : Input) : List Nat := x.2.2.2.2.1
def vertices (x : Input) : List Nat := x.2.2.2.2.2.1
def scratch (x : Input) : NaturalParentRanks.Scratch := x.2.2.2.2.2.2.1
def retained (x : Input) : Radix.Cursor := x.2.2.2.2.2.2.2
def active (x : Input) : Nat := (vertices x).length
def size (x : Input) : Nat := min (n x) (active x+1)
def edgeCount (x : Input) : Nat := (retained x).1

def rank (x : Input) (v : Nat) : Nat :=
  if Coordinates.read (scratch x).1 v = 0 then active x
  else Coordinates.read (scratch x).2 v

def orig (x : Input) (i : Nat) : Nat :=
  Coordinates.read (retained x).2 i%(m x+1)

def edge (x : Input) (i : Nat) : Edge :=
  let e := orig x i
  let uv := (ends x)[e]?.getD (0,0)
  (e,rank x uv.1,rank x uv.2,(capacities x)[e]?.getD RationalWords.zero)

def top (x : Input) (i : Nat) : Nat :=
  if i < active x then Coordinates.read (labels x) (Coordinates.read (vertices x) i) else 0

def localData (x : Input) : Local :=
  (size x,active x,edgeCount x,(List.range (edgeCount x)).map (edge x),
    (List.range (size x)).map (top x))

def output (x : Input) : Input × Local := (x,localData x)

def plan : Algorithm output :=
  ((Algorithm.fillRows edgeCount edge).thenDo
    (Algorithm.fillRows (fun z : Input × List Edge => size z.1) (fun z i => top z.1 i))).map
    (fun z => (z.1.1,size z.1.1,active z.1.1,edgeCount z.1.1,z.1.2,z.2))

-- Sketch: Both new arrays allocate and fill once at their
-- local sizes. No global vertex or edge traversal occurs.
theorem plan_cost (x : Input) : plan.cost x ≤ 3*edgeCount x+3*size x+9 := by
  change (edgeCount x+1+(2*edgeCount x+3))+(size x+1+(2*size x+3))+1 ≤ _
  omega

def work (x : Input) : Nat := 3*edgeCount x+3*size x+9

theorem solves : plan.kernel.Solves (fun x y => y = output x) work :=
  plan.correct.bound plan_cost

instance : Growth work := by
  unfold work edgeCount size n active retained vertices
  infer_instance

noncomputable def tree : InvariantProgram plan.kernel := .infer _

set_option maxHeartbeats 4000000 in
-- Both local gathers retain the full original graph layout.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end Engine.NaturalParentGeometry
