import Engine.Library.NaturalIncidenceEndpointCorrect
import MachineKit.QuoteInvariantProgram

/-! Ordered tagged incidence for a directed graph. Outgoing
positions occupy the first edge-count occurrences and incoming
positions occupy the second block. Stable grouping by vertex
therefore preserves the original outgoing-then-incoming order.
Each payload word encodes its original edge index and opposite
endpoint. Loops and parallel edges keep both incidences. -/
namespace Engine.Library.OrderedIncidence

open Engine Engine.Library MachineKit.Control

abbrev Input := NaturalIncidence.Endpoint.Input
abbrev CSR := List Nat × List Nat

def eIndex (x : Input) (i : Nat) := if i<x.2.1 then i else i-x.2.1
def endpoints (x : Input) (i : Nat) := Coordinates.read x.2.2 (eIndex x i)
def key (x : Input) (i : Nat) :=
  if i<x.2.1 then (endpoints x i).1 else (endpoints x i).2
def tag (x : Input) (i : Nat) :=
  eIndex x i*(x.1+1)+(if i<x.2.1 then (endpoints x i).2 else (endpoints x i).1)
def keys (x : Input) : NaturalIncidence.Input :=
  (x.1,(List.range (2*x.2.1)).map (key x))
def indexed (x : Input) : CSR := NaturalIncidence.output (keys x)
def output (x : Input) : CSR := ((indexed x).1,(indexed x).2.map (tag x))

def keysPlan : Algorithm (fun x : Input => (x,keys x)) :=
  (Algorithm.fillRows (fun x : Input => 2*x.2.1) key).map
    (fun z => (z.1,z.1.1,z.2))

def indexedPlan : Algorithm (fun x : Input => (x,indexed x)) :=
  (keysPlan.thenDo ((NaturalIncidence.plan.first Input).prepare
    (fun z : Input × NaturalIncidence.Input => (z.2,z.1)))).map Prod.swap

def tagsPlan : Algorithm (fun z : Input × CSR => (z.2.1,z.2.2.map (tag z.1))) :=
  ((Algorithm.fillRows (fun z : Input × CSR => z.2.2.length)
    (fun z i => tag z.1 (Coordinates.read z.2.2 i))).map
      (fun z => (z.1.2.1,z.2))).congr (fun z => by
        congr 1
        change (List.range z.2.2.length).map (tag z.1 ∘ Coordinates.read z.2.2) = _
        rw [← List.map_map,FlatRuns.read_range])

def plan : Algorithm output := indexedPlan.thenDo tagsPlan

def work (x : Input) := NaturalIncidence.work (keys x)+12*x.2.1+12

theorem payload_length (x : Input) : (indexed x).2.length=2*x.2.1 := by
  rw [indexed,NaturalIncidence.Endpoint.payload_length]
  simp [NaturalIncidence.len,keys]

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have h := NaturalIncidence.plan_cost (keys x)
  change NaturalIncidence.plan.cost (keys x) ≤ NaturalIncidence.work (keys x) at h
  change (2*x.2.1+1+(2*(2*x.2.1)+3)+1)+
    (1+NaturalIncidence.plan.cost (keys x))+1+
    ((indexed x).2.length+1+(2*(indexed x).2.length+3)+1) ≤ _
  rw [payload_length]
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

instance : Growth work := by
  unfold work NaturalIncidence.work Radix.work Radix.bits NaturalIncidence.bound
    NaturalIncidence.radix NaturalIncidence.len keys
  simp only [List.length_map,List.length_range]
  infer_instance

noncomputable def tree : InvariantProgram plan.kernel := .infer _
set_option maxHeartbeats 5000000 in
-- Compile the shared stable incidence grouping and tagged payload pass.
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end Engine.Library.OrderedIncidence
