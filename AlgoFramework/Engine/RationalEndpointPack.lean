import Engine.RationalEndpointFold
import Engine.PlanAllocation

/-! # Prepare a physical endpoint scan from shared graph arrays

The source header specifies a rational cap, vertex count, edge
count and scan mode. Endpoint indices, edge values and selection
bits reside in separate retained arrays. One indexed pass packs
records, then one allocation initializes the vertex table.
-/

namespace Engine.RationalWords.EndpointPack

abbrev Source := Nat × Nat × Nat × Nat × List (Nat × Nat) × List Words × List Nat
abbrev Compact := Nat × Nat × Nat × EndpointFold.Records

def edges (x : Source) : List (Nat × Nat) := x.2.2.2.2.1
def values (x : Source) : List Words := x.2.2.2.2.2.1
def masks (x : Source) : List Nat := x.2.2.2.2.2.2
def vertexCount (x : Source) : Nat := x.2.1
def edgeCount (x : Source) : Nat := x.2.2.1
def mode (x : Source) : Nat := x.2.2.2.1

def record (x : Source) (i : Nat) : EndpointFold.Record :=
  let e := (edges x)[i]?.getD (0,0)
  let a := (values x)[i]?.getD zero
  if mode x = 1 then (e.1,e.2,2,1,a)
  else (e.1,e.2,1,1,if (masks x)[i]?.getD 0 = 0 ∨ e.1 = e.2 then zero else a)

def compact (x : Source) : Compact :=
  (x.1,vertexCount x,edgeCount x,(List.range (edgeCount x)).map (record x))

def finish (z : Compact × List Words) : EndpointFold.Input :=
  ((z.1.1,z.1.2.2.1,z.1.2.2.2),1,z.2)

def pack (x : Source) : EndpointFold.Input :=
  finish (compact x,List.replicate (vertexCount x) zero)

def compactPlan : Algorithm compact :=
  (Algorithm.fillRows edgeCount record).map
    (fun z => (z.1.1,vertexCount z.1,edgeCount z.1,z.2))

def plan : Algorithm pack :=
  (compactPlan.thenDo (Algorithm.appendRows (fun z : Compact => z.2.1)
    (fun _ => zero))).map finish

-- Sketch: Pack one fixed-width edge row and initialize one
-- fixed-width rational vertex row per coordinate.
theorem plan_cost (x : Source) : plan.cost x ≤ 3*(vertexCount x+edgeCount x)+10 := by
  change (edgeCount x+1+(2*edgeCount x+3)+1) +
    (vertexCount x+1+(2*vertexCount x+3))+1 ≤ _
  omega

theorem solves : plan.kernel.Solves (fun x y => y = pack x)
    (fun x => 3*(vertexCount x+edgeCount x)+10) :=
  plan.correct.bound plan_cost

open MachineKit.Control

instance : Growth (fun x : Source => 3*(vertexCount x+edgeCount x)+10) := by
  unfold vertexCount edgeCount
  infer_instance

set_option maxHeartbeats 2000000 in
-- The two allocation regions share a large fixed-width product layout.
build_word compiled from solves

end Engine.RationalWords.EndpointPack
