import Engine.RationalEndpointFold
import Engine.RationalRowBatch

/-! # Pack computed deltas for the endpoint accumulator

The matching header table already stores the two endpoint
indices. The aligned delta table stores guarded results. One
indexed pass creates the addition/subtraction records; a linear
flag reduction preserves any failed arithmetic in the batch.
-/

namespace Engine.RationalWords.ReplayPack

abbrev Edge := Nat × Nat × Words
abbrev Input := Nat × List Edge × List IndexFold.Acc

def entry (x : Input) (i : Nat) : EndpointFold.Record :=
  let e := (x.2.1[i]?).getD (0,0,zero)
  let a := (x.2.2[i]?).getD (0,zero)
  (e.1,e.2.1,1,2,a.2)

def records (x : Input) : EndpointFold.Records :=
  (List.range x.1).map (entry x)

def flag (xs : List IndexFold.Acc) : Nat :=
  xs.foldl (fun a row => min a row.1) 1

def output (x : Input) : EndpointFold.Records × Nat := (records x,flag x.2.2)

def plan : Algorithm output :=
  (((Algorithm.fillRows (fun x : Input => x.1) entry).map
      (fun z => (z.1.2.2,z.2))).thenDo
    ((Algorithm.fold (fun a (row : IndexFold.Acc) => min a row.1) 1).first
      EndpointFold.Records)).map Prod.swap

-- Sketch: Packing allocates one record per header; the
-- additional flag traversal runs over the computed delta list.
theorem plan_cost (x : Input) : plan.cost x ≤ 3*x.1+x.2.2.length+10 := by
  change (x.1+1+(2*x.1+3)+1)+(1+(x.2.2.length+1+1))+1 ≤ _
  omega

theorem solves : plan.kernel.Solves (fun x y => y = output x)
    (fun x => 3*x.1+x.2.2.length+10) := plan.correct.bound plan_cost

open MachineKit.Control

instance : Growth (fun x : Input => 3*x.1+x.2.2.length+10) := by infer_instance

set_option maxHeartbeats 2000000 in
-- Compile the packed row fill and the subsequent scalar flag fold.
build_word compiled from solves

end Engine.RationalWords.ReplayPack
