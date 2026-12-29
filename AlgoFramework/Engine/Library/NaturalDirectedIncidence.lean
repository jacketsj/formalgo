import Engine.Library.NaturalIncidenceEndpointCorrect

/-! # One physical table for outgoing and incoming incidence

Separate the two endpoint roles into two ranges of row keys.
Rows 0 through n-1 are outgoing fibers; rows n through 2n-1
are incoming fibers. The shared endpoint incidence backend
retains an edge's original ID and handles loops without duplicate
entries within either role.
-/

namespace Engine.Library.NaturalIncidence.Directed

open Engine Engine.Library MachineKit.Control

abbrev Input := Endpoint.Input

def lifted (x : Input) : Endpoint.Input :=
  (2*x.1,x.2.1,x.2.2.map (fun e => (e.1,x.1+e.2)))

def output (x : Input) : List Nat × List Nat := Endpoint.output (lifted x)

def liftPlan : Algorithm lifted :=
  ((Algorithm.mapCaptured (fun n (e : Nat × Nat) => (e.1,n+e.2))
    (Algorithm.act (fun y : Nat × (Nat × Nat) => (y.2.1,y.1+y.2.2)))).first
    (Nat × Nat)).prepare (fun x : Input => ((x.2.2,x.1),2*x.1,x.2.1)) |>.map
    (fun z => (z.2.1,z.2.2,z.1))

def plan : Algorithm output := liftPlan.thenDo Endpoint.plan

-- Sketch: Each original endpoint row is processed once before
-- the common incidence builder. The latter's work depends only
-- on the declared vertex count and edge count.
theorem plan_cost (x : Input) : plan.cost x ≤ 4*x.2.2.length+4+Endpoint.work (lifted x) := by
  have h := Endpoint.plan_cost (lifted x)
  have h' := Endpoint.solves (lifted x)
  have hc : Endpoint.plan.cost (lifted x) ≤ Endpoint.work (lifted x) := by
    unfold Endpoint.work NaturalIncidence.work Radix.work Radix.bits
      NaturalIncidence.bound NaturalIncidence.radix NaturalIncidence.len at *
    simpa only [Endpoint.keyInput_length,Endpoint.keyInput,List.length_map,List.length_range] using h
  change 1+((x.2.2.map (fun _ => 1+3)).sum+2)+1+Endpoint.plan.cost (lifted x) ≤ _
  simp only [List.map_const',List.sum_replicate,nsmul_eq_mul,Nat.cast_id]
  omega

def work (x : Input) : Nat := 4*x.2.2.length+4+Endpoint.work (lifted x)

theorem solves : plan.kernel.Solves (fun x y => y = output x) work :=
  plan.correct.bound plan_cost

instance : Growth work := by unfold work Endpoint.work lifted; dsimp only; infer_instance

set_option maxHeartbeats 4000000 in
-- Compose the role-label pass with the checked stable CSR backend.
build_word compiled from solves

end Engine.Library.NaturalIncidence.Directed
