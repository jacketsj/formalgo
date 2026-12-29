import Engine.Library.NaturalIncidenceFinite

/-! # Packed incidence at both endpoints in edge order

Emit two interleaved occurrence keys per edge. The stable CSR
backend groups these occurrences by their endpoint and preserves
the occurrence order. Projecting occurrence positions back to
edge indices yields one reference per incidence.
-/

namespace Engine.Library.NaturalIncidence.Endpoint

open Engine Engine.Library MachineKit.Control

abbrev Input := Nat × Nat × List (Nat × Nat)

def edge (x : Input) (i : Nat) : Nat × Nat := (x.2.2[i]?).getD (0,0)

def occurrence (x : Input) (i : Nat) : Nat :=
  let e := edge x (i/2)
  if i%2 = 0 then e.1 else e.2

def keyInput (x : Input) : NaturalIncidence.Input :=
  (x.1,(List.range (2*x.2.1)).map (occurrence x))

def output (x : Input) : List Nat × List Nat :=
  let y := NaturalIncidence.output (keyInput x)
  (y.1,y.2.map (fun i => i/2))

def keyPlan : Algorithm keyInput :=
  (Algorithm.fillRows (fun x : Input => 2*x.2.1) occurrence).map
    (fun x => (x.1.1,x.2))

def payloadPlan : Algorithm (fun x : List Nat × List Nat => (x.1,x.2.map (fun i => i/2))) :=
  (Algorithm.mapItems (fun i : Nat => i/2) (Algorithm.act (fun i : Nat => i/2))).second (List Nat)

def plan : Algorithm output := (keyPlan.thenDo NaturalIncidence.plan).thenDo payloadPlan

theorem keyInput_length (x : Input) : (keyInput x).2.length = 2*x.2.1 := by
  simp [keyInput]

theorem payload_length (x : NaturalIncidence.Input) :
    (NaturalIncidence.output x).2.length = len x := by
  have h := (Radix.order_perm len bound key x).length_eq
  simp [NaturalIncidence.output,FlatRuns.CSR.output,FlatRuns.CSR.counted,FlatRuns.CSR.payload,
    Segments.pack,csrInput,sortedKeys,h]

-- Sketch: Allocate two key entries and project two payload
-- entries per source edge. The central stable radix and CSR
-- work is the same as for the original occurrence sequence.
theorem plan_cost (x : Input) :
    plan.cost x ≤ NaturalIncidence.work (keyInput x)+10*x.2.1+8 := by
  have h := NaturalIncidence.plan_cost (keyInput x)
  have hl := payload_length (keyInput x)
  rw [show len (keyInput x) = 2*x.2.1 from keyInput_length x] at hl
  change (2*x.2.1+1+(2*(2*x.2.1)+3)+1) +
    NaturalIncidence.plan.cost (keyInput x)+
    ((((NaturalIncidence.output (keyInput x)).2).map (fun _ => 1+1)).sum+3) ≤ _
  simp only [List.map_const',List.sum_replicate,nsmul_eq_mul,Nat.cast_id,hl]
  change (2*x.2.1+1+(2*(2*x.2.1)+3)+1) + NaturalIncidence.plan.cost (keyInput x)+
    (2*x.2.1*2+3) ≤ _
  exact by unfold NaturalIncidence.work; omega

def work (x : Input) : Nat :=
  ((x.1*(2*x.2.1+1)+2*x.2.1).log2+1)*(5*(2*x.2.1)+18)+
    3*(2*x.2.1)+11+10*(2*x.2.1)+2*x.1+24+10*x.2.1+8

theorem solves : plan.kernel.Solves (fun x y => y = output x) work := by
  apply plan.correct.bound
  intro x
  have h := plan_cost x
  unfold NaturalIncidence.work Radix.work Radix.bits bound radix len at h
  simpa only [keyInput_length,work,keyInput,List.length_map,List.length_range] using h

instance : Growth work := by unfold work; infer_instance

set_option maxHeartbeats 4000000 in
-- Lower the interleaved key fill, shared incidence builder and payload projection.
build_word compiled from solves

end Engine.Library.NaturalIncidence.Endpoint
