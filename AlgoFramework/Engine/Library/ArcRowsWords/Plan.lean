import Engine.Library.NaturalIncidenceEndpointCorrect
import Engine.Library.Euler.Rows

/-! Physical oriented incidence storage. Retain the occurrence ID
of each endpoint rather than projecting it back to the edge ID.
Even IDs encode the forward direction and odd IDs the backward
direction. Both occurrences of a self-loop remain distinct. -/

namespace Engine.Library.ArcRowsWords
open Engine MachineKit.Control

abbrev Input := NaturalIncidence.Endpoint.Input

def edgeId (a : ℕ) := a/2
def forward (a : ℕ) := a%2=0

def flip (a : ℕ) := if a%2=0 then a+1 else a-1

/-- Retain the stable occurrence keys in the actual CSR output. -/
def output (x : Input) : List ℕ × List ℕ :=
  NaturalIncidence.output (NaturalIncidence.Endpoint.keyInput x)

def plan : Algorithm output := NaturalIncidence.Endpoint.keyPlan.thenDo NaturalIncidence.plan

def work (x : Input) :=
  ((x.1*(2*x.2.1+1)+2*x.2.1).log2+1)*(5*(2*x.2.1)+18)+
    3*(2*x.2.1)+11+10*(2*x.2.1)+2*x.1+24+6*x.2.1+5

-- Sketch: The same stable incidence-key pass as the two-endpoint
-- plan, without its final edge-ID projection.
theorem plan_cost (x : Input) : plan.cost x≤work x := by
  have h := NaturalIncidence.plan_cost (NaturalIncidence.Endpoint.keyInput x)
  change (2*x.2.1+1+(2*(2*x.2.1)+3)+1)+
    NaturalIncidence.plan.cost (NaturalIncidence.Endpoint.keyInput x)≤_
  unfold work
  exact (Nat.add_le_add_left h _).trans_eq (by
    simp only [NaturalIncidence.work,Radix.work,Radix.bits,NaturalIncidence.bound,NaturalIncidence.radix,NaturalIncidence.len,NaturalIncidence.Endpoint.keyInput_length,NaturalIncidence.Endpoint.keyInput,List.length_map,List.length_range]
    omega)

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

instance : Growth work := by unfold work; infer_instance

build_word compiled from solves

end Engine.Library.ArcRowsWords
