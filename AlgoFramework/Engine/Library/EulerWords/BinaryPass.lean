import Engine.Library.EulerWords.Size
import Engine.Library.EulerWords.Adjustment

/-! One complete physical binary rounding bit. The original graph
and oriented incidence table are retained across bits. Build
the current odd mask, orient it by the exact physical traversal,
sum its signed cost, and perform the actual signed adjustment
and downward integer halving in a single indexed pass. -/

namespace Engine.Library.EulerWords.BinaryPass
open Engine Engine.FixedGrid MachineKit.Control

/-- Original endpoint records and oriented CSR, unscaled costs. -/
abbrev Env := ArcRowsWords.Input × (List ℕ × List ℕ) × List Parts
abbrev Input := Env × List Parts

def odd (a : Parts) : ℕ := (a.1+a.2)%2

def mask (x : Input) : List ℕ := (List.range x.2.length).map (fun i => odd (Coordinates.read x.2 i))

def orientInput (x : Input) : EulerWords.Input := ((x.1.1,mask x),x.1.2.1)
def marks (x : Input) := EulerWords.output (orientInput x)
def signedCost (x : Input) := Adjustment.total (marks x,x.1.2.2)
def output (x : Input) := Adjustment.halfOutput (x.2,marks x,Adjustment.flipWord (signedCost x))

/-- Read the actual old numerator array once for its odd mask. -/
def maskPlan : Algorithm (fun x : Input => (x,mask x)) :=
  Algorithm.fillRows (fun x : Input => x.2.length) (fun x i => odd (Coordinates.read x.2 i))

/-- Orientation retains the original graph and immutable CSR,
with old numerator and costs separately retained. -/
def orientPlan : Algorithm (fun x : Input × List ℕ =>
    ((((x.1.1.1,x.2),x.1.1.2.1),EulerWords.output ((x.1.1.1,x.2),x.1.1.2.1)),(x.1.1.2.2,x.1.2))) :=
  (EulerWords.plan.first (List Parts × List Parts)).prepare
    (fun x : Input × List ℕ => (((x.1.1.1,x.2),x.1.1.2.1),(x.1.1.2.2,x.1.2)))

abbrev Oriented := (EulerWords.Input × List ℕ) × (List Parts × List Parts)
abbrev Costed := (Adjustment.CostInput × Parts) × (ArcRowsWords.Input × (List ℕ × List ℕ) × List Parts)

/-- Exact signed sum on the returned orientation marks and old
costs, preserving the original endpoint/CSR and numerator. -/
def signedCostPlan : Algorithm (fun z : Oriented =>
    (((z.1.2,z.2.1),Adjustment.total (z.1.2,z.2.1)),(z.1.1.1.1,z.1.1.2,z.2.2))) :=
  (Adjustment.costPlan.first (ArcRowsWords.Input × (List ℕ × List ℕ) × List Parts)).prepare
    (fun z : Oriented => ((z.1.2,z.2.1),(z.1.1.1.1,z.1.1.2,z.2.2)))

/-- Complete adjusted integer halving, returning the original
environment and newly materialized numerator array. -/
def halfPlan : Algorithm (fun z : Costed =>
    ((z.2.1,z.2.2.1,z.1.1.2),Adjustment.halfOutput (z.2.2.2,z.1.1.1,Adjustment.flipWord z.1.2))) :=
  ((Adjustment.halfPlan.first Env).prepare (fun z : Costed =>
    ((z.2.2.2,z.1.1.1,Adjustment.flipWord z.1.2),(z.2.1,z.2.2.1,z.1.1.2)))).map Prod.swap

/-- All four actual sparse/coordinate passes are composed with
the original endpoint and CSR environment held exactly once. -/
def plan : Algorithm (fun x : Input => (x.1,output x)) :=
  (((maskPlan.thenDo orientPlan).thenDo signedCostPlan).thenDo halfPlan).congr (fun _ => rfl)

def work (x : Input) := 6*x.2.length+5*x.1.1.1+13*x.1.1.2.1+26

-- Sketch: Odd-mask fill, fixed-budget Euler traversal, actual
-- mark scan and final numerator tabulation all have linear work.
theorem plan_cost (x : Input) : plan.cost x≤work x := by
  have ho := EulerWords.plan_cost (orientInput x)
  have hc := Adjustment.costPlan_cost (marks x,x.1.2.2)
  have hh := Adjustment.halfPlan_cost (x.2,marks x,Adjustment.flipWord (signedCost x))
  have hl := EulerWords.output_length (orientInput x)
  change (x.2.length+1+(2*x.2.length+3))+(1+EulerWords.plan.cost (orientInput x))+
    (1+Adjustment.costPlan.cost (marks x,x.1.2.2))+
    (1+Adjustment.halfPlan.cost (x.2,marks x,Adjustment.flipWord (signedCost x))+1)≤_
  change EulerWords.plan.cost (orientInput x)≤5*x.1.1.1+9*x.1.1.2.1+9 at ho
  change Adjustment.costPlan.cost (marks x,x.1.2.2)≤4*(marks x).length+4 at hc
  change (marks x).length=x.1.1.2.1 at hl
  rw [hl] at hc
  change Adjustment.halfPlan.cost (x.2,marks x,Adjustment.flipWord (signedCost x))=3*x.2.length+5 at hh
  unfold work
  omega

-- Sketch: The last physical tabulation preserves the old
-- numerator length on every raw input.
theorem output_length (x : Input) : (output x).length=x.2.length :=
  Adjustment.halfOutput_length _

theorem solves : plan.kernel.Solves (fun x y => y=(x.1,output x)) work := plan.correct.bound plan_cost

instance : Growth work := by unfold work; infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
build_word compiled from solves

end Engine.Library.EulerWords.BinaryPass
