import Engine.Library.ForestWords.State
import Engine.IterationPlan
import Engine.PlanAllocation
import MachineKit.FunctionPlans
import MachineKit.WordDispatch

/-! The physical depth-first traversal initializes every fixed-size
array explicitly. Its iteration carries only the immutable graph
and the live state; each autonomous tick has constant local work. -/

namespace Engine.Library.ForestWords
open Engine MachineKit.Control

/-- Allocate three vertex tables and both stack arrays. -/
def startPlan : Algorithm (fun x : Input => (x,start x)) :=
  let a := Algorithm.appendRowsNat vertices (fun _ => 0)
  let b := Algorithm.appendRowsNat (fun z : Input × List ℕ => vertices z.1) (fun _ => 0)
  let c := Algorithm.appendRowsNat (fun z : (Input × List ℕ) × List ℕ => vertices z.1.1) (fun _ => 0)
  let d := Algorithm.appendRowsNat (fun z : ((Input × List ℕ) × List ℕ) × List ℕ => vertices z.1.1.1) (fun _ => 0)
  let e := Algorithm.appendRowsNat
    (fun z : (((Input × List ℕ) × List ℕ) × List ℕ) × List ℕ => vertices z.1.1.1.1) (fun _ => 0)
  ((((a.thenDo b).thenDo c).thenDo d).thenDo e).map (fun z =>
    (z.1.1.1.1.1,(0,z.1.1.1.1.2,z.1.1.1.2,z.1.1.2,(0,z.1.2),(0,z.2))))

-- Sketch: Exactly five array allocations and one constant-size frame.
theorem startPlan_cost (x : Input) : startPlan.cost x=5*vertices x+6 := by
  change (vertices x+1)+(vertices x+1)+(vertices x+1)+(vertices x+1)+(vertices x+1)+1=_
  omega

/-- One autonomous step in the retained environment. -/
def tickPlan : Algorithm (fun z : (ℕ × Input) × State × ℕ => advance z.1.2 z.2.1) :=
  Algorithm.act (fun z : (ℕ × Input) × State × ℕ => advance z.1.2 z.2.1)

/-- Iterate over the public number of roots, directed incidences,
and completions. The already allocated state is passed linearly. -/
def iterationPlan : Algorithm (fun z : Input × State => (advance z.1)^[ticks z.1] z.2) :=
  (Algorithm.repeatWith advance tickPlan).prepare (fun z : Input × State => ((ticks z.1,z.1),z.2))

-- Sketch: Every iteration invokes one constant-size callback
-- plus the framework's three loop-control events.
theorem iterationPlan_cost (z : Input × State) :
    iterationPlan.cost z≤4*ticks z.1+5 := by
  have h := Algorithm.rangeCalls_cost_le Prod.fst (fun p s _ => advance p.2 s)
    tickPlan (fun _ _ => 1) (fun _ => by rfl) ((ticks z.1,z.1),z.2)
  simp only [List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul,Nat.cast_id] at h
  change (Algorithm.rangeCalls Prod.fst (fun p s _ => advance p.2 s) tickPlan).cost
    ((ticks z.1,z.1),z.2)≤ticks z.1*4+3 at h
  change 1+((Algorithm.rangeCalls Prod.fst (fun p s _ => advance p.2 s) tickPlan).cost
    ((ticks z.1,z.1),z.2)+1)≤_
  omega

/-- Complete physical traversal from an already packed incidence
table. The completed buffer is in postorder without a reversal. -/
def plan : Algorithm output :=
  (startPlan.thenDo iterationPlan).map (fun s => (parents s,(done s).2))

def work (x : Input) := 13*vertices x+8*edges x+12

-- Sketch: Sum initialization, the actual public traversal count,
-- and the final constant frame projection.
theorem plan_cost (x : Input) : plan.cost x≤work x := by
  have h := iterationPlan_cost (x,start x)
  change startPlan.cost x+iterationPlan.cost (x,start x)+1≤_
  rw [startPlan_cost]
  change iterationPlan.cost (x,start x)≤4*(2*vertices x+2*edges x)+5 at h
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

instance : Growth work := by unfold work vertices edges; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
build_word compiled from solves

/-- Prepare the exact oriented incidence table from actual raw
endpoints, retaining the original enable mask for traversal. -/
def preparePlan : Algorithm (fun x : GraphInput => (x,ArcRowsWords.output x.1)) :=
  let keys := Algorithm.fillRows (fun x : GraphInput => 2*x.1.2.1)
    (fun x i => NaturalIncidence.Endpoint.occurrence x.1 i)
  let pack := (NaturalIncidence.plan.second GraphInput).prepare
    (fun z : GraphInput × List ℕ => (z.1,(z.1.1.1,z.2)))
  keys.thenDo pack

def graphOutput (x : GraphInput) := output (x,ArcRowsWords.output x.1)

def graphPlan : Algorithm graphOutput := preparePlan.thenDo plan

def graphWork (x : GraphInput) := ArcRowsWords.work x.1+13*x.1.1+8*x.1.2.1+14

-- Sketch: Charge the original oriented CSR preparation and
-- the fixed-array traversal once each.
theorem graphPlan_cost (x : GraphInput) : graphPlan.cost x≤graphWork x := by
  have h := NaturalIncidence.plan_cost (NaturalIncidence.Endpoint.keyInput x.1)
  have hk := plan_cost (x,ArcRowsWords.output x.1)
  change (2*x.1.2.1+1+(2*(2*x.1.2.1)+3))+(1+NaturalIncidence.plan.cost (NaturalIncidence.Endpoint.keyInput x.1))+plan.cost (x,ArcRowsWords.output x.1)≤_
  change plan.cost (x,ArcRowsWords.output x.1)≤13*x.1.1+8*x.1.2.1+12 at hk
  unfold graphWork ArcRowsWords.work
  simp only [NaturalIncidence.work,Radix.work,Radix.bits,NaturalIncidence.bound,NaturalIncidence.radix,NaturalIncidence.len,NaturalIncidence.Endpoint.keyInput_length,NaturalIncidence.Endpoint.keyInput,List.length_map,List.length_range] at h
  change NaturalIncidence.plan.cost (NaturalIncidence.Endpoint.keyInput x.1)≤_ at h
  omega

theorem graphSolves : graphPlan.kernel.Solves (fun x y => y=graphOutput x) graphWork :=
  graphPlan.correct.bound graphPlan_cost

instance : Growth graphWork := by
  letI : Growth (fun x : GraphInput => ArcRowsWords.work x.1) := Growth.fst ArcRowsWords.work
  unfold graphWork
  infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
build_word graphCompiled from graphSolves

end Engine.Library.ForestWords
