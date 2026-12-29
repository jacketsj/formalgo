import Engine.Library.ForestWords.Plan
import Engine.FixedGridFloor

/-! Exact signed common-denominator postorder routing on primitive
arrays. The represented parent direction and postorder words are
those of the physical DFS. No graph search occurs during routing:
each nonroot entry performs two residual writes and one edge write. -/

namespace Engine.Library.ForestWords.Route
open Engine Engine.FixedGrid MachineKit.Control

/-- Original endpoint records and parent direction codes. -/
abbrev Env := ArcRowsWords.Input × List ℕ × ℕ
abbrev State := List Parts × List Parts
abbrev Input := List ℕ × Env × List Parts

/-- Public word cap on both signed parts. Legal represented routing
uses a cap at least twice the initial absolute residual mass. -/
def clip (cap : ℕ) (p : Parts) : Parts := (min p.1 cap,min p.2 cap)

/-- One represented postorder vertex exports its entire residual,
using the stored parent code and original endpoint. -/
def step (env : Env) (s : State) (v : ℕ) : State :=
  let c := Coordinates.read env.2.1 v
  if c=0 then s
  else
    let a := c-1
    let e := ArcRowsWords.edgeId a
    let ep := NaturalIncidence.Endpoint.edge env.1 e
    let u := if a%2=0 then ep.2 else ep.1
    let q := Coordinates.read s.1 v
    let r := s.1.set u (clip env.2.2 (FixedGrid.add (Coordinates.read s.1 u) q))
    (r.set v (0,0),s.2.set e (if a%2=0 then FixedGrid.negate q else q))

def start (x : Input) : State := (x.2.2,List.replicate x.2.1.1.2.1 (0,0))
def run (x : Input) : State := x.1.foldl (step x.2.1) (start x)
def output (x : Input) : List Parts := (run x).2

/-- Actual zero initialization of the edge correction array. -/
def startPlan : Algorithm (fun x : Input => ((x.1,x.2.1),start x)) :=
  (Algorithm.appendRowsDefault Parts (fun x : Input => x.2.1.1.2.1)).map
    (fun z => ((z.1.1,z.1.2.1),(z.1.2.2,z.2)))

/-- One fixed indexed postorder visit. -/
def visitPlan : Algorithm (fun z : (List ℕ × Env) × State × ℕ =>
    step z.1.2 z.2.1 (Coordinates.read z.1.1 z.2.2)) :=
  Algorithm.act (fun z : (List ℕ × Env) × State × ℕ =>
    step z.1.2 z.2.1 (Coordinates.read z.1.1 z.2.2))

def foldPlan : Algorithm (fun z : (List ℕ × Env) × State => z.1.1.foldl (step z.1.2) z.2) :=
  Algorithm.traverseWith step visitPlan

-- Sketch: One primitive local update and its three loop-control
-- events per actual postorder entry.
theorem foldPlan_cost (z : (List ℕ × Env) × State) :
    foldPlan.cost z≤4*z.1.1.length+4 := by
  have h := Algorithm.rangeCalls_cost_le (fun p : List ℕ × Env => p.1.length)
    (fun p s i => step p.2 s (Coordinates.read p.1 i)) visitPlan (fun _ _ => 1) (fun _ => by rfl) z
  simp only [List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul,Nat.cast_id] at h
  change (Algorithm.rangeCalls (fun p : List ℕ × Env => p.1.length)
    (fun p s i => step p.2 s (Coordinates.read p.1 i)) visitPlan).cost z≤z.1.1.length*4+3 at h
  change (Algorithm.rangeCalls (fun p : List ℕ × Env => p.1.length)
    (fun p s i => step p.2 s (Coordinates.read p.1 i)) visitPlan).cost z+1≤_
  omega

/-- Complete route without any traversal over unselected edges,
apart from allocating the correction output. -/
def plan : Algorithm output := (startPlan.thenDo foldPlan).map Prod.snd

def work (x : Input) := x.2.1.1.2.1+4*x.1.length+7

-- Sketch: One correction allocation, one actual postorder
-- traversal and their constant framing operations.
theorem plan_cost (x : Input) : plan.cost x≤work x := by
  have h := foldPlan_cost ((x.1,x.2.1),start x)
  change (x.2.1.1.2.1+1+1)+foldPlan.cost ((x.1,x.2.1),start x)+1≤_
  change foldPlan.cost ((x.1,x.2.1),start x)≤4*x.1.length+4 at h
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

instance : Growth work := by unfold work; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
build_word compiled from solves

end Engine.Library.ForestWords.Route
