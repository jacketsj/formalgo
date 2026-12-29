import Engine.Library.ForestWords.Plan
import Engine.FixedGridInteger

/-! Exact residual numerator on primitive arrays. Every edge reads
its stored two endpoints and one signed flow word. Its tail then
head updates use the same mutable demand array, so loops cancel. -/

namespace Engine.Library.ForestWords.Residual
open Engine Engine.FixedGrid MachineKit.Control

abbrev Env := ArcRowsWords.Input × List Parts
abbrev Input := Env × List Parts

/-- Two actual endpoint writes using the original signed word. -/
def step (env : Env) (r : List Parts) (e : ℕ) : List Parts :=
  let uv := NaturalIncidence.Endpoint.edge env.1 e
  let f := Coordinates.read env.2 e
  let r' := r.set uv.1 (FixedGrid.add (Coordinates.read r uv.1) f)
  r'.set uv.2 (FixedGrid.sub (Coordinates.read r' uv.2) f)

def output (x : Input) : List Parts :=
  (List.range x.1.1.2.1).foldl (step x.1) x.2

def visitPlan : Algorithm (fun z : (ℕ × Env) × List Parts × ℕ => step z.1.2 z.2.1 z.2.2) :=
  Algorithm.act (fun z : (ℕ × Env) × List Parts × ℕ => step z.1.2 z.2.1 z.2.2)

/-- Retain the graph/flow array while scanning the mutable
residual. The retained graph is available for the repair pass. -/
def retainedPlan : Algorithm (fun x : Input => (x.1,output x)) :=
  ((Algorithm.rangeCalls Prod.fst (fun p r i => step p.2 r i) visitPlan).prepare
    (fun x : Input => ((x.1.1.2.1,x.1),x.2))).map (fun z => (z.1.2,z.2))

def work (x : Input) := 4*x.1.1.2.1+5

-- Sketch: Every actual original edge has one local callback,
-- three loop control events, and two constant frames.
theorem plan_cost (x : Input) : retainedPlan.cost x≤work x := by
  have h := Algorithm.rangeCalls_cost_le Prod.fst (fun p r i => step p.2 r i) visitPlan
    (fun _ _ => 1) (fun _ => by rfl) ((x.1.1.2.1,x.1),x.2)
  simp only [List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul,Nat.cast_id] at h
  change (Algorithm.rangeCalls Prod.fst (fun p r i => step p.2 r i) visitPlan).cost
    ((x.1.1.2.1,x.1),x.2)≤x.1.1.2.1*4+3 at h
  change 1+(Algorithm.rangeCalls Prod.fst (fun p r i => step p.2 r i) visitPlan).cost
    ((x.1.1.2.1,x.1),x.2)+1≤_
  unfold work
  omega

theorem solves : retainedPlan.kernel.Solves (fun x y => y=(x.1,output x)) work :=
  retainedPlan.correct.bound plan_cost

instance : Growth work := by unfold work; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
build_word compiled from solves

end Engine.Library.ForestWords.Residual
