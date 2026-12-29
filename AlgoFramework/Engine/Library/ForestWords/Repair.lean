import Engine.Library.ForestWords.Retained
import Engine.Library.ForestWords.RouteRetained
import Engine.Library.ForestWords.Residual
import Engine.Library.ForestWords.Add
import Engine.Library.ForestWords.Size

/-! Complete exact common-denominator repair on a physically
discovered forest. Retain original endpoint/flow arrays through
the residual and postorder scans, then add the routed correction
to the old flow. Every intermediate array has an explicit
compiled primitive producer. -/

namespace Engine.Library.ForestWords.Repair
open Engine Engine.FixedGrid MachineKit.Control

/-- Graph and enable mask, original flow, desired demand, and
public bound for the exact signed routing accumulator. -/
abbrev Input := GraphInput × List Parts × List Parts × ℕ
abbrev ForestState := (GraphInput × (List ℕ × List ℕ)) × (List Parts × List Parts × ℕ)
abbrev ResidualState := (Residual.Env × List Parts) × (List ℕ × (List ℕ × List ℕ) × ℕ)
abbrev RoutedState := (ArcRowsWords.Input × List Parts) × (List Parts × List ℕ)

def oldFlow (x : Input) := x.2.1
def demand (x : Input) := x.2.2.1
def cap (x : Input) := x.2.2.2

def forest (x : Input) := graphOutput x.1
def residual (x : Input) := Residual.output ((x.1.1,oldFlow x),demand x)

def routingInput (x : Input) : Route.Input :=
  ((forest x).2,(x.1.1,(forest x).1,cap x),residual x)

def correction (x : Input) := Route.output (routingInput x)
def output (x : Input) := Add.output (oldFlow x,correction x)

/-- Discover and retain the parent and order arrays. -/
def forestPlan : Algorithm (fun x : Input => ((x.1,forest x),x.2)) :=
  retainedGraphPlan.first (List Parts × List Parts × ℕ)

/-- Compute actual residual, retaining the old graph, flow,
discovered parent/order and public word cap. -/
def residualPlan : Algorithm (fun z : ForestState =>
    (((z.1.1.1,z.2.1),Residual.output ((z.1.1.1,z.2.1),z.2.2.1)),(z.1.1.2,z.1.2,z.2.2.2))) :=
  (Residual.retainedPlan.first (List ℕ × (List ℕ × List ℕ) × ℕ)).prepare
    (fun z : ForestState => (((z.1.1.1,z.2.1),z.2.2.1),(z.1.1.2,z.1.2,z.2.2.2)))

/-- Route the actual residual by the represented forest, while
keeping the original endpoint and flow arrays. -/
def routePlan : Algorithm (fun z : ResidualState =>
    ((z.1.1.1,Route.output (z.2.2.1.2,(z.1.1.1,z.2.2.1.1,z.2.2.2),z.1.2)),
      (z.1.1.2,z.2.1))) :=
  (Route.retainedPlan.first (List Parts × List ℕ)).prepare (fun z : ResidualState =>
    ((z.2.2.1.2,(z.1.1.1,z.2.2.1.1,z.2.2.2),z.1.2),(z.1.1.2,z.2.1)))

/-- Add the exact routed correction and return the original
physical graph alongside its repaired edge array. -/
def finishPlan : Algorithm (fun z : RoutedState => ((z.1.1,z.2.2),Add.output (z.2.1,z.1.2))) :=
  ((Add.plan.first GraphInput).prepare (fun z : RoutedState => ((z.2.1,z.1.2),(z.1.1,z.2.2)))).map
    Prod.swap

/-- Actual complete retained forest repair. -/
def plan : Algorithm (fun x : Input => (x.1,output x)) :=
  (((forestPlan.thenDo residualPlan).thenDo routePlan).thenDo finishPlan).congr (fun _ => rfl)

def work (x : Input) := graphWork x.1+5*x.1.1.2.1+4*x.1.1.1+3*(oldFlow x).length+22

-- Sketch: Frame the actual retained traversal and residual scan
-- before one postorder pass and one old-edge addition batch.
theorem plan_cost (x : Input) : plan.cost x≤work x := by
  have hf := retainedGraphPlan_cost x.1
  have hd := Residual.plan_cost ((x.1.1,oldFlow x),demand x)
  have hr := Route.retainedPlan_cost (routingInput x)
  have hl := (graphOutput_length x.1).2
  have ha := Add.plan_cost (oldFlow x,correction x)
  change retainedGraphPlan.cost x.1+(1+Residual.retainedPlan.cost ((x.1.1,oldFlow x),demand x))+
    (1+Route.retainedPlan.cost (routingInput x))+(1+Add.plan.cost (oldFlow x,correction x)+1)≤_
  change Residual.retainedPlan.cost ((x.1.1,oldFlow x),demand x)≤4*x.1.1.2.1+5 at hd
  change Route.retainedPlan.cost (routingInput x)≤x.1.1.2.1+4*(forest x).2.length+7 at hr
  change (forest x).2.length=x.1.1.1 at hl
  rw [hl] at hr
  change Add.plan.cost (oldFlow x,correction x)=3*(oldFlow x).length+5 at ha
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=(x.1,output x)) work :=
  plan.correct.bound plan_cost

instance : Growth work := by
  letI : Growth (fun x : Input => graphWork x.1) := Growth.fst graphWork
  unfold work oldFlow
  infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
build_word compiled from solves

end Engine.Library.ForestWords.Repair
