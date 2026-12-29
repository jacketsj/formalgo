import BlockFlow.Impl.Finite.StageWords.BoundaryData
import BlockFlow.MaxFlow.Check.Spec
import Engine.Tabulate

/-! Materialize the actual threshold reduction from the packed
original edge array and shared public integer scale words.
The original records stay in order and the two star families
and the bypass arcs occupy their specified trailing positions. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Static
open Engine Engine.FixedGrid Engine.Library MachineKit.Control
open BlockFlow.MaxFlow

/-- Original graph, ell, S, exit denominator, capacity sum, F. -/
abbrev Input := Check.Graph × (ℕ × ℕ × ℕ × ℕ × ℕ)

def n (x : Input) := x.1.1
def oldM (x : Input) := x.1.2.2.2.length
def m (x : Input) := oldM x+2*n x+2
def s (x : Input) := x.1.2.1
def t (x : Input) := x.1.2.2.1
def ell (x : Input) := x.2.1
def S (x : Input) := x.2.2.1
def μ (x : Input) := x.2.2.2.1
def total (x : Input) := x.2.2.2.2.1
def F (x : Input) := x.2.2.2.2.2
def oldEdge (x : Input) (e : ℕ) : Check.Edge := Coordinates.read x.1.2.2.2 e

def auxEndpoints (x : Input) (k : ℕ) : ℕ × ℕ :=
  if k < n x then (s x,k)
  else if k < 2*n x then (k-n x,t x)
  else if k=2*n x then (s x,t x) else (t x,s x)
def endpoints (x : Input) (e : ℕ) : ℕ × ℕ :=
  if e < oldM x then ((oldEdge x e).1,(oldEdge x e).2.1)
  else auxEndpoints x (e-oldM x)
def upperEntry (x : Input) (e : ℕ) : Parts :=
  (if e < oldM x then (oldEdge x e).2.2 else 2*(F x+(n x+2)*(total x+2)),0)
def costEntry (x : Input) (e : ℕ) : Parts := (if e < oldM x then 0 else 1,0)
def demandEntry (x : Input) (v : ℕ) : Parts :=
  if v=t x then (μ x*F x,0)
  else if v=s x then (0,μ x*F x) else (0,0)

def edges (x : Input) := (List.range (m x)).map (endpoints x)
def demand (x : Input) := (List.range (n x)).map (demandEntry x)
def lower (x : Input) : List Parts := List.replicate (m x) (0,0)
def upper (x : Input) := (List.range (m x)).map (upperEntry x)
def cost (x : Input) := (List.range (m x)).map (costEntry x)
def output (x : Input) : Boundary.Env :=
  (((n x,m x,edges x),μ x,demand x,lower x,upper x,cost x),
    (ell x,S x,s x,oldM x))

abbrev EdgeFrame := Input × List (ℕ × ℕ)
abbrev DemandFrame := EdgeFrame × List Parts
abbrev LowerFrame := DemandFrame × List Parts
abbrev UpperFrame := LowerFrame × List Parts

def edgePlan : Algorithm (fun x : Input => (x,edges x)) :=
  Algorithm.fillRows m endpoints
def demandPlan : Algorithm (fun z : EdgeFrame => (z,demand z.1)) :=
  Algorithm.fillRows (fun z : EdgeFrame => n z.1) (fun z v => demandEntry z.1 v)
def lowerPlan : Algorithm (fun z : DemandFrame => (z,lower z.1.1)) :=
  Algorithm.appendRows (fun z : DemandFrame => m z.1.1) (fun _ => (0,0))
def upperPlan : Algorithm (fun z : LowerFrame => (z,upper z.1.1.1)) :=
  Algorithm.fillRows (fun z : LowerFrame => m z.1.1.1) (fun z e => upperEntry z.1.1.1 e)
def costPlan : Algorithm (fun z : UpperFrame => (z,cost z.1.1.1.1)) :=
  Algorithm.fillRows (fun z : UpperFrame => m z.1.1.1.1) (fun z e => costEntry z.1.1.1.1 e)

def plan : Algorithm output :=
  ((((edgePlan.thenDo demandPlan).thenDo lowerPlan).thenDo upperPlan).thenDo costPlan).map
    (fun z : UpperFrame × List Parts =>
      let x := z.1.1.1.1.1
      (((n x,m x,z.1.1.1.1.2),μ x,z.1.1.1.2,z.1.1.2,z.1.2,z.2),
        (ell x,S x,s x,oldM x)))

def work (x : Input) := 12*m x+3*n x+21

-- Sketch: The five actual output fills have the prescribed
-- declared sizes, with one final constant record assembly.
theorem plan_cost (x : Input) : plan.cost x=work x := by
  change (m x+1+(2*m x+3))+(n x+1+(2*n x+3))+
    (m x+1+(2*m x+3))+(m x+1+(2*m x+3))+(m x+1+(2*m x+3))+1=_
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := by
  exact plan.correct.bound (fun x => (plan_cost x).le)

instance : Growth work := by unfold work m n oldM; infer_instance

build_word compiled from solves

end BlockFlow.Impl.Finite.Outer.StageWords.Static
