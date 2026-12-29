import BlockFlow.Impl.Finite.StageWords.Controller.Static
import BlockFlow.Impl.Finite.StageWords.Controller.SeedPoint
import Engine.Library.ForestWords.Residual

/-! Compute the half-integral strictly feasible starting flow
from the original packed graph. The actual endpoint scatter
obtains the doubled imbalance. A single vertex pass forms
the common pre-bypass quantity, then one edge fill emits the
doubled seed and a final scan sums the auxiliary objective. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.SeedFlow
open Engine Engine.Library Engine.FixedGrid MachineKit.Control
open BlockFlow.MaxFlow

abbrev Input := Check.Graph × ℕ

def n (x : Input) := x.1.1
def oldM (x : Input) := x.1.2.2.2.length
def m (x : Input) := oldM x+2*n x+2
def s (x : Input) := x.1.2.1
def t (x : Input) := x.1.2.2.1
def edge (x : Input) (e : ℕ) : Check.Edge := Coordinates.read x.1.2.2.2 e
def origEdges (x : Input) := (List.range (oldM x)).map
  (fun e => ((edge x e).1,(edge x e).2.1))
def caps (x : Input) : List Parts := (List.range (oldM x)).map (fun e => ((edge x e).2.2,0))
def residualInput (x : Input) : ForestWords.Residual.Input :=
  (((n x,oldM x,origEdges x),caps x),List.replicate (n x) (0,0))
def residual (x : Input) := ForestWords.Residual.output (residualInput x)

abbrev EdgeFrame := Input × List (ℕ × ℕ)
abbrev CapFrame := EdgeFrame × List Parts
def endpointsPlan : Algorithm (fun x : Input => (x,origEdges x)) :=
  Algorithm.fillRows oldM (fun x e => ((edge x e).1,(edge x e).2.1))
def capPlan : Algorithm (fun z : EdgeFrame => (z,caps z.1)) :=
  Algorithm.fillRows (fun z : EdgeFrame => oldM z.1) (fun z e => ((edge z.1 e).2.2,0))
def zeroPlan : Algorithm (fun z : CapFrame => (z,List.replicate (n z.1.1) ((0,0) : Parts))) :=
  Algorithm.appendRows (fun z : CapFrame => n z.1.1) (fun _ => (0,0))
def residualPrepare : Algorithm (fun x : Input => (residualInput x,x)) :=
  ((endpointsPlan.thenDo capPlan).thenDo zeroPlan).map (fun z : CapFrame × List Parts =>
    let x := z.1.1.1
    ((((n x,oldM x,z.1.1.2),z.1.2),z.2),x))
def residualPlan : Algorithm (fun x : Input => (x,residual x)) :=
  (residualPrepare.thenDo (ForestWords.Residual.retainedPlan.first Input)).map
    (fun z => (z.2,z.1.2))

abbrev Env := Input × List Parts
def sourceNum (z : Env) (v : ℕ) :=
  if v=s z.1 ∨ v=t z.1 then 2 else Seed.positive (Coordinates.read z.2 v)+2
def sinkNum (z : Env) (v : ℕ) :=
  if v=s z.1 ∨ v=t z.1 then 2 else Seed.positive (FixedGrid.negate (Coordinates.read z.2 v))+2
def sumStep (z : Env) (u v : ℕ) := u+(if v=t z.1 then 0 else sinkNum z v)
def sumSink (z : Env) := (List.range (n z.1)).foldl (sumStep z) 0
def preNum (z : Env) : Parts :=
  FixedGrid.add (FixedGrid.negate (Coordinates.read z.2 (t z.1))) (sumSink z+2,0)
def sumCall : Algorithm (fun a : Env × ℕ × ℕ => sumStep a.1 a.2.1 a.2.2) := Algorithm.act _
def prePlan : Algorithm (fun z : Env => (z,preNum z)) :=
  ((Algorithm.rangeCalls (fun z : Env => n z.1) sumStep sumCall).prepare
    (fun z : Env => (z,0))).map (fun z =>
      (z.1,FixedGrid.add (FixedGrid.negate (Coordinates.read z.1.2 (t z.1.1))) (z.2+2,0)))

def auxNum (z : Env × Parts) (k : ℕ) : ℕ :=
  if k < n z.1.1 then sourceNum z.1 k
  else if k < 2*n z.1.1 then sinkNum z.1 (k-n z.1.1)
  else if k=2*n z.1.1 then Seed.positive (FixedGrid.sub (2*z.1.1.2,0) z.2)+2
  else Seed.positive (FixedGrid.sub z.2 (2*z.1.1.2,0))+2
def seedEntry (z : Env × Parts) (e : ℕ) : Parts :=
  (if e < oldM z.1.1 then (edge z.1.1 e).2.2 else auxNum z (e-oldM z.1.1),0)
def seed (z : Env × Parts) := (List.range (m z.1.1)).map (seedEntry z)
def seedPlan : Algorithm (fun z : Env × Parts => (oldM z.1.1,seed z)) :=
  (Algorithm.fillRows (fun z : Env × Parts => m z.1.1) seedEntry).map
    (fun z => (oldM z.1.1.1,z.2))

abbrev SeedFrame := ℕ × List Parts
def costStep (z : SeedFrame) (a e : ℕ) :=
  a+(if z.1≤e then (Coordinates.read z.2 e).1 else 0)
def costSum (z : SeedFrame) := (List.range z.2.length).foldl (costStep z) 0
def costCall : Algorithm (fun a : SeedFrame × ℕ × ℕ => costStep a.1 a.2.1 a.2.2) := Algorithm.act _
def costPlan : Algorithm (fun z : SeedFrame => (z.2,costSum z)) :=
  ((Algorithm.rangeCalls (fun z : SeedFrame => z.2.length) costStep costCall).prepare
    (fun z : SeedFrame => (z,0))).map (fun z => (z.1.2,z.2))

def output (x : Input) : List Parts × ℕ :=
  let z := (x,residual x)
  let f := seed (z,preNum z)
  (f,costSum (oldM x,f))

def plan : Algorithm output :=
  ((residualPlan.thenDo prePlan).thenDo seedPlan).thenDo costPlan

-- Sketch: Each original edge is read twice to prepare the
-- residual; pay the actual endpoint scatter, vertex sum,
-- reduced edge fill and doubled objective scan.
def work (x : Input) := 10*oldM x+7*n x+7*m x+35

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have hr := ForestWords.Residual.plan_cost (residualInput x)
  let z := (x,residual x)
  have hp := Algorithm.rangeCalls_cost_le (fun z : Env => n z.1) sumStep sumCall
    (fun _ _ => 1) (fun _ => by rfl) (z,0)
  let f := seed (z,preNum z)
  have hc := Algorithm.rangeCalls_cost_le (fun z : SeedFrame => z.2.length) costStep costCall
    (fun _ _ => 1) (fun _ => by rfl) ((oldM x,f),0)
  simp only [List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul,Nat.cast_id] at hp hc
  have hp' : prePlan.cost z≤4*n x+5 := by
    change 1+(Algorithm.rangeCalls (fun z : Env => n z.1) sumStep sumCall).cost (z,0)+1≤_
    change (Algorithm.rangeCalls (fun z : Env => n z.1) sumStep sumCall).cost (z,0)≤n x*4+3 at hp
    omega
  have hc' : costPlan.cost (oldM x,f)≤4*m x+5 := by
    have hf : f.length=m x := by simp [f,seed,z]
    change 1+(Algorithm.rangeCalls (fun z : SeedFrame => z.2.length) costStep costCall).cost
      ((oldM x,f),0)+1≤_
    change (Algorithm.rangeCalls (fun z : SeedFrame => z.2.length) costStep costCall).cost
      ((oldM x,f),0)≤f.length*4+3 at hc
    omega
  change ((oldM x+1+(2*oldM x+3))+(oldM x+1+(2*oldM x+3))+
    (n x+1+(2*n x+3))+1+ForestWords.Residual.retainedPlan.cost (residualInput x)+1)+
    prePlan.cost z+(m x+1+(2*m x+3)+1)+costPlan.cost (oldM x,f)≤_
  change ForestWords.Residual.retainedPlan.cost (residualInput x)≤4*oldM x+5 at hr
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work :=
  plan.correct.bound plan_cost

instance : Growth work := by unfold work m n oldM; infer_instance

set_option maxHeartbeats 10000000 in
-- Several retained fill and scatter regions are composed.
build_word compiled from solves

end BlockFlow.Impl.Finite.Outer.StageWords.SeedFlow
