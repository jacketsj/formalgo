import Engine.Library.ArcRowsWords.Plan
import Engine.FixedGridInteger
import Engine.IterationPlan
import MachineKit.FunctionPlans
import MachineKit.WordDispatch

/-! Physical exact outward grid certificate. All input numerators
are stored signed parts. The actual edge loop accumulates the
two signed integer sums with exact products and comparisons,
then evaluates the original two stopping flags. -/

namespace BlockFlow.Gen.GridCertificate.Words
open Engine Engine.Library Engine.FixedGrid MachineKit.Control

/-- Original endpoint array, common denominator, flow, price,
unscaled upper capacities and unscaled linear costs. -/
abbrev Input := ArcRowsWords.Input × ℕ × List Parts × List Parts × List Parts × List Parts
abbrev Sums := Parts × Parts
abbrev Result := Parts × Parts × Parts × ℕ × ℕ

def denom (a : Input) := a.2.1
def flow (a : Input) := a.2.2.1
def price (a : Input) := a.2.2.2.1
def upper (a : Input) := a.2.2.2.2.1
def cost (a : Input) := a.2.2.2.2.2

def gradient (a : Input) (e : ℕ) : Parts :=
  let uv := NaturalIncidence.Endpoint.edge a.1 e
  FixedGrid.sub (FixedGrid.scale (denom a) (Coordinates.read (cost a) e))
    (FixedGrid.sub (Coordinates.read (price a) uv.2) (Coordinates.read (price a) uv.1))

abbrev signedLE (p q : Parts) : Prop := p.1+q.2≤p.2+q.1

def gap (a : Input) (e : ℕ) : Parts :=
  let g := gradient a e
  let f := Coordinates.read (flow a) e
  let s := FixedGrid.sub (FixedGrid.scale (denom a) (Coordinates.read (upper a) e)) f
  let l := rawMul g f
  let r := negate (rawMul g s)
  if signedLE l r then r else l

def objective (a : Input) (e : ℕ) : Parts :=
  rawMul (Coordinates.read (cost a) e) (Coordinates.read (flow a) e)

def update (a : Input) (s : Sums) (e : ℕ) : Sums :=
  (FixedGrid.add s.1 (gap a e),FixedGrid.add s.2 (objective a e))

def sums (a : Input) : Sums :=
  (List.range a.1.2.1).foldl (update a) ((0,0),(0,0))

def finish (μ : ℕ) (s : Sums) : Result :=
  let excess := FixedGrid.sub (FixedGrid.scale 2 s.1) (FixedGrid.scale μ s.2)
  (s.1,s.2,excess,(if (FixedGrid.scale 4 excess).1≤(FixedGrid.scale 4 excess).2+μ*μ then 1 else 0),
    (if μ+(FixedGrid.scale 2 s.2).2≤(FixedGrid.scale 2 s.2).1 then 0 else 1))

def output (a : Input) := finish (denom a) (sums a)

def visitPlan : Algorithm (fun z : Input × Sums × ℕ => update z.1 z.2.1 z.2.2) :=
  Algorithm.act (fun z : Input × Sums × ℕ => update z.1 z.2.1 z.2.2)

/-- One exact indexed accumulation per original edge, retaining
the original denominator for the final comparisons. -/
def sumsPlan : Algorithm (fun a : Input => (denom a,sums a)) :=
  ((Algorithm.rangeCalls (fun a : Input => a.1.2.1) update visitPlan).prepare
    (fun a : Input => (a,((0,0),(0,0))))).map (fun z => (denom z.1,z.2))

def plan : Algorithm output := sumsPlan.map (fun z => finish z.1 z.2)

def work (a : Input) := 4*a.1.2.1+6

-- Sketch: The single actual edge scan invokes a constant-size
-- arithmetic callback and the framework charges its control.
theorem plan_cost (a : Input) : plan.cost a≤work a := by
  have h := Algorithm.rangeCalls_cost_le (fun a : Input => a.1.2.1) update visitPlan
    (fun _ _ => 1) (fun _ => by rfl) (a,((0,0),(0,0)))
  simp only [List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul,Nat.cast_id] at h
  change (Algorithm.rangeCalls (fun a : Input => a.1.2.1) update visitPlan).cost
    (a,((0,0),(0,0)))≤a.1.2.1*4+3 at h
  change 1+(Algorithm.rangeCalls (fun a : Input => a.1.2.1) update visitPlan).cost
    (a,((0,0),(0,0)))+1+1≤_
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

instance : Growth work := by unfold work; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
build_word compiled from solves

end BlockFlow.Gen.GridCertificate.Words
