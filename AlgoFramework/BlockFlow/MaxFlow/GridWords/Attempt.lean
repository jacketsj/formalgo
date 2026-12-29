import Engine.Library.ForestWords.Repair
import BlockFlow.Gen.GridCertificate.Words.Retained

/-! Complete physical outward grid attempt. It discovers a
spanning forest with an all-enabled mask, computes exact shifted
flow repair, applies the original lower numerator shift, and
evaluates the actual signed integer certificate. The resulting
graph, flow and costs are retained for integral recovery. -/

namespace BlockFlow.MaxFlow.GridWords
open Engine Engine.Library Engine.FixedGrid MachineKit.Control


/-- Reduced endpoint array, common denominator, demand and lower
numerators, unscaled upper and cost arrays, blend and anchored
price numerators, and the public signed routing cap. -/
abbrev Input := ArcRowsWords.Input × ℕ × List Parts × List Parts × List Parts ×
  List Parts × List Parts × List Parts × ℕ

def graph (x : Input) := x.1
def denom (x : Input) := x.2.1
def demand (x : Input) := x.2.2.1
def lower (x : Input) := x.2.2.2.1
def upper (x : Input) := x.2.2.2.2.1
def cost (x : Input) := x.2.2.2.2.2.1
def blend (x : Input) := x.2.2.2.2.2.2.1
def price (x : Input) := x.2.2.2.2.2.2.2.1
def cap (x : Input) := x.2.2.2.2.2.2.2.2

def mask (x : Input) := List.replicate (graph x).2.1 1
def repairInput (x : Input) : ForestWords.Repair.Input :=
  ((graph x,mask x),blend x,demand x,cap x)
def shifted (x : Input) := ForestWords.Repair.output (repairInput x)

def flow (x : Input) := ForestWords.Add.output (lower x,shifted x)
def certificate (x : Input) : BlockFlow.Gen.GridCertificate.Words.Input :=
  (graph x,denom x,flow x,price x,upper x,cost x)

def output (x : Input) : BlockFlow.Gen.GridCertificate.Words.Input × BlockFlow.Gen.GridCertificate.Words.Result := (certificate x,BlockFlow.Gen.GridCertificate.Words.output (certificate x))

abbrev RepairTail := ℕ × List Parts × List Parts × List Parts × List Parts
abbrev Repaired := (ForestWords.GraphInput × List Parts) × RepairTail

/-- Actual allocation of the all-enabled mask on the reduced
graph, used by the weight-free forest discovery. -/
def maskPlan : Algorithm (fun x : Input => (x,mask x)) :=
  Algorithm.appendRowsNat (fun x : Input => (graph x).2.1) (fun _ => 1)

/-- The complete physical shifted numerator repair. The
certificate's remaining arrays stay retained once. -/
def repairPlan : Algorithm (fun z : Input × List ℕ =>
    (((graph z.1,z.2),ForestWords.Repair.output ((graph z.1,z.2),blend z.1,demand z.1,cap z.1)),
      (denom z.1,lower z.1,upper z.1,cost z.1,price z.1))) :=
  (ForestWords.Repair.plan.first RepairTail).prepare (fun z : Input × List ℕ =>
    (((graph z.1,z.2),blend z.1,demand z.1,cap z.1),(denom z.1,lower z.1,upper z.1,cost z.1,price z.1)))

/-- Apply the exact lower shift and materialize the retained
certificate input from the original raw graph and scalar arrays. -/
def lowerPlan : Algorithm (fun z : Repaired =>
    (z.1.1.1,z.2.1,ForestWords.Add.output (z.2.2.1,z.1.2),z.2.2.2.2.2,z.2.2.2.1,z.2.2.2.2.1)) :=
  ((ForestWords.Add.plan.first (ArcRowsWords.Input × ℕ × List Parts × List Parts × List Parts)).prepare
    (fun z : Repaired => ((z.2.2.1,z.1.2),(z.1.1.1,z.2.1,z.2.2.2.2.2,z.2.2.2.1,z.2.2.2.2.1)))).map
      (fun z => (z.2.1,z.2.2.1,z.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2))

/-- Complete actual physical integer grid attempt. -/
def plan : Algorithm output :=
  (((maskPlan.thenDo repairPlan).thenDo lowerPlan).thenDo BlockFlow.Gen.GridCertificate.Words.retainedPlan).congr (fun _ => rfl)

def work (x : Input) :=
  ForestWords.Repair.work (repairInput x)+5*(graph x).2.1+3*(lower x).length+15

-- Sketch: One mask allocation, actual shifted repair and
-- exact lower-shift pass precede the one certificate scan.
theorem plan_cost (x : Input) : plan.cost x≤work x := by
  have hr := ForestWords.Repair.plan_cost (repairInput x)
  have hl := ForestWords.Add.plan_cost (lower x,shifted x)
  have ht := BlockFlow.Gen.GridCertificate.Words.retainedPlan_cost (certificate x)
  change ((graph x).2.1+1)+(1+ForestWords.Repair.plan.cost (repairInput x))+
    (1+ForestWords.Add.plan.cost (lower x,shifted x)+1)+BlockFlow.Gen.GridCertificate.Words.retainedPlan.cost (certificate x)≤_
  change ForestWords.Add.plan.cost (lower x,shifted x)=3*(lower x).length+5 at hl
  change BlockFlow.Gen.GridCertificate.Words.retainedPlan.cost (certificate x)≤4*(graph x).2.1+6 at ht
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

attribute [charge_atom] work

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 4000000 in
instance : Growth work := by
  letI : Growth (fun x : Input => ArcRowsWords.work x.1) := Growth.fst ArcRowsWords.work
  unfold work ForestWords.Repair.work ForestWords.graphWork repairInput graph lower blend ForestWords.Repair.oldFlow
  dsimp only
  infer_instance

set_option maxHeartbeats 30000000 in
set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
build_word compiled from solves

end BlockFlow.MaxFlow.GridWords
