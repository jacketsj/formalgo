import Engine.Library.EulerWords.BinaryLoopProgram
import Engine.Library.NaturalIncidenceEndpoint

/-! Complete physical integral recovery from an accepted integer
certificate. Prepare its immutable original reduced incidence
table once, evaluate the explicit invariant-guided binary
rounding loop, and restrict to the original edge prefix. -/

namespace BlockFlow.MaxFlow.GridWords.Integral
open Engine Engine.Library Engine.FixedGrid MachineKit.Control

/-- Denominator bit count and original-edge count, reduced
endpoint array, unscaled cost and rounded flow numerator. -/
abbrev Input := (ℕ × ℕ) × ArcRowsWords.Input × List Parts × List Parts

def graph (x : Input) := x.2.1
def cost (x : Input) := x.2.2.1
def flow (x : Input) := x.2.2.2
def bitCount (x : Input) := x.1.1
def edgeCount (x : Input) := x.1.2

def loopInput (x : Input) : EulerWords.BinaryLoop.State :=
  (bitCount x,((graph x,ArcRowsWords.output (graph x),cost x),flow x))

/-- Prepare the immutable oriented CSR only once for all
subsequent bit passes. The original endpoint table stays retained. -/
def preparePlan : Algorithm (fun x : Input => (loopInput x,edgeCount x)) :=
  let keys := Algorithm.fillRows (fun x : Input => 2*(graph x).2.1)
    (fun x i => NaturalIncidence.Endpoint.occurrence (graph x) i)
  let pack := (NaturalIncidence.plan.second Input).prepare
    (fun z : Input × List ℕ => (z.1,((graph z.1).1,z.2)))
  (keys.thenDo pack).map (fun z => ((bitCount z.1,((graph z.1,z.2,cost z.1),flow z.1)),edgeCount z.1))

/-- Natural output of a signed integer word restricted to the
original edge prefix. Negative malformed inputs decode to zero. -/
def entry (x : List Parts × ℕ) (i : ℕ) :=
  let q := Coordinates.read x.1 i
  q.1-q.2

def restrictOutput (x : List Parts × ℕ) := (List.range x.2).map (entry x)
def restrictPlan : Algorithm restrictOutput :=
  (Algorithm.tabulateAction (fun x : List Parts × ℕ => x.2) entry).congr (fun _ => rfl)

-- Sketch: One actual indexed read from the reduced integral
-- array for each original edge.
theorem restrictPlan_cost (x : List Parts × ℕ) : restrictPlan.cost x=3*x.2+5 := by
  change (x.2+1)+(2*x.2+3)+1=_
  omega

def output (x : Input) := restrictOutput (EulerWords.BinaryLoop.output (loopInput x),edgeCount x)

/-- Actual complete integral-recovery source controller. -/
def plan : Algorithm output :=
  (preparePlan.thenDo (EulerWords.BinaryLoop.algorithm.first ℕ)).thenDo restrictPlan

def work (x : Input) := (ArcRowsWords.work (graph x)+1)+EulerWords.BinaryLoop.work (loopInput x)+3*edgeCount x+5

-- Sketch: The oriented CSR is the same key fill and stable sort
-- as ArcRowsWords, with original arrays carried once. The
-- invariant-driven bit loop and final prefix scan are separate.
theorem preparePlan_cost (x : Input) : preparePlan.cost x≤ArcRowsWords.work (graph x)+1 := by
  have h := ArcRowsWords.plan_cost (graph x)
  change (2*(graph x).2.1+1+(2*(2*(graph x).2.1)+3))+
    (1+NaturalIncidence.plan.cost (NaturalIncidence.Endpoint.keyInput (graph x)))+1≤_
  change (2*(graph x).2.1+1+(2*(2*(graph x).2.1)+3)+1)+
    NaturalIncidence.plan.cost (NaturalIncidence.Endpoint.keyInput (graph x))≤_ at h
  omega

-- Sketch: All three independently certified stages are paid
-- by their actual primitive work allowances.
theorem plan_cost (x : Input) : plan.cost x≤work x := by
  change preparePlan.cost x+EulerWords.BinaryLoop.work (loopInput x)+
    restrictPlan.cost (EulerWords.BinaryLoop.output (loopInput x),edgeCount x)≤_
  rw [restrictPlan_cost]
  exact Nat.add_le_add_right (Nat.add_le_add_right (preparePlan_cost x) _) _

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

instance : Growth work := by
  letI : Growth (fun x : Input => ArcRowsWords.work x.2.1) :=
    Growth.comp ArcRowsWords.work (fun x : Input => x.2.1)
      (fun x => Growth.MetricPath.le (u:=fun x : Input => x.2.1) x)
  unfold work EulerWords.BinaryLoop.work EulerWords.BinaryPass.work loopInput graph cost flow bitCount edgeCount
  dsimp only
  infer_instance

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.infer preparePlan.kernel) (EulerWords.BinaryLoop.tree.first ℕ))
    (.infer restrictPlan.kernel)

set_option maxHeartbeats 20000000 in
set_option synthInstance.maxHeartbeats 3000000 in
set_option synthInstance.maxSize 8192 in
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.MaxFlow.GridWords.Integral
