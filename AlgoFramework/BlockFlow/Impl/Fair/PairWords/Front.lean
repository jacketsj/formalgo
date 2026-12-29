import BlockFlow.Impl.Fair.PairWords.Params
import BlockFlow.Impl.Fair.IterationWord
import BlockFlow.Impl.Fair.ForestWords.MaximumRetained
import MachineKit.Retain

/-! Physical fair-pair front end. Compute the shared parameters,
initialize the actual residual loop, complete its metered countdown,
then construct the maximum forest. The graph and original capacity
column move out of the retained iteration state during forest
construction and return with the completed postorder. -/
namespace BlockFlow.Impl.Fair.PairWords.Front
open Engine Engine.Library Engine.RationalWords MachineKit.Control
open BlockFlow.Impl.Fair
open BlockFlow.Impl.Fair.ForestWords

abbrev Graph := ArcRowsWords.Input
abbrev Column := List Words
/-- Source and sink, epsilon, q, number of residual iterations. -/
abbrev Parameters := Nat × Nat × Words × Words × Nat
/-- Routing rounds, rational magnitude cap, balancing cap, doubled common grid. -/
abbrev Runtime := Nat × Nat × Nat × Nat
abbrev Input := Graph × ProgressWords.Tables × Column × Parameters × Runtime
abbrev Scalars := Words × Words
abbrev Postorder := Maximum.Postorder
abbrev Iterated := IterationWords.State × Scalars
abbrev Output := IterationWords.State × Postorder × Words × Words

def graph (x : Input) := x.1
def tables (x : Input) := x.2.1
def base (x : Input) := x.2.2.1
def params (x : Input) := x.2.2.2.1
def runtime (x : Input) := x.2.2.2.2
def s (x : Input) := (params x).1
def t (x : Input) := (params x).2.1
def ε (x : Input) := (params x).2.2.1
def q (x : Input) := (params x).2.2.2.1
def N (x : Input) := (params x).2.2.2.2
def k (x : Input) := (runtime x).1
def C (x : Input) := (runtime x).2.1
def balCap (x : Input) := (runtime x).2.2.1
def D2 (x : Input) := (runtime x).2.2.2

def n (x : Input) := (graph x).1
def m (x : Input) := (graph x).2.1
def paramInput (x : Input) : Params.Input := (C x,ε x,q x,N x)
abbrev Prepared := Params.Output × Input
def paramStage (x : Input) : Prepared := (Params.output (paramInput x),x)
def paramPlan : Algorithm paramStage :=
  (Params.plan.first Input).prepare (fun x => (paramInput x,x))

def mark (x : Input) (v : Nat) : Nat := if v=s x then 1 else 0
def marks (x : Input) : List Nat := (List.range (n x)).map (mark x)
def initialState (z : Prepared) : IterationWords.State :=
  let x := z.2
  (((C x,z.1.1,(marks x,(graph x).2.2),base x,List.replicate (m x) zero),
    ((z.1.2,k x,balCap x,D2 x,s x,t x),tables x),zero,0),N x,0)
def init (z : Prepared) : Iterated := (initialState z,ε z.2,q z.2)
def markPlan : Algorithm (fun z : Prepared => (z,marks z.2)) :=
  Algorithm.fillRows (fun z : Prepared => n z.2) (fun z i => mark z.2 i)
def flowPlan : Algorithm (fun z : Prepared × List Nat =>
    (z,List.replicate (m z.1.2) zero)) :=
  Algorithm.appendRows (fun z : Prepared × List Nat => m z.1.2) (fun _ => zero)
def initPlan : Algorithm init :=
  (markPlan.thenDo flowPlan).map (fun z =>
    let θη := z.1.1.1
    let x := z.1.1.2
    ((((C x,θη.1,(z.1.2,(graph x).2.2),base x,z.2),
      ((θη.2,k x,balCap x,D2 x,s x,t x),tables x),zero,0),N x,0),ε x,q x))

def prepared (x : Input) : Iterated := init (paramStage x)
def preparePlan : Algorithm prepared := paramPlan.thenDo initPlan

def iterationStage (z : Iterated) : Iterated := (IterationWords.output z.1,z.2)
def iteratePlan : Algorithm iterationStage :=
  (⟨IterationWords.controller,IterationWords.work,IterationWords.solves⟩ :
    Algorithm IterationWords.output).first Scalars

abbrev ForestSaved := Nat × Words × List Nat × Column × StepWords.Tail × Nat × Nat × Words × Words

def forestInput (z : Iterated) : Maximum.Input :=
  let r := z.1.1.1
  let cut := r.2.2.1
  ((cut.1.length,cut.2.length,cut.2),r.2.2.2.1,r.1)
def forestSaved (z : Iterated) : ForestSaved :=
  let r := z.1.1.1
  (r.1,r.2.1,r.2.2.1.1,r.2.2.2.2,z.1.1.2,z.1.2.1,z.1.2.2,z.2.1,z.2.2)
def forestFinish (z : Maximum.RetainedOutput × ForestSaved) : Output :=
  let (cap,θ,ms,f,tail,fuel,flag,e,q) := z.2
  let st : IterationWords.State := (((cap,θ,(ms,z.1.1.2.2),z.1.2.1,f),tail),fuel,flag)
  (st,z.1.2.2,e,q)

def forestStage (z : Iterated) : Output :=
  forestFinish (Maximum.retainedOutput (forestInput z),forestSaved z)
def forestPlan : Algorithm forestStage :=
  ((Maximum.retainedPlan.first ForestSaved).prepare
    (fun z => (forestInput z,forestSaved z))).map forestFinish

theorem forestStage_eq (z : Iterated) :
    forestStage z=(z.1,(Maximum.output (forestInput z)).2,z.2) := rfl

def output (x : Input) : Output := forestStage (iterationStage (prepared x))
def plan : Algorithm output := (preparePlan.thenDo iteratePlan).thenDo forestPlan

def prepareWork (x : Input) :=
  Params.work (paramInput x)+3*n x+3*m x+10
def work (x : Input) :=
  prepareWork x+IterationWords.work (prepared x).1+
    Maximum.retainedWork (forestInput (iterationStage (prepared x)))+2

set_option maxHeartbeats 1000000 in
-- Keep the wide retained preparation as a named cost expression.
theorem preparePlan_cost (x : Input) : preparePlan.cost x  ≤  prepareWork x := by
  have hp := Params.plan_cost (paramInput x)
  change (1+Params.plan.cost (paramInput x))+((n x+1+(2*n x+3))+
    (m x+1+(2*m x+3))+1) ≤ _
  unfold prepareWork
  omega

theorem forestPlan_cost (x : Iterated) : forestPlan.cost x  ≤  Maximum.retainedWork (forestInput x)+2 := by
  have h := Maximum.retainedPlan_cost (forestInput x)
  change 1+Maximum.retainedPlan.cost (forestInput x)+1 ≤ _
  omega

theorem plan_cost (x : Input) : plan.cost x  ≤  work x := by
  have hp := preparePlan_cost x
  have hf := forestPlan_cost (iterationStage (prepared x))
  change preparePlan.cost x+IterationWords.work (prepared x).1+
    forestPlan.cost (iterationStage (prepared x)) ≤ _
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

end BlockFlow.Impl.Fair.PairWords.Front
