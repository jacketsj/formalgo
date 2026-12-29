import Engine.RationalRowBatchBuild
import Engine.Segments

/-! Physical split-vertex numerator preparation. The shared capacity
residual and head arrays are used at each original incidence. An
original vertex accumulates the negative head residuals and adds its
balance residual at row exit. A midpoint has an empty incidence scan
and returns its capacity residual. -/

namespace BlockFlow.Impl.BuildWords.VertexNumerator
open Engine Engine.RationalWords

/-- Capacity residual and original head index of one edge. -/
abbrev Edge := Nat × Words
abbrev Graph := List Edge × List Nat
abbrev Header := Nat × Nat × Nat × Words
abbrev View := Nat × Nat × Nat × Graph

/-- Cap, balance residuals, capacity/head rows, original incidence CSR. -/
abbrev Input := Nat × List Words × List Edge × (List Nat × List Nat)
abbrev Env := RowBatch.Env Graph Header

def vertices (x : Input) : Nat := x.2.1.length

def count (x : Input) : Nat := vertices x+x.2.2.1.length

def rowHeader (x : Input) (i : Nat) : Header :=
  if i < vertices x then
    (i, Segments.start x.2.2.2 i, Segments.size x.2.2.2 i, Coordinates.read x.2.1 i)
  else (i,0,0,(Coordinates.read x.2.2.1 (i-vertices x)).2)

def prepare (x : Input) : Env :=
  (x.1,(x.2.2.1,x.2.2.2.2),count x,(List.range (count x)).map (rowHeader x))

def preparePlan : Algorithm prepare :=
  (Algorithm.fillRows count rowHeader).map (fun z =>
    (z.1.1,(z.1.2.2.1,z.1.2.2.2.2),count z.1,z.2))

def view (g : Graph) (r : Header) : View := (r.1,r.2.1,r.2.2.1,g)
def restore (p : View) : Graph := p.2.2.2
def size (p : View) : Nat := min p.2.2.1 (p.2.2.2.2.length-p.2.1)

def term (p : View) (i : Nat) : Nat × Words :=
  let e := Coordinates.read p.2.2.2.1 (Coordinates.read p.2.2.2.2 (p.2.1+i))
  if e.1 = p.1 then (2,e.2) else (1,zero)

def post (r : Header) (w : Words) : Service.Query := (1,w,r.2.2.2)

def core : Algorithm (RowBatch.build size term view post) := RowBatch.buildPlan size term view post

def output (x : Input) : List IndexFold.Acc :=
  (RowBatch.build size term view post (prepare x)).2

def plan : Algorithm output := (preparePlan.thenDo core).map Prod.snd

def work (x : Input) : Nat := 3*count x+6+RowBatch.buildWork size view (prepare x)

theorem plan_cost (x : Input) : plan.cost x = work x := by
  change (count x+1+(2*count x+3)+1)+RowBatch.buildWork size view (prepare x)+1=_
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y = output x) work := by
  apply plan.correct.bound
  intro x
  rw [plan_cost]

end BlockFlow.Impl.BuildWords.VertexNumerator
