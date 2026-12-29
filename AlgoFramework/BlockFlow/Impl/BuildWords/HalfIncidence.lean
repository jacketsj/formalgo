import Engine.Library.FlatRuns.ExpandCorrect
import Engine.Library.FlagFilter

/-! Ordered oriented half-edge incidence rows. Each original incidence
occurrence yields its flow half if the tail matches and its slack half
if the head matches, in that order. Every midpoint has both halves.
The event tag's parity distinguishes the midpoint from the original
endpoint. Invalid source incidences are skipped with the same tests
as the original width/scatter routines. -/

namespace BlockFlow.Impl.BuildWords.HalfIncidence
open Engine Engine.Library Engine.Library.FlatRuns

abbrev CSR := List Nat × List Nat
abbrev Edge := Nat × Nat
/-- Original vertex count, edge count, endpoint table and raw incidence CSR. -/
abbrev Input := Nat × Nat × List Edge × CSR
abbrev Expanded := Nat × Nat × List Edge × List Nat
abbrev Packed := List Nat × List Nat

def nodes (n m : Nat) : Nat := n+m+1
def tags (m : Nat) : Nat := 4*m+1
def cellBase (n m : Nat) : Nat := nodes n m*tags m

def rowQueries (x : Input) : List (Nat × Nat) :=
  (List.range x.2.2.2.1.length).map (fun i => (i,i))

def expandInput (x : Input) : Expand.Input := (x.2.1+1,x.2.2.2,rowQueries x)

def expanded (x : Input) : Expanded := (x.1,x.2.1,x.2.2.1,Expand.output (expandInput x))

def expandPlan : Algorithm expanded :=
  (Algorithm.fillRows (fun x : Input => x.2.2.2.1.length) (fun _ i => (i,i))).thenDo
    (((Expand.plan.first (Nat × Nat × List Edge)).prepare (fun z : Input × List (Nat × Nat) =>
      ((z.1.2.1+1,z.1.2.2.2,z.2),z.1.1,z.1.2.1,z.1.2.2.1))).map
        (fun z => (z.2.1,z.2.2.1,z.2.2.2,z.1)))

def slotCount (x : Expanded) : Nat := 2*(x.2.2.2.length+x.2.1)

/-- The record is encoded by vertex, half-edge tag, and opposite node.
The paired flag is zero exactly when the record is present. -/
def slot (x : Expanded) (i : Nat) : Nat × Nat :=
  let k := i/2
  let h := i%2
  let N := nodes x.1 x.2.1
  let B := cellBase x.1 x.2.1
  if k < x.2.2.2.length then
    let a := Coordinates.read x.2.2.2 k
    let v := a/(x.2.1+1)
    let e := a%(x.2.1+1)
    let ends := Coordinates.read x.2.2.1 e
    let side := if h=0 then ends.1 else ends.2
    let t := 2*(e+h*x.2.1)
    (v*B+t*N+(x.1+e),if side=v then 0 else 1)
  else
    let e := k-x.2.2.2.length
    let ends := Coordinates.read x.2.2.1 e
    let side := if h=0 then ends.1 else ends.2
    let t := 2*(e+h*x.2.1)+1
    ((x.1+e)*B+t*N+side,0)

def keys (x : Expanded) : List Nat := (List.range (slotCount x)).map (fun i => (slot x i).1)
def flags (x : Expanded) : List Nat := (List.range (slotCount x)).map (fun i => (slot x i).2)

def packed (x : Expanded) : (Nat × Nat) × Packed :=
  ((x.1,x.2.1),keys x,flags x)

def packPlan : Algorithm packed :=
  ((Algorithm.fillRows slotCount (fun x i => (slot x i).1)).thenDo
    (Algorithm.fillRows (fun z : Expanded × List Nat => slotCount z.1)
      (fun z i => (slot z.1 i).2))).map (fun z => ((z.1.1.1,z.1.1.2.1),z.1.2,z.2))

def filterStage (z : (Nat × Nat) × Packed) : FlatRuns.CSR.Input :=
  (cellBase z.1.1 z.1.2,z.1.1+z.1.2,FlagFilter.output z.2)

def filterPlan : Algorithm filterStage :=
  ((FlagFilter.plan.first (Nat × Nat)).prepare Prod.swap).map
    (fun z => (cellBase z.2.1 z.2.2,z.2.1+z.2.2,z.1))

def output (x : Input) : CSR := FlatRuns.CSR.output (filterStage (packed (expanded x)))
def plan : Algorithm output :=
  ((expandPlan.thenDo packPlan).thenDo filterPlan).thenDo FlatRuns.CSR.plan

theorem solves : plan.kernel.Solves (fun x y => y=output x) plan.cost := plan.correct

end BlockFlow.Impl.BuildWords.HalfIncidence
