import BlockFlow.Impl.Fair.WeightController

/-!
# Initialization and final division for the repeated signed solver

Seed one pair of units per row and one zero per edge. Retain K for
the final average. When K is zero the sum is zero and the divisor
is one. The flag determines whether the caller observes the mean.
-/

namespace BlockFlow.Impl.Fair.WeightLoop.Solve
open Engine Engine.RationalWords

abbrev Input := Nat × Static
abbrev Mid := State × Nat
abbrev Output := Mask × Column

def unitVal : Words := ((1,0),1)

def init (x : Input) : Mid :=
  (( (x.1,x.2,(0,[]),List.replicate x.2.1.1.1.length zero),
    List.replicate (rowCount x.2) (1,unitVal,unitVal)),x.1)

def initPlan : Algorithm init :=
  (((Algorithm.appendRowsNat (fun _ : Input => 0) (fun _ => 0)).thenDo
    (Algorithm.appendRows (fun z : Input × List Nat => z.1.2.1.1.1.length)
      (fun _ => zero))).thenDo
    (Algorithm.appendRows (fun z : (Input × List Nat) × Column => rowCount z.1.1.2)
      (fun _ => (1,unitVal,unitVal)))).map
    (fun z => (((z.1.1.1.1,z.1.1.1.2,(0,z.1.1.2),z.1.2),z.2),z.1.1.1.1))

def quotient (x : Mid) : ZipFold.Input :=
  let m := x.1.1.2.1.1.1.1.length
  ((cap x.1.1.2.1,m,4,List.replicate m ((max 1 x.2,0),1)),1,x.1.1.2.2.2)

def finish (x : Mid) : Output := (x.1.1.2.2.1,(ZipFold.output (quotient x)).2.2)

def division : Algorithm (fun x : Mid => (quotient x,x.1.1.2.2.1)) :=
  (Algorithm.appendRows (fun x : Mid => x.1.1.2.1.1.1.1.length)
    (fun x => ((max 1 x.2,0),1))).map
    (fun z => (((cap z.1.1.1.2.1,z.1.1.1.2.1.1.1.1.length,4,z.2),1,z.1.1.1.2.2.2),
      z.1.1.1.2.2.1))

def finishPlan : Algorithm finish :=
  (division.thenDo (Balance.subtract.first Mask)).map (fun z => (z.2,z.1.2.2))

def result (x : Input) := finish (WeightLoop.output (init x).1,x.1)

def program : Algorithm result :=
  (initPlan.thenDo (WeightLoop.plan.first Nat)).thenDo finishPlan

end BlockFlow.Impl.Fair.WeightLoop.Solve
