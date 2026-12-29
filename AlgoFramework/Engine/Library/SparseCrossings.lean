import Engine.Library.FlatRuns.ExpandKeep
import Engine.Library.FlatRuns.ExpandCorrect
import Engine.Library.SparseMembership
import Engine.Library.FlagFilter

/-! Ordered sparse crossing queries. An incidence record encodes an
event tag and its opposite vertex. Expand every listed member, retain
those whose opposite vertex is absent in the same row, then recover
the labels. Repeated members and incidences keep their full original
occurrence order. -/

namespace Engine.Library.SparseCrossings
open Engine Engine.Library MachineKit.Control

abbrev CSR := List Nat × List Nat
/-- Node radix, event-tag radix, member CSR and incidence CSR. -/
abbrev Input := Nat × Nat × CSR × CSR
abbrev MemberOut := Input × List Nat
abbrev CandidateOut := Nat × Nat × CSR × List Nat × List Nat
abbrev FlagOut := Nat × Nat × CSR × List Nat × List Nat
abbrev Output := CSR × CSR

def nodeBase (x : Input) : Nat := x.1
def tagBase (x : Input) : Nat := x.2.1
def members (x : Input) : CSR := x.2.2.1
def incidents (x : Input) : CSR := x.2.2.2
def rowCount (x : Input) : Nat := (members x).1.length

def memberQueries (x : Input) : List (Nat × Nat) :=
  (List.range (rowCount x)).map (fun i => (i,i))

def memberInput (x : Input) : FlatRuns.Expand.Input :=
  (nodeBase x,members x,memberQueries x)

def memberStage (x : Input) : MemberOut := (x,FlatRuns.Expand.output (memberInput x))

def memberPlan : Algorithm memberStage :=
  ((Algorithm.fillRows rowCount (fun _ i => (i,i))).thenDo
    ((FlatRuns.Expand.keepPlan.first (Nat × CSR)).prepare (fun z : Input × List (Nat × Nat) =>
      ((nodeBase z.1,members z.1,z.2),tagBase z.1,incidents z.1)))).map
        (fun z => ((z.1.1.1,z.2.1,z.1.1.2.1,z.2.2),z.1.2))

def candidateQuery (z : MemberOut) (i : Nat) : Nat × Nat :=
  let a := Coordinates.read z.2 i
  (a/nodeBase z.1,a%nodeBase z.1)

def candidateQueries (z : MemberOut) : List (Nat × Nat) :=
  (List.range z.2.length).map (candidateQuery z)

def candidateInput (z : MemberOut) : FlatRuns.Expand.Input :=
  (nodeBase z.1*tagBase z.1,incidents z.1,candidateQueries z)

def candidateStage (z : MemberOut) : CandidateOut :=
  (nodeBase z.1,tagBase z.1,members z.1,z.2,FlatRuns.Expand.output (candidateInput z))

def candidatePlan : Algorithm candidateStage :=
  (Algorithm.fillRows (fun z : MemberOut => z.2.length) candidateQuery).thenDo
    (((FlatRuns.Expand.plan.first (Nat × Nat × CSR × List Nat)).prepare
      (fun z : MemberOut × List (Nat × Nat) =>
        ((nodeBase z.1.1*tagBase z.1.1,incidents z.1.1,z.2),
          nodeBase z.1.1,tagBase z.1.1,members z.1.1,z.1.2))).map
      (fun z => (z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2,z.1)))

def oppositeKey (z : CandidateOut) (a : Nat) : Nat :=
  a/(z.1*z.2.1)*z.1+a%z.1

def oppositeKeys (z : CandidateOut) : List Nat := z.2.2.2.2.map (oppositeKey z)

def flagInput (z : CandidateOut) : SparseMembership.Input :=
  (z.2.2.1.1.length*z.1,z.2.2.2.1,oppositeKeys z)

def flagStage (z : CandidateOut) : FlagOut :=
  (z.1,z.2.1,z.2.2.1,z.2.2.2.2,SparseMembership.output (flagInput z))

def oppositePlan : Algorithm (fun z : CandidateOut => (z,oppositeKeys z)) :=
  (Algorithm.fillRows (fun z : CandidateOut => z.2.2.2.2.length)
    (fun z i => oppositeKey z (Coordinates.read z.2.2.2.2 i))).congr
      (fun z => by
        congr 1
        rw [show (fun i => oppositeKey z (Coordinates.read z.2.2.2.2 i)) =
          oppositeKey z ∘ Coordinates.read z.2.2.2.2 from rfl,← List.map_map,FlatRuns.read_range]
        rfl)

def flagPlan : Algorithm flagStage :=
  (oppositePlan.thenDo ((SparseMembership.plan.first (Nat × Nat × CSR × List Nat)).prepare
    (fun z : CandidateOut × List Nat =>
      ((z.1.2.2.1.1.length*z.1.1,z.1.2.2.2.1,z.2),z.1.1,z.1.2.1,z.1.2.2.1,z.1.2.2.2.2)))).map
      (fun z => (z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2,z.1))

def filtered (z : FlagOut) : List Nat := FlagFilter.output (z.2.2.2.1,z.2.2.2.2)

def filterPrepare (z : FlagOut) : FlagFilter.Input × (Nat × Nat × CSR) :=
  ((z.2.2.2.1,z.2.2.2.2),z.1,z.2.1,z.2.2.1)

abbrev FilterOut := List Nat × (Nat × Nat × CSR)

def filterStage (z : FlagOut) : FilterOut := (filtered z,z.1,z.2.1,z.2.2.1)

def filterPlan : Algorithm filterStage := (FlagFilter.plan.first (Nat × Nat × CSR)).prepare filterPrepare

def strip (z : FilterOut) : List Nat := z.1.map (fun k => k/z.2.1)

def stripPlan : Algorithm (fun z : FilterOut => (z.2.2,strip z)) :=
  ((Algorithm.fillRows (fun z : FilterOut => z.1.length)
    (fun z i => Coordinates.read z.1 i/z.2.1)).map
      (fun z => (z.1.2.2,z.2))).congr (fun z => by
        congr 1
        rw [show (fun i => Coordinates.read z.1 i/z.2.1) =
            (fun k => k/z.2.1) ∘ Coordinates.read z.1 from rfl,← List.map_map,FlatRuns.read_range]
        rfl)

def finalStage (z : FlagOut) : Output :=
  (z.2.2.1,FlatRuns.CSR.output (z.2.1,z.2.2.1.1.length,strip (filterStage z)))

def finalPlan : Algorithm finalStage :=
  ((filterPlan.thenDo stripPlan).thenDo
    ((FlatRuns.CSR.plan.first CSR).prepare
      (fun z : (Nat × CSR) × List Nat => ((z.1.1,z.1.2.1.length,z.2),z.1.2)))).map Prod.swap

def output (x : Input) : Output := finalStage (flagStage (candidateStage (memberStage x)))

def plan : Algorithm output := ((memberPlan.thenDo candidatePlan).thenDo flagPlan).thenDo finalPlan

theorem solves : plan.kernel.Solves (fun x y => y=output x) plan.cost := plan.correct

end Engine.Library.SparseCrossings
