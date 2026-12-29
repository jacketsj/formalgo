import BlockFlow.Impl.Fair.WeightLayout
import Engine.ClonePlan

/-!
# Signed row views at a weight iteration

One view orders the two signs before the scale for coefficient
evaluation. The update reads the scale first. Both tables are
filled separately and the original sparse layouts are retained.
-/

namespace BlockFlow.Impl.Fair.WeightLoop

open Engine Engine.RationalWords

abbrev Restore := Parameters × List UpdateWords.Signs × Carry
abbrev Request := ResponseWords.Input × Restore
abbrev Reply := Route.Output × Restore
abbrev RecordInput := Nat × Column × Pairs
abbrev Records := List CoeffRows.Row × List UpdateWords.Signs

def recordInput (x : State) : RecordInput := (rowCount x.1.2.1,x.1.2.1.2.2,x.2)

def coeff (r : RecordInput) (i : Nat) : CoeffRows.Row :=
  let p := (Coordinates.read r.2.2 i).2
  (p.1,p.2,Coordinates.read r.2.1 i)

def signs (r : RecordInput) (i : Nat) : UpdateWords.Signs :=
  (Coordinates.read r.2.1 i,(Coordinates.read r.2.2 i).2)

def records (r : RecordInput) : Records :=
  ((List.range r.1).map (coeff r),(List.range r.1).map (signs r))

def recordsPlan : Algorithm records :=
  ((Algorithm.fillRows Prod.fst coeff).thenDo
    ((Algorithm.fillRows Prod.fst signs).first (List CoeffRows.Row))).map
      (fun y => (y.2,y.1.2))

abbrev Scratch := ((Layouts × Parameters) × Carry)

def copied (x : State) : RecordInput × Scratch :=
  (recordInput x, (x.1.2.1.1,x.1.2.1.2.1),x.1)

def copyPlan : Algorithm copied :=
  (((ClonePlan.plan Static).first (Nat × Mask × Column × Pairs)).prepare
    (fun x : State => (x.1.2.1,x.1.1,x.1.2.2.1,x.1.2.2.2,x.2))).map
    (fun y => ((rowCount y.1.1,y.1.1.2.2,y.2.2.2.2),(y.1.1.1,y.1.1.2.1),
      y.2.1,y.1.2,y.2.2.1,y.2.2.2.1))

def request (x : State) : Request :=
  let s := x.1.2.1
  let t := records (recordInput x)
  ((((cap s,0,rowCount s,t.1),s.1.2),s.1.1),s.2.1,t.2,x.1)

def requestPlan : Algorithm request :=
  (copyPlan.thenDo (recordsPlan.first Scratch)).map
    (fun y => ((((cap y.2.2.2.1,0,rowCount y.2.2.2.1,y.1.1),y.2.1.1.2),y.2.1.1.1),
      y.2.1.2,y.1.2,y.2.2))

def reply (x : Request) : Reply := (ResponseWords.output x.1,x.2)

def replyPlan : Algorithm reply := ResponseWords.plan.first Restore

end BlockFlow.Impl.Fair.WeightLoop
