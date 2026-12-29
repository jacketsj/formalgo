import BlockFlow.Impl.Fair.UncrossWord
import BlockFlow.Impl.Fair.WeightSolvePlan
import Engine.RationalZipExact

/-! # Apply either kind of directed reply to the outer state

The flow branch updates the total and the edge column. The cut
branch replaces only the mask. Both count the completed call.
-/

namespace BlockFlow.Impl.Fair.AdvanceWords
open Engine Engine.RationalWords MachineKit.Control WeightLoop

abbrev Active := List Nat × Column × Words × Nat
abbrev Input := (Nat × Nat × Words × List OrientedBox.Edge) × Solve.Output × Active
abbrev Held := List Nat × Nat
abbrev Left := ZipFold.Input × Held
abbrev After := Words × Held
abbrev Right := Column × Words × Nat

def isFlow (x : Input) := x.2.1.1.1 = 0
instance : DecidablePred isFlow := fun x => Nat.decEq _ _

def loadFlow (x : Input) : Guard.Input × Left :=
  let a := x.2.2
  ((x.1.1,1,a.2.2.1,x.1.2.2.1),
    ((x.1.1,x.1.2.1,1,x.2.1.2),1,a.2.1),a.1,a.2.2.2)

def move (y : Service.Reply × Left) : ZipFold.Input × After :=
  (y.2.1,y.1.2.1,y.2.2)

def save (y : ZipFold.Input × After) : Active :=
  (y.2.2.1,y.1.2.2,y.2.1,y.2.2.2+1)

def byFlow (x : Input) : Active :=
  let p := loadFlow x
  let q := move (Guard.run p.1,p.2)
  save (ZipFold.output q.1,q.2)

def addValue : Algorithm Guard.run := ⟨Guard.plan.kernel,Guard.work,Guard.solves⟩
def addFlow : Algorithm ZipFold.output := ⟨ZipFold.controller,ZipFold.work,ZipFold.solves⟩

def flowPlan : Algorithm byFlow :=
  ((((addValue.first Left).prepare loadFlow).map move).thenDo (addFlow.first After)).map save

def loadCut (x : Input) : UncrossWords.Input × Right :=
  (((x.1.1,x.1.2.1,x.1.2.2.2,x.2.2.1),x.2.1.1.2),x.2.2.2)

def storeCut (y : List Nat × Right) : Active := (y.1,y.2.1,y.2.2.1,y.2.2.2+1)

def byCut (x : Input) := storeCut (UncrossWords.output (loadCut x).1,(loadCut x).2)

def uncross : Algorithm UncrossWords.output :=
  ⟨UncrossWords.plan.kernel,UncrossWords.work,UncrossWords.solves⟩

def cutPlan : Algorithm byCut := ((uncross.first Right).prepare loadCut).map storeCut

def output (x : Input) := if isFlow x then byFlow x else byCut x

def plan : Algorithm output := Algorithm.branch isFlow flowPlan cutPlan

def work (x : Input) := 1 + max
  (1 + Guard.work (loadFlow x).1 + 1 + ZipFold.work (loadFlow x).2.1 + 1)
  (1 + UncrossWords.work (loadCut x).1 + 1)

theorem solves : plan.kernel.Solves (fun x y => y = output x) work := plan.correct

end BlockFlow.Impl.Fair.AdvanceWords
