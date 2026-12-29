import BlockFlow.Impl.Fair.CorrectionWords.Storage
import Engine.RationalBalanceWord

/-! # Correct the demand, accumulate flow, and halve the scale

The endpoint scan returns ownership of the edge column. The
addition then consumes it while updating the total in place.
The new demand and updated total pass through the scalar division.
-/

namespace BlockFlow.Impl.Fair.CorrectionWords
open Engine Engine.RationalWords MachineKit.Control WeightLoop

abbrev Held := List Nat × ProgressWords.Tables × Column × Aux
abbrev Packed := Balance.Saved × Held
abbrev Balanced := Balance.Output × Held
abbrev Adding := ZipFold.Input × Shared × Column × Header × Words
abbrev Halving := Guard.Input × Shared × Column × Header × Column

def pack (z : Routed × List Nat) : Packed :=
  let p := z.1.2
  let r := p.1.1
  let g := p.2.2.1.2.2
  (((g.2.1,r.1.1.length,r.1.2.length,1,r.1.2,z.1.1.2,z.2),g.1,p.1.2),
    r.1.1,r.2,p.2)

def packed (z : Routed) := pack (z,[])

def balance (x : Packed) : Balanced := (Balance.output x.1,x.2)

def align (z : Balanced) : Adding :=
  let a := z.2.2.2.2
  let g := EndpointPack.edges z.1.1
  (((a.1.2.2.1,g.length,1,EndpointPack.values z.1.1),1,a.2.2),
    (((z.2.1,g),z.2.2.1),z.1.2.2),z.2.2.2.1,a.1,a.2.1)

def add (x : Adding) : Adding := (ZipFold.output x.1,x.2)

def halve (z : Adding) : Halving :=
  let a := z.2.2.2
  ((a.1.2.2.1,4,a.2,((2,0),1)),z.2.1,z.2.2.1,a.1,z.1.2.2)

def publish (z : Service.Reply × Shared × Column × Header × Column) : Input :=
  (z.2.1,z.2.2.1,z.2.2.2.1,z.1.2.1,z.2.2.2.2)

def half (x : Halving) := publish (Guard.run x.1,x.2)
def amended (x : Routed) := align (balance (packed x))
def update (x : Routed) := half (halve (add (amended x)))

def packPlan : Algorithm packed :=
  (Algorithm.appendRowsNat (fun _ => 0) (fun _ => 0)).map pack

def scanPlan : Algorithm balance :=
  (⟨Balance.plan.kernel,Balance.work,Balance.solves⟩ : Algorithm Balance.output).first Held

def addPlan : Algorithm add := Broadcast.zip.first _
def halfPlan : Algorithm half :=
  ((⟨Guard.plan.kernel,Guard.work,Guard.solves⟩ : Algorithm Guard.run).first _).map publish

def updatePlan : Algorithm update :=
  ((((packPlan.thenDo scanPlan).map align).thenDo addPlan).map halve).thenDo halfPlan

def updatePrice (x : Routed) :=
  2+Balance.work (packed x).1+1+ZipFold.work (amended x).1+1+
    (Guard.work (halve (add (amended x))).1+1)

theorem updates : updatePlan.kernel.Solves (fun x y => y = update x) updatePrice :=
  updatePlan.correct

end BlockFlow.Impl.Fair.CorrectionWords
