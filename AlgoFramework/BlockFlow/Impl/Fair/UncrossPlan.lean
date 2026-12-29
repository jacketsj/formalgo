import BlockFlow.Impl.Fair.ResidualScanWord
import Engine.PlanAllocation

/-! # Uncross two cuts using one residual box

For Boolean masks intersection and union are pointwise minimum and
maximum. Scan both candidates in sequence, reusing the same edges.
Ties select the intersection.
-/

namespace BlockFlow.Impl.Fair.UncrossWords
open Engine Engine.RationalWords MachineKit.Control

abbrev Mask := List Nat
abbrev Input := ResidualScan.Input × Mask
abbrev Mid := ResidualScan.Output × Mask
abbrev Saved := Words × Mask

def size (x : Input) := x.1.2.2.2.length

def low (x : Input) (i : Nat) :=
  min (Coordinates.read x.1.2.2.2 i) (Coordinates.read x.2 i)

def high (x : Input) (i : Nat) :=
  max (Coordinates.read x.1.2.2.2 i) (Coordinates.read x.2 i)

def replace (x : ResidualScan.Input) (s : Mask) : ResidualScan.Input :=
  (x.1,x.2.1,x.2.2.1,s)

def prepare (x : Input) : Input :=
  (replace x.1 ((List.range (size x)).map (low x)),(List.range (size x)).map (high x))

def prepPlan : Algorithm prepare :=
  ((Algorithm.fillRows size low).thenDo
    (Algorithm.fillRows (fun z : Input × Mask => size z.1) (fun z => high z.1))).map
      (fun z => (replace z.1.1.1 z.1.2,z.2))

def rotate (z : Mid) : ResidualScan.Input × Saved :=
  (replace z.1.1 z.2,z.1.2.2,z.1.1.2.2.2)

abbrev Compared := ResidualScan.Output × Saved

def smaller (z : Compared) : Prop :=
  let a := FixedGrid.scale z.1.2.2.2 z.2.1.1
  let b := FixedGrid.scale z.2.1.2 z.1.2.2.1
  a.1 + b.2 ≤ a.2 + b.1

instance smallerDec : DecidablePred smaller := fun z => by unfold smaller; infer_instance

def choose (z : Compared) := if smaller z then z.2.2 else z.1.1.2.2.2

def choosePlan : Algorithm choose :=
  Algorithm.branch smaller (Algorithm.act fun z : Compared => z.2.2)
    (Algorithm.act fun z : Compared => z.1.1.2.2.2)

def middle (x : Input) := rotate (ResidualScan.output (prepare x).1,(prepare x).2)
def output (x : Input) := choose (ResidualScan.output (middle x).1,(middle x).2)

def plan : Algorithm output :=
  (((prepPlan.thenDo (ResidualScan.plan.first Mask)).map rotate).thenDo
    (ResidualScan.plan.first Saved)).thenDo choosePlan

def work (x : Input) :=
  2*(3*size x+4) + 4 + 2*ResidualScan.work x.1

theorem solves : plan.kernel.Solves (fun x y => y = output x) work := by
  apply plan.correct.bound
  intro x
  change (size x+1+(2*size x+3)+(size x+1+(2*size x+3))+1+
    ResidualScan.work x.1+1+ResidualScan.work x.1+2) ≤ _
  unfold work
  omega

end BlockFlow.Impl.Fair.UncrossWords
