import Engine.Wide.BitsLaws
import Engine.Iterate
import Engine.PlanAllocation
import MachineKit.VerifiedRegion

/-! Ripple carry across a fixed-width pair. Mode zero adds. The
other mode complements the second operand and starts with carry
one, giving subtraction modulo the public width. No place-value
powers are materialized by the machine. -/
namespace Engine.Wide.Bits.Ripple
open Engine MachineKit.Control

abbrev Input := Nat × List Nat × List Nat
abbrev State := List Nat × Nat

def width (x : Input) := x.2.1.length
def initial (x : Input) := if x.1=0 then 0 else 1
def start (x : Input) : State := (List.replicate (width x) 0,initial x)

def rhsBit (mode b : Nat) := if mode=0 then min 1 b else 1-min 1 b
def cellSum (x : Input) (z : State) (i : Nat) :=
  min 1 (Coordinates.read x.2.1 i)+rhsBit x.1 (Coordinates.read x.2.2 i)+z.2

def step (x : Input) (z : State) (i : Nat) : State :=
  let s := cellSum x z i
  (z.1.set i (s%2),s/2)

def scanned (x : Input) (i : Nat) := (List.range i).foldl (step x) (start x)
def output (x : Input) : State := scanned x (width x)

def allocate := Algorithm.appendRowsNat width (fun _ => 0)
def loop := Algorithm.rangeFoldWith step
def plan : Algorithm output :=
  (allocate.thenDo (loop.prepare fun z : Input × List Nat => (width z.1,z.1,z.2,initial z.1)))

def work (x : Input) := 3*width x+7

-- Sketch: Exactly one allocated digit column and one indexed pass.
theorem cost_le (x : Input) : plan.cost x≤work x := by
  change width x+1+(1+(2*width x+3+1))≤_
  unfold work
  omega

instance : Growth work := by unfold work width; infer_instance

noncomputable def region : VerifiedRegion output := verified_bounded(plan,work,cost_le)

end Engine.Wide.Bits.Ripple
