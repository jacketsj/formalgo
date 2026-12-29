import Engine.Wide.BitsRippleExact
import MachineKit.VerifiedMoving

/-! Addition, subtraction and ordering share the checked ripple
carry region. The comparison result has the original operand
width, with the answer in its first cell and zero padding. -/
namespace Engine.Wide.Bits
open Engine MachineKit.Control

abbrev Pair := List Nat × List Nat

def addCarry (x : Pair) := Ripple.output (0,x)
def subCarry (x : Pair) := Ripple.output (1,x)

noncomputable def addCarryRegion : VerifiedRegion addCarry :=
  (verified_action(fun x : Pair => (0,x))).thenDo Ripple.region
noncomputable def subCarryRegion : VerifiedRegion subCarry :=
  (verified_action(fun x : Pair => (1,x))).thenDo Ripple.region

def add (x : Pair) := (addCarry x).1
def sub (x : Pair) := (subCarry x).1

noncomputable def addRegion : VerifiedRegion add :=
  addCarryRegion.thenDo (verified_action(fun z : Ripple.State => z.1))
noncomputable def subRegion : VerifiedRegion sub :=
  subCarryRegion.thenDo (verified_action(fun z : Ripple.State => z.1))

def flagCell (z : Ripple.State) (i : Nat) := if i=0 then 1-z.2 else 0
def flagOutput (z : Ripple.State) := (List.range z.1.length).map (flagCell z)
def flagPlan : Algorithm flagOutput := Algorithm.tabulateAction (fun z : Ripple.State => z.1.length) flagCell
def flagWork (z : Ripple.State) := 3*z.1.length+5

-- Sketch: Allocate and fill exactly one width-preserving flag column.
theorem flagCost (z : Ripple.State) : flagPlan.cost z≤flagWork z := by
  change z.1.length+1+(2*z.1.length+3)+1≤_
  unfold flagWork
  omega

instance : Growth flagWork := by unfold flagWork; infer_instance
noncomputable def flagRegion : VerifiedRegion flagOutput := verified_bounded(flagPlan,flagWork,flagCost)

def less (x : Pair) := flagOutput (subCarry x)
noncomputable def lessRegion : VerifiedRegion less := subCarryRegion.thenDo flagRegion

-- Sketch: The two ordinary arithmetic projections share the
-- linear ripple charge plus constant preparation and return.
theorem addCost (x : Pair) : addRegion.plan.cost x≤3*x.1.length+9 := by
  change 1+(3*x.1.length+7)+1≤_
  omega

theorem subCost (x : Pair) : subRegion.plan.cost x≤3*x.1.length+9 := by
  change 1+(3*x.1.length+7)+1≤_
  omega

end Engine.Wide.Bits
