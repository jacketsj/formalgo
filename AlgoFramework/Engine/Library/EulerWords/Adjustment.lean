import Engine.FixedGridInteger
import Engine.IterationPlan
import Engine.Tabulate
import MachineKit.FunctionPlans
import MachineKit.WordDispatch

/-! Physical signed-cost selection and halving for Euler rounding.
The orientation table has zero for an unused edge, one for the
forward direction, and two for its reverse. Each signed cost
term and each rounded numerator uses a fixed indexed callback. -/

namespace Engine.Library.EulerWords.Adjustment
open Engine Engine.FixedGrid MachineKit.Control

abbrev CostInput := List ℕ × List Parts
abbrev HalfInput := List Parts × List ℕ × ℕ

/-- Same-grid signed term at an actual orientation mark. -/
def term (x : CostInput) (i : ℕ) : Parts :=
  let c := Coordinates.read x.2 i
  let mark := Coordinates.read x.1 i
  if mark=1 then c else if mark=2 then FixedGrid.negate c else (0,0)

def sumStep (x : CostInput) (a : Parts) (i : ℕ) : Parts := FixedGrid.add a (term x i)

def total (x : CostInput) : Parts := (List.range x.1.length).foldl (sumStep x) (0,0)

def costVisit : Algorithm (fun z : CostInput × Parts × ℕ => sumStep z.1 z.2.1 z.2.2) :=
  Algorithm.act (fun z : CostInput × Parts × ℕ => sumStep z.1 z.2.1 z.2.2)

/-- Retain the original orientation and cost arrays with the
one exact accumulated signed cost. -/
def costPlan : Algorithm (fun x : CostInput => (x,total x)) :=
  (Algorithm.rangeCalls (fun x : CostInput => x.1.length) sumStep costVisit).prepare
    (fun x : CostInput => (x,(0,0)))

-- Sketch: One local signed addition and three loop control
-- events per actual mark plus the initial accumulator frame.
theorem costPlan_cost (x : CostInput) : costPlan.cost x≤4*x.1.length+4 := by
  have h := Algorithm.rangeCalls_cost_le (fun x : CostInput => x.1.length) sumStep costVisit
    (fun _ _ => 1) (fun _ => by rfl) (x,(0,0))
  simp only [List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul,Nat.cast_id] at h
  change (Algorithm.rangeCalls (fun x : CostInput => x.1.length) sumStep costVisit).cost
    (x,(0,0))≤x.1.length*4+3 at h
  change 1+(Algorithm.rangeCalls (fun x : CostInput => x.1.length) sumStep costVisit).cost
    (x,(0,0))≤_
  omega

theorem costSolves : costPlan.kernel.Solves (fun x y => y=(x,total x))
    (fun x => 4*x.1.length+4) := costPlan.correct.bound costPlan_cost

build_word costCompiled from costSolves

/-- Reversal flag is one exactly when the signed cost is positive. -/
def flipWord (s : Parts) : ℕ := if s.2 < s.1 then 1 else 0

/-- One adjustment and exact integer floor division by two.
Valid odd-edge orientations make the adjusted word even. -/
def halfEntry (x : HalfInput) (i : ℕ) : Parts :=
  let q := Coordinates.read x.1 i
  let a := Coordinates.read x.2.1 i
  let b := x.2.2
  let y := if a=0 then q else
    if (a=1 ∧ b=0) ∨ (a=2 ∧ b=1) then FixedGrid.add q (1,0) else FixedGrid.sub q (1,0)
  floorParts y 2

def halfOutput (x : HalfInput) : List Parts := (List.range x.1.length).map (halfEntry x)
def halfPlan : Algorithm halfOutput :=
  (Algorithm.tabulateAction (fun x : HalfInput => x.1.length) halfEntry).congr (fun _ => rfl)

-- Sketch: One fixed-size adjustment/quotient callback per
-- actual input numerator cell.
theorem halfPlan_cost (x : HalfInput) : halfPlan.cost x=3*x.1.length+5 := by
  change (x.1.length+1)+(2*x.1.length+3)+1=_
  omega

-- Sketch: Output preserves the actual numerator array length.
theorem halfOutput_length (x : HalfInput) : (halfOutput x).length=x.1.length := by simp [halfOutput]

-- Sketch: Read the same actual indexed adjustment callback.
theorem halfOutput_entry (x : HalfInput) (i : ℕ) (hi : i < x.1.length) :
    Coordinates.read (halfOutput x) i=halfEntry x i := by
  simp [Coordinates.read,halfOutput,List.getElem?_range hi]

theorem halfSolves : halfPlan.kernel.Solves (fun x y => y=halfOutput x)
    (fun x => 3*x.1.length+5) := by
  apply halfPlan.correct.bound
  intro x
  rw [halfPlan_cost]

set_option maxHeartbeats 2000000 in
build_word halfCompiled from halfSolves

end Engine.Library.EulerWords.Adjustment
