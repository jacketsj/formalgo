import BlockFlow.Impl.Finite.OuterArithmetic
import Engine.Tabulate
import Engine.Coordinates
import MachineKit.FunctionPlans
import MachineKit.WordDispatch

/-! Shared integer price quotient on flat sparse-cut or load
denominator arrays. Each callback reads one observed price
coordinate and one natural boundary weight and emits its
canonical signed increment by the same exact quotient. -/

namespace BlockFlow.Impl.Finite.Outer.PriceWords
open Engine Engine.FixedGrid BlockFlow.Impl.Settings MachineKit.Control

/-- Same signed price quotient with only primitive rational
numerator and denominator words. -/
def move (S N an ad : ℕ) (v : Parts) (w : ℕ) : Parts :=
  ofRatio S (scale (an*S) v) (ad*N*w)

-- Sketch: The source's exact fraction fields supply the
-- same two raw numerator/denominator words.
theorem move_eq (S N : ℕ) (ah : Fraction) (v : Parts) (w : ℕ) :
    move S N ah.num ah.den v w = priceIndex S N ah v w := rfl

/-- Outer and solver grids, conditioning factor, first solver
column index, weight words and observed signed coordinates.
The last offset permits the same batch for cut and load prices. -/
abbrev Input := (ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ × List Parts

def entry (x : Input) (i : ℕ) : Parts :=
  move x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1
    (Coordinates.read x.2.2 (x.1.2.2.2.2+i)) (Coordinates.read x.2.1 i)

/-- Emit one increment per supplied denominator word. -/
def output (x : Input) : List Parts :=
  (List.range x.2.1.length).map (entry x)

def plan : Algorithm output :=
  (Algorithm.tabulateAction (fun x : Input => x.2.1.length) entry).congr (fun _ => rfl)

-- Sketch: One indexed traversal with a fixed-size arithmetic
-- callback and one allocation for all output records.
theorem plan_cost (x : Input) : plan.cost x = 3*x.2.1.length+5 := by
  change (x.2.1.length+1)+(2*x.2.1.length+3)+1=_
  omega

-- Sketch: The one-pass array has one entry per boundary weight.
theorem output_length (x : Input) : (output x).length=x.2.1.length := by simp [output]

-- Sketch: Read the corresponding local quotient in the range.
theorem output_entry (x : Input) (i : ℕ) (hi : i<x.2.1.length) :
    (output x).getD i (0,0)=entry x i := by
  simp [output,List.getD_eq_getElem?_getD,List.getElem?_range hi]

def work (x : Input) : ℕ := 3*x.2.1.length+5

-- Sketch: Specialize the exact source plan and its computed bill.
theorem solves : plan.kernel.Solves (fun x y => y=output x) work := by
  apply plan.correct.bound
  intro x
  rw [plan_cost]
  exact le_rfl

instance : Growth work := by unfold work; infer_instance

build_word compiled from solves

end BlockFlow.Impl.Finite.Outer.PriceWords
