import BlockFlow.Impl.Finite.OuterArithmetic
import Engine.Tabulate
import Engine.Coordinates
import MachineKit.FunctionPlans
import MachineKit.WordDispatch

/-! The actual outer primal quotient on an array of primitive
integer words. A shared finite grid and rational step are retained
while a single indexed pass reads each old coordinate and its
numbered solver update. -/

namespace BlockFlow.Impl.Finite.Outer.PrimalWords
open Engine Engine.FixedGrid BlockFlow.Impl.Settings MachineKit.Control

/-- The same scalar primal quotient without a proof-bearing
fraction record. All operations are total, including zero grid. -/
def move (N hn hd x : ℕ) (r : Parts) : ℕ :=
  let f := add (hd*N,0) (scale hn r)
  if f.2=0 ∧ 0<f.1 then x*f.1/(hd*N) else x

-- Sketch: The actual source's fraction projections are precisely
-- the two stored numerator and denominator words.
theorem move_eq (N : ℕ) (h : Fraction) (x : ℕ) (r : Parts) :
    move N h.num h.den x r = primalIndex N h x r := rfl

/-- Solver grid, step numerator/denominator, old primal array
and observed signed solver coordinates in their numbered order. -/
abbrev Input := (ℕ × ℕ × ℕ) × List ℕ × List Parts

/-- Read the two indexed source fields and apply the quotient. -/
def entry (x : Input) (i : ℕ) : ℕ :=
  move x.1.1 x.1.2.1 x.1.2.2 (Coordinates.read x.2.1 i) (Coordinates.read x.2.2 i)

/-- A single materialized array of updated primal coordinates. -/
def output (x : Input) : List ℕ :=
  (List.range x.2.1.length).map (entry x)

def plan : Algorithm output :=
  (Algorithm.tabulateAction (fun x : Input => x.2.1.length) entry).congr (fun _ => rfl)

-- Sketch: The indexed output allocates once and charges one
-- fixed-size local arithmetic callback per actual coordinate.
theorem plan_cost (x : Input) : plan.cost x = 3*x.2.1.length+5 := by
  change (x.2.1.length+1)+(2*x.2.1.length+3)+1=_
  omega

/-- The computed primitive list has exactly the old coordinate count. -/
-- Sketch: Every old coordinate index emits one word.
theorem output_length (x : Input) : (output x).length=x.2.1.length := by simp [output]

/-- The observed output entry is exactly the local primal quotient. -/
-- Sketch: The index range's ith entry is i.
theorem output_entry (x : Input) (i : ℕ) (hi : i<x.2.1.length) :
    (output x).getD i 0=entry x i := by
  simp [output,List.getD_eq_getElem?_getD,List.getElem?_range hi]

def work (x : Input) : ℕ := 3*x.2.1.length+5

-- Sketch: Specialize the checked source plan's exact output and bill.
theorem solves : plan.kernel.Solves (fun x y => y=output x) work := by
  apply plan.correct.bound
  intro x
  rw [plan_cost]
  exact le_rfl

instance : Growth work := by unfold work; infer_instance

build_word compiled from solves

end BlockFlow.Impl.Finite.Outer.PrimalWords
