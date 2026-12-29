import Engine.FixedGrid
import Engine.Tabulate
import Engine.Coordinates
import MachineKit.FunctionPlans
import MachineKit.WordDispatch

/-! Complete local persistent price addition after sparse
potential aggregation. The three price families share exactly
one flat output array. Each callback performs only the original
balance, capacity-difference, or load addition. -/

namespace BlockFlow.Impl.Finite.Outer.FinishPrices
open Engine Engine.FixedGrid MachineKit.Control

/-- Vertex and edge counts, actual head indices, old signed
price words in row order, split potentials and load increments. -/
abbrev Input := (ℕ × ℕ) × List ℕ × List Parts × List Parts × List Parts

def entry (x : Input) (i : ℕ) : Parts :=
  let old := Coordinates.read x.2.2.1 i
  let n := x.1.1
  let m := x.1.2
  let z := x.2.2.2.1
  if i<n then FixedGrid.add old (Coordinates.read z i)
  else if i<n+m then
    let e := i-n
    FixedGrid.add old (FixedGrid.sub (Coordinates.read z (n+e))
      (Coordinates.read z (Coordinates.read x.2.1 e)))
  else FixedGrid.add old (Coordinates.read x.2.2.2.2 (i-(n+m)))

def output (x : Input) : List Parts :=
  (List.range x.2.2.1.length).map (entry x)

def plan : Algorithm output :=
  (Algorithm.tabulateAction (fun x : Input => x.2.2.1.length) entry).congr (fun _ => rfl)

-- Sketch: One fixed-size addition callback per actual old price word.
theorem plan_cost (x : Input) : plan.cost x=3*x.2.2.1.length+5 := by
  change (x.2.2.1.length+1)+(2*x.2.2.1.length+3)+1=_
  omega

-- Sketch: The final output preserves the old price array's length.
theorem output_length (x : Input) : (output x).length=x.2.2.1.length := by simp [output]

-- Sketch: Read the corresponding indexed callback result.
theorem output_entry (x : Input) (i : ℕ) (hi : i<x.2.2.1.length) :
    (output x).getD i (0,0)=entry x i := by
  simp [output,List.getD_eq_getElem?_getD,List.getElem?_range hi]

theorem solves : plan.kernel.Solves (fun x y => y=output x)
    (fun x => 3*x.2.2.1.length+5) := by
  apply plan.correct.bound
  intro x
  rw [plan_cost]

build_word compiled from solves

end BlockFlow.Impl.Finite.Outer.FinishPrices
