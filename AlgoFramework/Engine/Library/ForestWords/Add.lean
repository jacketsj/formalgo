import Engine.FixedGridInteger
import Engine.Tabulate
import MachineKit.FunctionPlans
import MachineKit.WordDispatch

/-! Physical exact signed vector addition. A single indexed
tabulation reads the two same-grid source words and returns
their exact canonical signed sum. -/

namespace Engine.Library.ForestWords.Add
open Engine Engine.FixedGrid MachineKit.Control

abbrev Input := List Parts × List Parts

def entry (x : Input) (i : ℕ) := FixedGrid.add (Coordinates.read x.1 i) (Coordinates.read x.2 i)
def output (x : Input) := (List.range x.1.length).map (entry x)
def plan : Algorithm output :=
  (Algorithm.tabulateAction (fun x : Input => x.1.length) entry).congr (fun _ => rfl)

-- Sketch: One fixed local addition per actual old edge word.
theorem plan_cost (x : Input) : plan.cost x=3*x.1.length+5 := by
  change (x.1.length+1)+(2*x.1.length+3)+1=_
  omega

-- Sketch: Output preserves the first array's actual length.
theorem output_length (x : Input) : (output x).length=x.1.length := by simp [output]

-- Sketch: Read the corresponding indexed source callback.
theorem output_entry (x : Input) (i : ℕ) (hi : i < x.1.length) :
    Coordinates.read (output x) i=entry x i := by
  simp [Coordinates.read,output,List.getElem?_range hi]

theorem solves : plan.kernel.Solves (fun x y => y=output x) (fun x => 3*x.1.length+5) := by
  apply plan.correct.bound
  intro x
  rw [plan_cost]

build_word compiled from solves

end Engine.Library.ForestWords.Add
