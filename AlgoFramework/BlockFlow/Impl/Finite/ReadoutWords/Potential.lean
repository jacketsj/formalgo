import Engine.Library.FlatRuns.SignedSums
import Engine.Library.FlatRuns.Correct

/-! Physical sparse potential aggregation. The actual member
query table contains each (cut,vertex) pair once. Each supplied
entry reads that cut's signed coefficient and adds it to the
corresponding vertex potential. No transposed dense matrix
or per-vertex scan of all cuts occurs. -/

namespace BlockFlow.Impl.Finite.Outer.PotentialWords
open Engine Engine.FixedGrid Engine.Library.FlatRuns MachineKit.Control

/-- Vertex count, distinct member pairs in cut/vertex order,
and retained signed cut coefficients. -/
abbrev Input := ℕ × List (ℕ × ℕ) × List Parts

def records (x : Input) : List (ℕ × Parts) :=
  x.2.1.map fun q => (q.2,Coordinates.read x.2.2 q.1)

def output (x : Input) := SignedSums.output (x.1,records x)

/-- Fill one weighted record for each actual member query. -/
def recordPlan : Algorithm (fun x : Input => (x.1,records x)) :=
  (Algorithm.fillRows (fun x : Input => x.2.1.length)
    (fun x i =>
      let q := Coordinates.read x.2.1 i
      (q.2,Coordinates.read x.2.2 q.1))).map (fun z => (z.1.1,z.2)) |>.congr
      (fun x => by
        congr 1
        change (List.range x.2.1.length).map ((fun q : ℕ × ℕ =>
          (q.2,Coordinates.read x.2.2 q.1)) ∘ Coordinates.read x.2.1)=_
        rw [←List.map_map,read_range]
        rfl)

def plan : Algorithm output := recordPlan.thenDo SignedSums.plan

-- Sketch: The actual query packing and sparse scatter visit every
-- supplied record once and initialize precisely the vertex array.
theorem plan_cost (x : Input) : plan.cost x=4*x.2.1.length+x.1+9 := by
  change (x.2.1.length+1+(2*x.2.1.length+3)+1)+
    SignedSums.plan.cost (x.1,records x)=_
  rw [SignedSums.plan_cost]
  simp only [records,List.length_map]
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x)
    (fun x => 4*x.2.1.length+x.1+9) := by
  apply plan.correct.bound
  intro x
  rw [plan_cost]

build_word compiled from solves

end BlockFlow.Impl.Finite.Outer.PotentialWords
