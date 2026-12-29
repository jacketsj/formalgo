import BlockFlow.MaxFlow.Check.Scan
import Engine.RetainedFold
import Engine.PlanAllocation

/-!
# Execution plan for integral flow verification

Two charged zero allocations precede the edge scan. The vertex
scan retains the final totals so the last action checks the
terminals and cut value without another traversal.
-/

open Engine
namespace BlockFlow.MaxFlow.Check

/-- Allocate the two tables independently and process the edge list. -/
def scanPlan : Algorithm (fun x => (x, scan x)) :=
  let alloc := (Algorithm.appendRowsNat (fun x : Request => x.2.2.2.length) (fun _ => 0)).thenDo
    (Algorithm.appendRowsNat (fun z : Request × List Nat => z.1.2.2.2.length) (fun _ => 0))
  alloc.thenDo ((Algorithm.rangeFoldKeeping step).prepare
    (fun z : (Request × List Nat) × List Nat =>
      (z.1.1.1.2.2.2.length, z.1.1, z.1.2, z.2, 0, 0)))

/-- Count violations, leaving the computed statistics intact. -/
def vertexPlan : Algorithm (fun x : Request × Stats => (x, violations x.1 x.2)) :=
  (Algorithm.rangeFoldKeeping (fun z : Request × Stats => vertex (z.1.1, z.2))).prepare
    (fun x : Request × Stats => (x.1.2.2.2.length, x, 0))

/-- No copies of the graph or the completed statistics are required. -/
def plan : Algorithm check :=
  (scanPlan.thenDo vertexPlan).map (fun z => finish z.1.1 z.1.2 z.2)

/-- Price by observed list lengths, even on malformed certificates. -/
def work (x : Request) := 2 * x.1.2.2.2.length + 4 * x.2.2.2.length + 13

-- Sketch: Sum both allocation fees, two bounded range traversals and
-- the final comparison. Use only runtime lengths in the formula.
theorem plan_cost (x : Request) : plan.cost x = work x := by
  change (x.2.2.2.length + 1 + (x.2.2.2.length + 1) + (1 + (2 * x.1.2.2.2.length + 3 + 1))) +
    (1 + (2 * x.2.2.2.length + 3 + 1)) + 1 = _
  unfold work
  omega

end BlockFlow.MaxFlow.Check
