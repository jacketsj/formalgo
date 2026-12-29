import BlockFlow.MaxFlow.Seed.Data
import Engine.PlanAllocation

/-!
# Execution plan for the threshold seed

Two zero arrays, an incidence scan, a star scan, one indexed
output allocation and one objective scan. All counts are computed
from the input graph, including on malformed endpoint words.
-/

namespace BlockFlow.MaxFlow.Seed

open Engine Engine.Library

def scanPlan : Algorithm (fun x => (x, scan x)) :=
  let alloc := (Algorithm.appendRowsNat (fun x : Raw => x.1.1) (fun _ => 0)).thenDo
    (Algorithm.appendRowsNat (fun z : Raw × List Nat => z.1.1.1) (fun _ => 0))
  alloc.thenDo ((Algorithm.rangeFoldKeeping update).prepare
    (fun z : (Raw × List Nat) × List Nat =>
      (Pack.count z.1.1.1, z.1.1, z.1.2, z.2, 0)))

def prepPlan : Algorithm prepare :=
  scanPlan.thenDo ((Algorithm.rangeFoldKeeping addStar).prepare
    (fun s : Scanned => (s.1.1.1, s, 0)))

def tablePlan : Algorithm table := (Algorithm.fillRows len row).map Prod.snd

def plan : Algorithm output :=
  (prepPlan.thenDo tablePlan).thenDo ((Algorithm.rangeFoldKeeping addCost).prepare
    (fun rs : List Row => (rs.length, rs, 0)))

/-- Linear in the observed dimensions of the already compact graph. -/
def work (x : Raw) := 14 * x.1.1 + 7 * Pack.count x.1 + 32

-- Sketch: Two allocations and two scans precede the edge table.
theorem prep_cost (x : Raw) :
    prepPlan.cost x = 4 * x.1.1 + 2 * Pack.count x.1 + 12 := by
  change x.1.1 + 1 + (x.1.1 + 1) + (1 + (2 * Pack.count x.1 + 3 + 1)) +
    (1 + (2 * x.1.1 + 3 + 1)) = _
  omega

-- Sketch: Each output edge costs three units to fill and two to
-- scan again. The table has the reduced edge count by construction.
theorem plan_cost (x : Raw) : plan.cost x = work x := by
  let z := prepare x
  change prepPlan.cost x + (len z + 1 + (2 * len z + 3) + 1) +
    (1 + (2 * (table z).length + 3 + 1)) = _
  rw [prep_cost]
  simp only [table, List.length_map, List.length_range, z, len, prepare, work]
  omega

-- Sketch: The machine specification retains every produced word.
theorem solves : plan.kernel.Solves (fun x y => output x = y) work := by
  exact (plan.solves fun _ => rfl).bound fun x => (plan_cost x).le

end BlockFlow.MaxFlow.Seed
