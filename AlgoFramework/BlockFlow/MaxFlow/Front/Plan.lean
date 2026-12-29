import BlockFlow.MaxFlow.Pack.Plan
import Engine.RetainedFold
import Engine.Library.BitLength

/-!
# A compiled front end for the numerical driver

Compress vertex labels and replace zero capacities. Retain the
inverse dictionary and compact graph. One new edge scan accumulates
the capacity sum and peak. Two guarded logarithm loops supply the
search and IPM counts without a supplied bit length.
-/

namespace BlockFlow.MaxFlow.Front

open Engine Engine.Library Check

abbrev Totals := Nat × Nat

def update (g : Graph) (t : Totals) (i : Nat) : Totals :=
  let c := (Pack.edge g i).2.2
  (t.1 + c, max t.2 c)

def totals (g : Graph) := (List.range (Pack.count g)).foldl (update g) (0, 0)

def totalPlan : Algorithm (fun g => (g, totals g)) :=
  (Algorithm.rangeFoldKeeping update).prepare fun g => (Pack.count g, g, 0, 0)

/-- Decision scale before taking its ceiling logarithm. -/
def scale (g : Graph) (peak : Nat) :=
  let s := g.1 + Pack.count g + 2
  16 * (s * s * s) * (peak + 2)

/-- Capacity sum, peak, search fuel, scale bits, three stage limits
and precision in bits for the exit grid. -/
abbrev Header := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

def fields (t : Totals) (logs : Nat × Nat) : Header :=
  let bits := logs.2 + 1
  (t.1, t.2, if t.1 = 0 then 1 else logs.1 + 2, bits,
    8 * bits, 12 * bits, 169 * bits, 100 * bits)

def logPair : Algorithm (fun x : Nat × Nat => (x.1.log2, x.2.log2)) :=
  (log2.first Nat).thenDo (log2.second Nat)

def header (g : Graph) :=
  fields (totals g) ((totals g).1.log2, (scale g (totals g).2 - 1).log2)

def summaryPlan : Algorithm (fun g => (g, header g)) :=
  (totalPlan.thenDo ((logPair.second (Graph × Totals)).prepare
    (fun x : Graph × Totals => (x, x.2.1, scale x.1 x.2.2 - 1)))).map
    (fun z => (z.1.1, fields z.1.2 z.2))

abbrev Output := Pack.Output × Header

/-- Retain a single compact graph and its inverse label table. -/
def run (g : Graph) : Output :=
  let p := Pack.pack g
  (p, header p.1)

def plan : Algorithm run :=
  (Pack.plan.thenDo (summaryPlan.first (List Nat))).map fun z => ((z.1.1, z.2), z.1.2)

def extra (g : Graph) :=
  2 * Pack.count g + 2 * (totals g).1.log2 + 2 * (scale g (totals g).2 - 1).log2 + 14

def work (g : Graph) := Pack.work g + extra (Pack.pack g).1

-- Sketch: The two logarithm plans charge their actual iteration
-- counts. Add a single retained fold and the final rearrangement.
theorem summary_cost (g : Graph) : summaryPlan.cost g + 1 = extra g := by
  change 1 + (2 * Pack.count g + 3 + 1) +
    (1 + (2 * (totals g).1.log2 + 3 + (2 * (scale g (totals g).2 - 1).log2 + 3))) + 1 + 1 = _
  unfold extra
  omega

-- Sketch: The preparation runs on the graph produced by packing.
theorem plan_cost (g : Graph) : plan.cost g = work g := by
  change Pack.plan.cost g + summaryPlan.cost (Pack.pack g).1 + 1 = _
  rw [Pack.plan_cost, Nat.add_assoc, summary_cost, work]

end BlockFlow.MaxFlow.Front
