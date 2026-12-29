import BlockFlow.MaxFlow.Pack.Plan
import BlockFlow.MaxFlow.Check.Retain
import Engine.Library.Compression.Size

/-!
# Retaining data across normalization and verification

The compact producer may use a positive flow on a unit replacement
loop. Retain the original graph so the final pass can erase this flow.
The output dictionary is the original inverse table of the packer.
-/

namespace BlockFlow.MaxFlow.Return

open Engine Engine.Library Check

/-- The original graph and padded inverse labels. -/
abbrev Context := Graph × List Nat

/-- Keep the original graph on the last projection of the packing scan. -/
def keep : Algorithm (fun g : Graph => ((Pack.pack g).1, g, (Pack.pack g).2)) :=
  let tab := Compression.plan Pack.len Pack.bound Pack.key
  let edges := Algorithm.fillRows (fun x : Pack.Source => Pack.count x.1) Pack.rewriteEdge
  (tab.thenDo edges).map fun z =>
    ((z.1.2.1.1, z.1.2.2.getD 0 0, z.1.2.2.getD 1 0, z.2), z.1.1, z.1.2.1.2)

def prepare (x : Claim) : Claim × Context :=
  let p := Pack.pack x.1
  ((p.1, x.2), x.1, p.2)

def preparePlan : Algorithm prepare :=
  (keep.first (Nat × List Nat)).map fun z => ((z.1.1, z.2), z.1.2)

/-- Keep the compact value and flow alongside the generated marks. -/
def inspect (x : Claim) : Nat × Candidate :=
  ((verify x).1, x.2.1, x.2.2, (verify x).2)

def inspectPlan : Algorithm inspect :=
  attachPlan.thenDo ((scanPlan.thenDo vertexPlan).map fun z =>
    (finish z.1.1 z.1.2 z.2, z.1.1.2))

-- Sketch: Changing the retained fields has the same projection cost.
theorem prepare_cost (x : Claim) : preparePlan.cost x = Pack.work x.1 + 1 :=
  congrArg (· + 1) (Pack.plan_cost x.1)

-- Sketch: Projection of the compact flow costs the same as the bit and marks.
theorem inspect_cost (x : Claim) : inspectPlan.cost x = verifyWork x :=
  verifyPlan_exact x

-- Sketch: Every compact slot was allocated from at most two endpoint
-- labels per edge and two terminals, even on malformed graph codes.
theorem inspect_bound (x : Claim) :
    inspectPlan.cost (prepare x).1 ≤ 32 * Pack.count x.1 + 48 := by
  rw [inspect_cost, verifyWork]
  have hn : (Pack.table x.1).1.1 ≤ 2 * Pack.count x.1 + 2 :=
    (Compression.compress_size Pack.len Pack.bound Pack.key x.1).1
  simp only [prepare, Pack.pack, List.length_map, List.length_range]
  omega

end BlockFlow.MaxFlow.Return
