import BlockFlow.MaxFlow.Return.Keep

/-!
# Recover a verified pair in the original labels

Inputs are the original graph and a proposed value and flow array
for its compact positive instance. Verification computes its own cut.
A final unconditional edge traversal erases every replacement loop.
The bit alone controls whether the returned fields are certified.
-/

namespace BlockFlow.MaxFlow.Return

open Engine Check

abbrev Stage := (Nat × Candidate) × Context

/-- Bit, value, original edge flows, dense cut marks and inverse labels. -/
abbrev Output := Nat × Nat × List Nat × List Nat × List Nat

def restore (z : Stage) (i : Nat) :=
  if (Pack.edge z.2.1 i).2.2 = 0 then 0 else z.1.2.2.1.getD i 0

def close (z : Stage) : Output :=
  (z.1.1, z.1.2.1, (List.range (Pack.count z.2.1)).map (restore z), z.1.2.2.2, z.2.2)

def closePlan : Algorithm close :=
  (Algorithm.fillRows (fun z : Stage => Pack.count z.2.1) restore).map fun y =>
    (y.1.1.1, y.1.1.2.1, y.2, y.1.1.2.2.2, y.1.2.2)

/-- Normalize, verify the compact proposal, unpack. -/
def run (x : Claim) : Output := close (inspect (prepare x).1, (prepare x).2)

def plan : Algorithm run :=
  (preparePlan.thenDo (inspectPlan.first Context)).thenDo closePlan

def work (x : Claim) : Nat := Pack.work x.1 + 35 * Pack.count x.1 + 54

-- Sketch: A single allocation followed by a traversal and projection.
theorem close_cost (z : Stage) :
    closePlan.cost z = 3 * Pack.count z.2.1 + 5 := by
  change Pack.count z.2.1 + 1 + (2 * Pack.count z.2.1 + 3) + 1 = _
  omega

-- Sketch: The plan uses the actual number of submitted words only
-- through the input encoding. Every loop length is public.
theorem plan_bound (x : Claim) : plan.cost x ≤ work x := by
  change preparePlan.cost x + inspectPlan.cost (prepare x).1 +
    closePlan.cost (inspect (prepare x).1, (prepare x).2) ≤ _
  rw [prepare_cost, close_cost, work]
  change Pack.work x.1 + 1 + inspectPlan.cost (prepare x).1 + (3 * Pack.count x.1 + 5) ≤ _
  have := inspect_bound x
  omega

end BlockFlow.MaxFlow.Return
