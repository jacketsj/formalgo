import BlockFlow.MaxFlow.Check.Residual
import BlockFlow.MaxFlow.Check.Plan
import Engine.Library.IndexReach.Size

/-!
# Residual traversal followed by independent certificate verification

Keep the generated marks with the acceptance bit. Both phases use
the same public graph and the same untrusted candidate flow.
-/

namespace BlockFlow.MaxFlow.Check
open Engine

/-- Verify the pair, keeping the mark array as part of the output. -/
def retain : Algorithm (fun x => (check x, x.2.2.2)) :=
  (scanPlan.thenDo vertexPlan).map fun z =>
    (finish z.1.1 z.1.2 z.2, z.1.1.2.2.2)

/-- The bit and source-side marks. -/
def verify (x : Claim) : Nat × List Nat :=
  let y := attach x
  (check y, y.2.2.2)

def verifyPlan : Algorithm verify := attachPlan.thenDo retain

-- Sketch: The last projection uses the existing certificate tables.
theorem retain_cost (x : Request) : retain.cost x = work x := plan_cost x

-- Sketch: The second scan uses the actual number of produced marks.
theorem verifyPlan_cost (x : Claim) :
    verifyPlan.cost x = 5 * x.1.1 + 12 * x.1.2.2.2.length + 17 + work (attach x) := by
  change attachPlan.cost x + retain.cost (attach x) = _
  rw [attachPlan_cost, retain_cost]

/-- Linear price using only public dimensions on every request. -/
def verifyWork (x : Claim) : Nat :=
  9 * x.1.1 + 14 * x.1.2.2.2.length + 30

-- Sketch: On every input the mark length is the public vertex count.
theorem verifyPlan_exact (x : Claim) : verifyPlan.cost x = verifyWork x := by
  rw [verifyPlan_cost, work, verifyWork]
  simp only [attach, Engine.Library.IndexReach.Network.explore_length]
  simp only [residual]
  omega

end BlockFlow.MaxFlow.Check
