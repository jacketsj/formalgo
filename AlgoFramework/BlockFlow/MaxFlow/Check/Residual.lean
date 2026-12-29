import BlockFlow.MaxFlow.Check.Scan
import Engine.Library.IndexReach.Guard

/-!
# Compute a residual cut from just an integral flow candidate

The graph is a public directed edge table. Its first m residual
records are forward, the next m reverse. Both directions read the
same capacity and flow tables without materializing another graph.
The output retains the original request fields for verification.
-/

namespace BlockFlow.MaxFlow.Check

open Engine Engine.Library.IndexReach

/-- Graph, claimed value and candidate edge flows. -/
abbrev Claim := Graph × Nat × List Nat

def original (x : Claim) (i : Nat) : Nat :=
  if i < x.1.2.2.2.length then i else i - x.1.2.2.2.length

def record (x : Claim) (i : Nat) : Edge :=
  x.1.2.2.2.getD (original x i) (0, 0, 0)

/-- The capacity and flow comparisons are unsigned. Even a malformed
candidate has a total residual view and is checked afterwards. -/
def residual (x : Claim) : Network where
  n := x.1.1
  m := 2 * x.1.2.2.2.length
  source := x.1.2.1
  tail i := if i < x.1.2.2.2.length then (record x i).1 else (record x i).2.1
  dest i := if i < x.1.2.2.2.length then (record x i).2.1 else (record x i).1
  use i :=
    let f := x.2.2.getD (original x i) 0
    if i < x.1.2.2.2.length then decide (f < (record x i).2.2) else decide (0 < f)

/-- Add the mark vector, retaining the graph, value and flow tables. -/
def attach (x : Claim) : Request :=
  (x.1, x.2.1, x.2.2, (residual x).explore)


/-- Express both residual tests as direct word comparisons. -/
abbrev enabled (x : Claim) (i : Nat) : Prop :=
  (i < x.1.2.2.2.length ∧ x.2.2.getD (original x i) 0 < (record x i).2.2) ∨
  (x.1.2.2.2.length ≤ i ∧ 0 < x.2.2.getD (original x i) 0)

-- Sketch: Both presentations choose the same residual direction.
theorem enabled_iff (x : Claim) (i : Nat) :
    enabled x i ↔ (residual x).use i = true := by
  by_cases h : i < x.1.2.2.2.length
  · simp [enabled, residual, h, Nat.not_le.mpr h]
  · simp [enabled, residual, h, Nat.le_of_not_lt h]

def attachPlan : Algorithm attach :=
  (Network.guardedPlan residual enabled enabled_iff).map (fun z => (z.1.1, z.1.2.1, z.1.2.2, z.2))

-- Sketch: Substitute two directions per edge and add one projection.
theorem attachPlan_cost (x : Claim) :
    attachPlan.cost x = 5 * x.1.1 + 12 * x.1.2.2.2.length + 17 := by
  change (Network.guardedPlan residual enabled enabled_iff).cost x + 1 = _
  rw [Network.guardedPlan_cost]
  simp only [residual]
  omega

end BlockFlow.MaxFlow.Check
