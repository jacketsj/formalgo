import Engine.FixedGridTrimBatch
import Engine.FixedGridTrimIndexedPlan

/-! Compiled runtime group traversal over shared segmented member storage. -/

namespace Engine.FixedGridTrim.Batch

/-- One group uses the same immutable table and member offsets as the
caller, through an index-specific view. -/
def groupPlan : Algorithm (fun z : Input × Nat => chooseGroup z.1 z.2) :=
  (Indexed.choosePlan (fun z : Input × Nat => z.1.1)
    (fun z => z.1.2.2.1.getD z.2 0) (fun z => z.1.2.1)
    (fun z => count z.1 z.2) (fun z => read z.1 z.2)).congr (fun _ => rfl)

/-- Allocate the output once and fill an entry per group. -/
def batchPlan : Algorithm choose :=
  (Algorithm.tabulate (fun x : Input => x.2.2.1.length) chooseGroup groupPlan).congr
    (fun _ => rfl)

/-- The total number of member observations, counting each group's
clamped slice even on an arbitrary (possibly overlapping) offset table. -/
def visits (x : Input) : Nat :=
  ((List.range x.2.2.1.length).map (count x)).sum

/-- Work of the whole batch, including the allocation and the additional
midpoint test at zero. The machine theorem also charges input encoding. -/
def work (x : Input) : Nat :=
  (x.2.1 + 1) * (2 * visits x + 13 * x.2.2.1.length) + 11 * x.2.2.1.length + 5

theorem batchPlan_cost (x : Input) : batchPlan.cost x = work x := by
  change ((List.range x.2.2.1.length).map
    (fun i => ((x.2.1 + 1) * (2 * count x i + 13) + 5) + 5)).sum + x.2.2.1.length + 5 = _
  have hsum (js : List Nat) :
      (js.map (fun i => ((x.2.1 + 1) * (2 * count x i + 13) + 5) + 5)).sum =
        (x.2.1 + 1) * (2 * (js.map (count x)).sum + 13 * js.length) + 10 * js.length := by
    induction js with
    | nil => simp
    | cons j rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      ring
  rw [hsum, List.length_range, work, visits]
  ring

theorem solves : batchPlan.kernel.Solves Valid work :=
  (batchPlan.solves correct).bound (fun x => (batchPlan_cost x).le)

set_option maxHeartbeats 2000000 in
-- The three nested runtime traversals require a larger generated proof.
set_option maxRecDepth 4096 in
build_word compiled from solves

end Engine.FixedGridTrim.Batch
