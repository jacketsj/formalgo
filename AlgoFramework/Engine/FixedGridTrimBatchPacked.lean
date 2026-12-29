import Engine.FixedGridTrimBatchWord
import Engine.SegmentPackingBounds

/-! Compose the charged prefix scan with the shared-table batch. The input
contains row lengths in place of cumulative ends. The machine computes
the ends, then uses the verified batched trim on that storage. -/

namespace Engine.FixedGridTrim.Batch

/-- The length-table input has the same fields and layout as the end-table
input, with the final pair interpreted as lengths and flattened members. -/
def packInput (x : Input) : Input :=
  (x.1,x.2.1,x.2.2.1,x.2.2.2.1,Segments.pack x.2.2.2.2)

def preparePlan : Algorithm packInput :=
  ((((Segments.packPlan Nat).second (List FixedGridFraction.Row)).second
    (List Nat)).second Nat).second Nat

@[simp] theorem preparePlan_cost (x : Input) :
    preparePlan.cost x = x.2.2.2.2.1.length + 3 := Segments.packPlan_cost _

/-- Source equality and the robust output guarantee apply to the batch
with the computed offset table. -/
def PackedValid (x : Input) (rs : List Nat) : Prop := Valid (packInput x) rs

def packedPlan : Algorithm (fun x => choose (packInput x)) := preparePlan.thenDo batchPlan

/-- Including the prefix scan, the bound is linear in the number of
length words, payload words, and the load count times the depth. -/
def packedWork (x : Input) : Nat :=
  x.2.2.2.2.1.length + 3 +
    ((x.2.1 + 1) * (2 * x.2.2.2.2.2.length + 13 * x.2.2.1.length) + 11 * x.2.2.1.length + 5)

theorem packedPlan_cost_le (x : Input) : packedPlan.cost x ≤ packedWork x := by
  change preparePlan.cost x + batchPlan.cost (packInput x) ≤ _
  rw [preparePlan_cost, batchPlan_cost, packedWork]
  have hv : visits (packInput x) ≤ x.2.2.2.2.2.length := Segments.pack_visits_le _ _
  unfold work
  change _ + ((x.2.1 + 1) * (2 * visits (packInput x) + 13 * x.2.2.1.length) +
    11 * x.2.2.1.length + 5) ≤ _
  gcongr

theorem packedSolves : packedPlan.kernel.Solves PackedValid packedWork :=
  (packedPlan.solves (fun x => correct (packInput x))).bound packedPlan_cost_le

set_option maxHeartbeats 2000000 in
-- The composed prefix scan and three nested traversals require a larger generated proof.
set_option maxRecDepth 4096 in
build_word packedCompiled from packedSolves

end Engine.FixedGridTrim.Batch
