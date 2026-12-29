import Engine.FixedGridTrimApplyWord
import Engine.FixedGridTrimBatchPacked

/-! Compose the length-table preparation, robust grid trim, and per-edge
flow update in one word program. The shared table remains available for
the application pass. The result contains both finite multipliers and
updated flow numerators, in their original group and edge orders. -/

namespace Engine.FixedGridTrim.Complete

abbrev Input := Batch.Input × List Nat
abbrev Output := List Nat × List Nat
abbrev Static := Nat × List FixedGridFraction.Row × List Nat

/-- Only the scale, original edge table and edge-to-group indices are
needed after the batch has selected its multipliers. -/
def context (x : Input) : Static := (x.1.1,x.1.2.2.2.1,x.2)

def applyInput (c : Static) (ls : List Nat) : Apply.Input := (c.1,c.2.1,c.2.2,ls)

def trim (x : Input) : Output :=
  let ls := Batch.choose (Batch.packInput x.1)
  (ls, Apply.update (applyInput (context x) ls))

def Valid (x : Input) (out : Output) : Prop :=
  Batch.PackedValid x.1 out.1 ∧ Apply.Valid (applyInput (context x) out.1) out.2

theorem correct (x : Input) : Valid x (trim x) :=
  ⟨Batch.correct (Batch.packInput x.1), Apply.correct _⟩

/-- Retain the immutable application fields during the batch trim. -/
def trimPlan : Algorithm (fun x : Input => (Batch.choose (Batch.packInput x.1),context x)) :=
  ((Batch.packedPlan.first Static).prepare (fun x : Input => (x.1,context x))).congr (fun _ => rfl)

/-- The multiplier list remains read-only while the output flow array is
allocated and filled by the application pass. -/
def applyPlan : Algorithm (fun x : List Nat × Static => (x.1,Apply.update (applyInput x.2 x.1))) :=
  (Apply.plan.second (List Nat)).prepare (fun x : List Nat × Static => (x.1, applyInput x.2 x.1))

def plan : Algorithm trim := (trimPlan.thenDo applyPlan).congr (fun _ => rfl)

/-- The additional application pass charges a linear number of edge
updates over the shared table. -/
def work (x : Input) : Nat := Batch.packedWork x.1 + 3 * x.1.2.2.2.1.length + 7

theorem plan_cost_le (x : Input) : plan.cost x ≤ work x := by
  change 1 + Batch.packedPlan.cost x.1 +
    (1 + Apply.plan.cost (applyInput (context x) (Batch.choose (Batch.packInput x.1)))) ≤ _
  rw [Apply.plan_cost]
  have h := Batch.packedPlan_cost_le x.1
  change 1 + Batch.packedPlan.cost x.1 + (1 + (3 * x.1.2.2.2.1.length + 5)) ≤ _
  unfold work
  omega

theorem solves : plan.kernel.Solves Valid work := (plan.solves correct).bound plan_cost_le

set_option maxHeartbeats 3000000 in
-- The generated proof checks the composed scan, batch and per-edge output traversal.
set_option maxRecDepth 8192 in
build_word compiled from solves

end Engine.FixedGridTrim.Complete
