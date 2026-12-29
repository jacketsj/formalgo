import Engine.FixedGridTrimLowerWord
import Engine.FixedGridTrimCompleteWord

/-! Complete conservative rounded trim, including downward rounding of
the retained slack and load words. The extra slack list is the only new
input data. The output contains the multipliers and all three coordinate
arrays in their original orders. -/

namespace Engine.FixedGridTrim.LowerComplete

abbrev Input := Complete.Input × List Nat
abbrev Output := List Nat × List Nat × List Nat × List Nat
abbrev Static := Complete.Static × List Nat × List Nat

def context (x : Input) : Static := (Complete.context x.1,x.2,x.1.1.2.2.1)

def applyInput (x : List Nat × Static) : Apply.Input := Complete.applyInput x.2.1 x.1

def trim (x : Input) : Output :=
  let ls := Batch.choose (Batch.packInput x.1.1)
  let c := context x
  (ls, Apply.lowerUpdate (applyInput (ls,c)), c.2.1.map FixedGrid.lower,
    c.2.2.map FixedGrid.lower)

def Valid (x : Input) (out : Output) : Prop :=
  Batch.PackedValid x.1.1 out.1 ∧ Apply.LowerValid (applyInput (out.1,context x)) out.2.1 ∧
    out.2.2.1 = x.2.map FixedGrid.lower ∧ out.2.2.2 = x.1.1.2.2.1.map FixedGrid.lower

theorem correct (x : Input) : Valid x (trim x) :=
  ⟨Batch.correct (Batch.packInput x.1.1), Apply.lowerCorrect _, rfl,rfl⟩

/-- Preserve the point fields needed by the subsequent application pass. -/
def trimPlan : Algorithm (fun x : Input => (Batch.choose (Batch.packInput x.1.1),context x)) :=
  ((Batch.packedPlan.first Static).prepare (fun x : Input => (x.1.1,context x))).congr
    (fun _ => rfl)

/-- The flow pass updates each edge, with the other arrays retained. -/
def flowPlan : Algorithm (fun x : List Nat × Static =>
    ((x.1, Apply.lowerUpdate (applyInput x)), x.2.2.1, x.2.2.2)) :=
  ((Apply.lowerPlan.first (List Nat × List Nat × List Nat)).prepare
    (fun x : List Nat × Static => (applyInput x,x.1,x.2.2.1,x.2.2.2))).map
      (fun y => ((y.2.1,y.1),y.2.2.1,y.2.2.2))

/-- The slack and load arrays each require just a linear scan. -/
def lowerListsPlan : Algorithm (fun x : List Nat × List Nat =>
    (x.1.map FixedGrid.lower,x.2.map FixedGrid.lower)) :=
  ((Algorithm.listMap FixedGrid.lower).first (List Nat)).thenDo
    ((Algorithm.listMap FixedGrid.lower).second (List Nat))

@[simp] theorem lowerListsPlan_cost (x : List Nat × List Nat) :
    lowerListsPlan.cost x = x.1.length + x.2.length + 6 := by
  change (1 + (x.1.length + 1) + 1) + (1 + (x.2.length + 1) + 1) = _
  omega

/-- Finish the point update while retaining the multipliers in the first
output array. -/
def plan : Algorithm trim :=
  (((trimPlan.thenDo flowPlan).thenDo (lowerListsPlan.second (List Nat × List Nat))).map
    (fun x => (x.1.1,x.1.2,x.2.1,x.2.2))).congr (fun _ => rfl)

/-- Additional passes over the original edge table and retained slack/load
words. The leading bisection work remains the same. -/
def work (x : Input) : Nat := Batch.packedWork x.1.1 +
  3 * x.1.1.2.2.2.1.length + x.2.length + x.1.1.2.2.1.length + 15

theorem plan_cost_le (x : Input) : plan.cost x ≤ work x := by
  change 1 + Batch.packedPlan.cost x.1.1 +
    (1 + Apply.lowerPlan.cost (applyInput (Batch.choose (Batch.packInput x.1.1),context x)) + 1) +
    lowerListsPlan.cost (x.2,x.1.1.2.2.1) + 1 ≤ _
  rw [Apply.lowerPlan_cost, lowerListsPlan_cost]
  have h := Batch.packedPlan_cost_le x.1.1
  change 1 + Batch.packedPlan.cost x.1.1 + (1 + (3 * x.1.1.2.2.2.1.length + 5) + 1) +
    (x.2.length + x.1.1.2.2.1.length + 6) + 1 ≤ _
  unfold work
  omega

theorem solves : plan.kernel.Solves Valid work := (plan.solves correct).bound plan_cost_le

set_option maxHeartbeats 4000000 in
-- The composed proof includes the batch search and three output-array traversals.
set_option maxRecDepth 8192 in
build_word compiled from solves

end Engine.FixedGridTrim.LowerComplete
