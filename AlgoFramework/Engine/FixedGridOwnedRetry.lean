import Engine.FixedGridFlagRetry
import Engine.FixedGridRetryClone
import Engine.FlagRetryOwned

/-!
# Bounded retries with owned storage

The output is the same first successful numerical buffer on every
input. The cost includes copying the header for each fresh attempt,
with a separate raw estimate when the sparse arrays are malformed.
-/

namespace Engine.FixedGrid.Storage.Retry

set_option synthInstance.maxSize 4096 in
-- Copy each of the independent leaves of the nested header.
def copyHeader : Algorithm (fun h : Header => (h, h)) := ClonePlan.plan Header

def ownedPlan : Algorithm flagResult :=
  FlagRetry.ownedPlan copyHeader flagCall flagCallPlan

def ownedBudget (h : Header) (r width s b : Nat) :=
  r * (headerCloneWork h + 2 * unitWork h width s b) + 3

-- Sketch: The callback gets an independent header and a fresh
-- tape slice. Pay for both on every iteration, including skips.
theorem owned_cost (x : Input) {s b : Nat} (h : Attempt.Limits x.1.1 s b) :
    ownedPlan.cost x ≤ ownedBudget x.1 x.2.1 x.2.2.1 s b := by
  refine FlagRetry.owned_cost_le copyHeader flagCall flagCallPlan x
    (unit := 2 * unitWork x.1 x.2.2.1 s b) ?_
  intro i
  have ht := flag_call_cost (SlicedRetry.argument x i) h
  have hl : (SlicedRetry.argument x i).2.length = x.2.2.1 := by
    simp [SlicedRetry.argument, SlicedRetry.slice]
  rw [hl] at ht
  exact ht

/-- The keys, row payload and metadata are covered by the same
incidence and block counts as the corresponding length tables. -/
structure Matched (h : Header) : Prop where
  keys : h.1.1.1.1.2.2.1.length ≤ h.1.1.1.1.2.2.2.length
  entries : h.1.1.2.1.2.length ≤ h.1.1.1.1.2.2.2.length
  blocks : h.1.1.2.2.length ≤ h.1.1.2.1.1.length

theorem owned_le (h : Header) (r width s b : Nat) (hm : Matched h) :
    ownedBudget h r width s b ≤ 4 * budget h r width s b := by
  have hc := headerClone_cost_le_unit h width s b hm.keys hm.entries hm.blocks
  unfold ownedBudget budget
  calc
    _ ≤ r * (2 * unitWork h width s b + 2 * unitWork h width s b) + 3 := by gcongr
    _ ≤ _ := by
      simp only [Nat.mul_add, Nat.mul_left_comm r 2]
      omega

end Engine.FixedGrid.Storage.Retry
