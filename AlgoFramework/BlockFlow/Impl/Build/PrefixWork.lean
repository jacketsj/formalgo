import BlockFlow.Impl.Build.Finish
import Engine.MethodGatherWork

/-!
# Charged column prefix formation

Traverse the already sorted sparse column and issue the same
prefix-addition requests. Take each stored pair's coefficient
directly rather than materializing a separate mapped list. Charge
each local list construction and retain the exact prefix length.
-/

namespace BlockFlow.Impl.Build

open Engine BlockFlow.Spec

variable {V : Type} {q p : ℕ}

/-- Form a column's prefix list and record its local list work
using the actual sorted records. -/
def prefixRecordsM (acc : V) : List (Fin q × V) → Method (OpRet V) (Charged (List V))
  | [] => pure (Charged.pay 1 [acc])
  | x :: xs => do
      let next ← l3a_add acc x.2
      let rest ← prefixRecordsM next xs
      pure ⟨acc :: rest.value, rest.cost + 3⟩

/-- Erasing the local meter reproduces the same prefix requests on
the column's coefficient sequence. -/
-- Sketch: Induct on the sorted records, retaining the running sum
-- and using the prefix method's list-length proof only in its type.
theorem prefixRecordsM_erase (acc : V) (xs : List (Fin q × V)) :
    (Charged.value <$> prefixRecordsM acc xs) = prefixList acc (xs.map Prod.snd) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    change (do let z ← prefixRecordsM acc (x :: xs); pure z.value) = _
    simp only [prefixRecordsM, prefixList, List.map_cons, l3a_prefixLoopM,
      bind_assoc, pure_bind]
    congr 1
    funext next
    calc
      _ = (do let y ← Charged.value <$> prefixRecordsM next xs; pure (acc :: y)) := by
        simp only [show Charged.value <$> prefixRecordsM next xs =
          (do let z ← prefixRecordsM next xs; pure z.value) from rfl, bind_assoc, pure_bind]
      _ = _ := by rw [ih]; simp only [prefixList, bind_assoc, pure_bind]

/-- Every opaque reply path has the exact prefix length and the
same local traversal charge. -/
-- Sketch: Each successful addition adds exactly one prefix list cell.
theorem prefixRecordsM_work (acc : V) (xs : List (Fin q × V)) :
    (prefixRecordsM acc xs).Ensures (fun z =>
      z.value.length = xs.length + 1 ∧ z.cost = 3 * xs.length + 1) := by
  induction xs generalizing acc with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    simp only [prefixRecordsM, Method.ensures_bind, Method.ensures_pure]
    apply Method.any_reply
    intro next
    exact (ih next).weaken fun z hz => by
      simp only [List.length_cons]
      omega

/-- Compute the prefix list at every stored column index with
the measured indexed gather. -/
def prefixesM (zero : V) (sorted : Vector (List (Fin q × V)) p) :
    Method (OpRet V) (Charged (Fin p → List V)) :=
  Method.gatherWork (fun j => prefixRecordsM zero (Buckets.row sorted j)) []

/-- The complete measured prefix table erases to the original gather. -/
-- Sketch: Substitute both measured traversal's projection theorems.
theorem prefixesM_erase (zero : V) (sorted : Vector (List (Fin q × V)) p) :
    Charged.value <$> prefixesM zero sorted =
      gather (fun j => prefixList zero ((Buckets.row sorted j).map Prod.snd)) [] := by
  rw [prefixesM, Method.gatherWork_erase, gather]
  congr 1
  funext j
  exact prefixRecordsM_erase zero (Buckets.row sorted j)

/-- Each gathered prefix row has its original column length plus one. -/
-- Sketch: Apply the pointwise gather property to the exact prefix length.
theorem prefixesM_lengths (zero : V) (sorted : Vector (List (Fin q × V)) p) :
    (prefixesM zero sorted).Ensures (fun z =>
      ∀ j, (z.value j).length = (Buckets.row sorted j).length + 1) :=
  Method.gatherWork_property _ [] (fun j xs => xs.length = (Buckets.row sorted j).length + 1) fun j =>
    (prefixRecordsM_work zero (Buckets.row sorted j)).weaken fun _ h => h.1

/-- All prefix lists fit a local linear work bound in the sorted payload
and the number of column heads, on arbitrary replies. -/
-- Sketch: The measured gather sums the three per-record charges
-- and one base prefix cell per column.
theorem prefixesM_work (zero : V) (sorted : Vector (List (Fin q × V)) p) :
    (prefixesM zero sorted).Ensures (fun z =>
      z.cost ≤ 5 * p + 1 + 3 * Buckets.size sorted) := by
  have h := Method.gatherWork_cost (fun j => prefixRecordsM zero (Buckets.row sorted j)) []
    (fun j => 3 * (Buckets.row sorted j).length + 1)
    (fun j => (prefixRecordsM_work zero (Buckets.row sorted j)).weaken fun _ h => h.2.le)
  exact h.weaken fun z hz => by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin] at hz
    change z.cost ≤ 4 * p + 1 + (3 * Buckets.size sorted + p * 1) at hz
    omega

end BlockFlow.Impl.Build
