import BlockFlow.Impl.Build.FinishStorage
import BlockFlow.Impl.Build.PrefixWork
import Engine.Library.MergeSort.Work

/-!
# Measured sparse output assembly

Use the charged closing/sorting/packing implementation, the measured
prefix gather, and a final charged freezing of the prefix rows. The
numerical query tree is exactly the existing finish method. Its
structural allowance is linear in the actual sparse payload and both
head arrays on every opaque reply.
-/

namespace BlockFlow.Impl.Build

open Engine BlockFlow.Spec

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
variable (zero negOne : V) (coefs : Fin (m + (m + J)) → V × V × V)
variable (f0 : Fin (m + (m + K)) → V)

/-- Measured assembly at the actual end of the sparse sweeps. -/
def finishWork (s : State V m J L K) :
    Method (OpRet V) (Charged
      (SysData V (m + (m + J)) (L + J) (m + (m + K)) × FCoefs V (m + (m + J)))) := do
  let storage := finishStoragePlan s
  let pre ← prefixesM zero storage.value.sorted
  let lo ← l3a_div negOne x.h
  let arrays := IndexRows.packPlan pre.value
  pure ⟨output x zero lo coefs f0 (Method.readVector s.2)
      storage.value.rows storage.value.cols arrays.value,
    storage.cost + pre.cost + arrays.cost + 3⟩

/-- Erasing the local work yields exactly the original builder finish
method, including its query order and replies. -/
-- Sketch: Substitute the three checked storage values, then use the
-- measured prefix gather projection at the same continuation.
theorem finishWork_erase (s : State V m J L K) :
    Charged.value <$> finishWork x zero negOne coefs f0 s = finish x zero negOne coefs f0 s := by
  simp only [← bind_pure_comp, finishWork, finish, bind_assoc, pure_bind,
    IndexRows.packPlan_value, finishStoragePlan_value]
  rw [← prefixesM_erase]
  simp only [← bind_pure_comp, bind_assoc, pure_bind]

/-- The complete measured finish obeys a uniform structural allowance
in terms of the actual returned sparse sweep payload. -/
-- Sketch: Charge preparation, the measured prefix pass, and one final
-- packing of the prefixes. Their lengths sum to the original column
-- payload plus exactly one leading value per column.
theorem finishWork_cost (s : State V m J L K) :
    (finishWork x zero negOne coefs f0 s).Ensures (fun z => z.cost ≤
      10 * (m + (m + J)) + 30 * (L + J) + 4 * (m + (m + K)) +
      27 * payload s + 15) := by
  let N := m + (m + J)
  let p := L + J
  let q := m + (m + K)
  let storage := finishStoragePlan s
  have hStorage := finishStoragePlan_cost s
  change storage.cost ≤ 10 * N + 14 * p + 4 * q + 19 * payload s + 9 at hStorage
  have hsize := finishStoragePlan_sorted_size s
  change Buckets.size storage.value.sorted = Buckets.size s.1.cols at hsize
  have hs : Buckets.size storage.value.sorted ≤ payload s := by
    rw [hsize]
    unfold payload cells
    omega
  have hpre := prefixesM_work zero storage.value.sorted
  have hlen := prefixesM_lengths zero storage.value.sorted
  unfold finishWork
  rw [Method.ensures_bind]
  refine (Method.ensures_both hpre hlen).weaken ?_
  intro z hz
  have hsum : (∑ j, (z.value j).length) = Buckets.size storage.value.sorted + p := by
    simp_rw [hz.2]
    simp only [Buckets.size, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.mul_one]
    rfl
  have hp := IndexRows.packPlan_cost z.value
  rw [hsum] at hp
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro lo
  rw [Method.ensures_pure]
  change storage.cost + z.cost + (IndexRows.packPlan z.value).cost + 3 ≤ _
  change storage.cost + z.cost + (IndexRows.packPlan z.value).cost + 3 ≤
    10 * N + 30 * p + 4 * q + 27 * payload s + 15
  omega

/-- Measured finish preserves any established scalar-request budget. -/
-- Sketch: Value erasure preserves the paid request trace.
theorem finishWork_within (s : State V m J L K) (hCost budget : ℕ)
    (h : (finish x zero negOne coefs f0 s).Within (opFee hCost) budget) :
    (finishWork x zero negOne coefs f0 s).Within (opFee hCost) budget := by
  apply (Method.within_map_iff _ Charged.value (opFee hCost) budget).mp
  rw [finishWork_erase]
  exact h

end BlockFlow.Impl.Build
