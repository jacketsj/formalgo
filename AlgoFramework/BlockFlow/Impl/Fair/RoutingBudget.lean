import BlockFlow.Impl.Fair.ProviderMeasure
import BlockFlow.Impl.Fair.HierarchyFees

/-!
# Sparse polynomial structural fee of a directed routing call

The fixed-row overlap bounds their count and vertex/edge memberships
by one logarithmic factor times the actual auxiliary dimensions.
The appended progress row adds one graph-sized pass. The opaque
sort uses the common logarithmic dimension bound. Thus every
measured response and setup pass has a uniform linear-size
structural allowance.
-/

namespace BlockFlow.Impl.Fair

open BlockFlow.Approx.Level Engine

-- Sketch: Substitute the common logarithmic row-volume and
-- dimension bounds into the measured setup, response, update
-- and final mean allowances.
theorem routingStructuralBudget_le (n m L vertices edges J K : ℕ)
    (hJ : 1 ≤ J) (hlog : Nat.clog 2 n ≤ 2 * J)
    (hL : L ≤ 5 * J * n) (hv : vertices ≤ 5 * J * n)
    (he : edges ≤ 10 * J * m) :
    routingStructuralBudget n m L vertices edges K ≤
      2048 * J * (n + m + 1) * (K + 1) := by
  let w := n + m + 1
  let v := vertices + n
  let e := edges + m
  let rows := L + 1
  have hn : n ≤ J * n := by simpa using Nat.mul_le_mul_right n hJ
  have hm : m ≤ J * m := by simpa using Nat.mul_le_mul_right m hJ
  have hw : w ≤ J * w := by simpa using Nat.mul_le_mul_right w hJ
  have hv' : v ≤ 6 * (J * n) := by
    unfold v
    rw [Nat.mul_assoc] at hv
    omega
  have he' : e ≤ 11 * (J * m) := by
    unfold e
    rw [Nat.mul_assoc] at he
    omega
  have hL' : rows ≤ 5 * (J * n) + J := by
    unfold rows
    rw [Nat.mul_assoc] at hL
    omega
  have hjw : J * w = J * n + J * m + J := by unfold w; ring
  have hs : routeSetupStructuralBudget n m rows v e ≤ 512 * (J * w) := by
    unfold routeSetupStructuralBudget
    rw [hjw]
    have h : n + m + rows + v + e + 1 ≤ 16 * (J * n + J * m + J) := by omega
    omega
  have hr : responseScanBudget n m rows v ≤ 512 * (J * w) := by
    unfold responseScanBudget
    rw [hjw]
    omega
  have hsort : sweepBudget n ≤ 64 * (J * w) := by
    unfold sweepBudget Method.sortLocalBudget
    have h : 12 * n * (Nat.clog 2 n + 1) ≤ 36 * (J * n) := calc
      _ ≤ 12 * n * (3 * J) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
    rw [hjw]
    omega
  have hu : updateScanBudget rows v ≤ 256 * (J * w) := by
    unfold updateScanBudget
    rw [hjw]
    omega
  have hW : 1 ≤ J * w := by
    have : 1 ≤ w := by unfold w; omega
    exact Nat.mul_le_mul hJ this
  have hstep : weightStructuralBudget n m rows v v ≤ 1024 * (J * w) := by
    unfold weightStructuralBudget responseStructuralBudget
    omega
  have hmean : meanScanBudget m K ≤ 16 * (J * w) * (K + 1) := by
    unfold meanScanBudget
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by unfold w at hw; omega))
  unfold routingStructuralBudget solveWeightsStructuralBudget
  change routeSetupStructuralBudget n m rows v e +
    (4 + K * weightStructuralBudget n m rows v v + meanScanBudget m K) ≤ _
  calc
    _ ≤ 512 * (J * w) + (4 + K * (1024 * (J * w)) + 16 * (J * w) * (K + 1)) :=
      Nat.add_le_add hs (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hstep) _) hmean)
    _ ≤ _ := by
      have h0 : 4 ≤ 4 * (J * w) := by omega
      have ht : 512 * (J * w) + (4 + K * (1024 * (J * w)) + 16 * (J * w) * (K + 1)) ≤
          512 * (J * w) + (4 * (J * w) + K * (1024 * (J * w)) + 16 * (J * w) * (K + 1)) := by omega
      refine ht.trans ?_
      change _ ≤ 2048 * J * w * (K + 1)
      ring_nf
      omega

end BlockFlow.Impl.Fair
