import BlockFlow.MaxFlow.Driver.BoundaryMeasure

/-!
# Uniform linear grid-boundary structural allowance

Every grid attempt visits the reduced graph and performs a bounded
number of bisection bits per coordinate. Exact integral recovery
has a linear graph pass per denominator bit. These give a
uniform coefficient of the original graph size and public bit length.
-/

namespace BlockFlow.MaxFlow.Input

open BlockFlow.Gen.ForestRoute

variable (P : Input)

-- Sketch: The discovery plan has a fixed linear tick allowance,
-- and the remaining grid certificate/test passes are linear.
theorem gridAttemptBudget_linear :
    P.gridAttemptBudget ≤ 272 * (P.n + P.m + 1) := by
  have hred : P.redEdges ≤ 2 * (P.n + P.m + 1) := by unfold redEdges; omega
  unfold gridAttemptBudget Discovery.workBudget Discovery.tickCharge Discovery.ticks
  omega

-- Sketch: Bound the reduced size by twice the original size.
-- Each bisection and integral recovery pass has linear work.
-- The fixed stage transition and column scans fit the same affine
-- dependence on the scale bit count.
theorem boundaryStructuralFee_linear (ell : ℕ) :
    P.boundaryStructuralFee ell ≤ 24000 * (ell + 1) * (P.n + P.m + 1) := by
  let w := P.n + P.m + 1
  let L := ell + 1
  have hw : 1 ≤ w := by unfold w; omega
  have hL : 1 ≤ L := by unfold L; omega
  have hred : P.redEdges ≤ 2 * w := by unfold redEdges w; omega
  have hn : P.n ≤ w := by unfold w; omega
  have hbits : 8 * (149 * ell + 1) + 7 ≤ 1200 * L := by unfold L; omega
  have hb : (8 * (149 * ell + 1) + 7) * (P.redEdges + P.n) ≤ 3600 * L * w := calc
    _ ≤ 1200 * L * (3 * w) := Nat.mul_le_mul hbits (by omega)
    _ = _ := by ring
  have hG := P.gridAttemptBudget_linear
  change P.gridAttemptBudget ≤ 272 * w at hG
  have hI : P.gridIntegralBudget (100 * ell) ≤ 16200 * L * w := calc
    _ ≤ 162 * (100 * ell + 1) * w := P.gridIntegralBudget_linear _
    _ ≤ 16200 * L * w := Nat.mul_le_mul_right _ (by unfold L; omega)
  have hwL : w ≤ L * w := by simpa using Nat.mul_le_mul_right w hL
  have hLw : L ≤ L * w := by simpa using Nat.mul_le_mul_left L hw
  have hW : 1 ≤ L * w := by omega
  unfold boundaryStructuralFee boundaryScanBill roundGridDecisionBudget roundGridAttemptBudget
  change 16 * (P.n + P.redEdges + 1) + 2 * P.redEdges + P.n + 4 +
    (498 * ell + 6 + ((8 * (149 * ell + 1) + 7) * (P.redEdges + P.n) + 1) +
      P.gridAttemptBudget + P.gridIntegralBudget (100 * ell) + 3) ≤ _
  rw [Nat.mul_assoc]
  change _ ≤ 24000 * (L * w)
  rw [Nat.mul_assoc 3600 L w] at hb
  rw [Nat.mul_assoc 16200 L w] at hI
  have hell : ell ≤ L * w := (show ell ≤ L by unfold L; omega).trans hLw
  omega

end BlockFlow.MaxFlow.Input
