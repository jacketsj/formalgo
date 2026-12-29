import BlockFlow.Impl.Fair.RoutingBudget
import BlockFlow.Approx.Level.AuxBoundsResponses

/-!
# Aggregate structural fair-provider fee

Every reached outer or contraction callback has the measured sparse
routing bound. The actual maximum forest and final exact correction
leaf have near-linear structural allowances at the same logarithmic
size factor. Substitute the common iteration/response counts to get
one explicit polynomial coefficient per auxiliary incidence-size unit.
-/

namespace BlockFlow.Impl.Fair

open BlockFlow.Approx.Level

-- Sketch: Expand the controller's fixed scans and use the maximum
-- forest bound. Separate the two routed-call multiplicities from the
-- fixed original-graph passes and the one reply materialization.
theorem pairStructural_overhead_le (n m N Fouter Fcorrection J : ℕ)
    (hJ : 1 ≤ J) (hn : Nat.clog 2 n ≤ 2 * J) (hm : Nat.clog 2 m ≤ 2 * J) :
    pairStructuralBudget n m N Fouter Fcorrection + 4 * m + 1 ≤
      N * Fouter + Nat.clog 2 m * Fcorrection +
        512 * J * (n + m + 1) +
        128 * (n + m + 1) * (N + Nat.clog 2 m) := by
  let D := Nat.clog 2 m
  let w := n + m + 1
  have hw : w ≤ J * w := by simpa using Nat.mul_le_mul_right w hJ
  have hforest := maxForestBudget_le hJ hn hm
  unfold pairStructuralBudget iterationStructuralBudget finalizeStructuralBudget
    correctStructuralBudget outerStepBill contractBill correctionStepBill finalizeScanBill
  change 4 + N * (64 * w + Fouter) + 4 * (n + 1) + 16 + maxForestBudget n m +
    ((4 * n + m + 12 * n + D * (16 * w + Fcorrection + 32 * w)) + 8 + 48 * w) +
      4 * m + 1 ≤ _
  have hb : 4 + 4 * (n + 1) + 16 + (4 * n + m + 12 * n) + 8 + 48 * w + 4 * m + 1 ≤ 96 * w := by
    unfold w
    omega
  have he₁ : N * (64 * w + Fouter) = N * Fouter + 64 * (w * N) := by ring
  have he₂ : D * (16 * w + Fcorrection + 32 * w) = D * Fcorrection + 48 * (w * D) := by ring
  rw [he₁, he₂]
  change _ ≤ N * Fouter + D * Fcorrection + 512 * J * w + 128 * w * (N + D)
  rw [show 512 * J * w = 512 * (J * w) by ring]
  rw [show 128 * w * (N + D) = 128 * (w * N) + 128 * (w * D) by ring]
  change maxForestBudget n m ≤ 192 * J * w at hforest
  rw [show 192 * J * w = 192 * (J * w) by ring] at hforest
  omega

/-- Polynomial-logarithmic structural coefficient for a fair-pair
call, containing its two public MWU response budgets. -/
def fairStructuralUnit (B r : ℕ) : ℕ :=
  4096 * logCount B * (fairCallsBound B r + 2 * logCount B + fairResponsesBound B r + 1)

-- Sketch: The configured two response counts contribute only their
-- total, while one extra setup per callback contributes its call sum.
-- Bound the correction depth and absorb the fixed overhead.
theorem combineFairStructural (J w N D U V R : ℕ) (hJ : 1 ≤ J) (hD : D ≤ 2 * J)
    (hR : N * U + D * V ≤ R) :
    N * (2048 * J * w * (U + 1)) + D * (2048 * J * w * (V + 1)) +
      512 * J * w + 128 * w * (N + D) ≤
      4096 * J * (N + 2 * J + R + 1) * w := by
  let p := N + 2 * J + R + 1
  have hsum : N * (U + 1) + D * (V + 1) ≤ p := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
    unfold p
    omega
  have hp : 1 ≤ p := by unfold p; omega
  have hcall : N + D ≤ p := by unfold p; omega
  have hJw : w ≤ J * w := by simpa using Nat.mul_le_mul_right w hJ
  calc
    _ = 2048 * J * w * (N * (U + 1) + D * (V + 1)) +
      512 * J * w + 128 * w * (N + D) := by ring
    _ ≤ 2048 * J * w * p + 512 * J * w + 128 * (J * w) * p :=
      Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hsum) _)
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hJw) hcall)
    _ ≤ _ := by
      have hbase : 512 * J * w ≤ 512 * J * w * p := by
        simpa using Nat.mul_le_mul_left (512 * J * w) hp
      refine (Nat.add_le_add_right (Nat.add_le_add_left hbase _) _).trans ?_
      change 2048 * J * w * p + 512 * J * w * p + 128 * (J * w) * p ≤
        4096 * J * p * w
      ring_nf
      omega

-- Sketch: Use the measured sparse directed provider fee for both
-- actual public response counts. The public response-count theorem
-- bounds their weighted sum at the given correction depth.
theorem countsFairStructuralBudget_linear (B r n m rows vertices edges : ℕ)
    (hlogN : Nat.clog 2 n ≤ 2 * logCount B)
    (hlogM : Nat.clog 2 m ≤ 2 * logCount B)
    (hr : rows ≤ 5 * logCount B * n)
    (hv : vertices ≤ 5 * logCount B * n)
    (he : edges ≤ 10 * logCount B * m) :
    countsFairStructuralBudget n m rows vertices edges (publicCounts B r) ≤
      fairStructuralUnit B r * (n + m + 1) := by
  let J := logCount B
  let w := n + m + 1
  let N := fairCallsBound B r
  let D := Nat.clog 2 m
  let U := residualMWUBound B r
  let V := correctionMWUBound B r
  let R := fairResponsesBound B r
  have hJ : 1 ≤ J := logCount_pos B
  have h₁ := routingStructuralBudget_le n m rows vertices edges J U hJ hlogN hr hv he
  have h₂ := routingStructuralBudget_le n m rows vertices edges J V hJ hlogN hr hv he
  have hb := pairStructural_overhead_le n m N
    (routingStructuralBudget n m rows vertices edges U)
    (routingStructuralBudget n m rows vertices edges V) J hJ hlogN hlogM
  have hR : N * U + D * V ≤ R :=
    fairResponseCount_le B r (a := N) (d := D) (u := U) (v := V)
      le_rfl hlogM le_rfl le_rfl
  change pairStructuralBudget n m N _ _ + 4 * m + 1 ≤ _
  calc
    _ ≤ N * routingStructuralBudget n m rows vertices edges U +
        D * routingStructuralBudget n m rows vertices edges V +
        512 * J * w + 128 * w * (N + D) := hb
    _ ≤ N * (2048 * J * w * (U + 1)) + D * (2048 * J * w * (V + 1)) +
        512 * J * w + 128 * w * (N + D) :=
      Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)) _) _
    _ ≤ _ := combineFairStructural J w N D U V R hJ hlogM hR

end BlockFlow.Impl.Fair
