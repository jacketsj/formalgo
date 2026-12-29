import BlockFlow.MaxFlow.Bridge.StepMeasureBounds
import BlockFlow.MaxFlow.Bridge.FullMeasure

/-!
# Original-input polynomial for the complete measured driver

The actual per-move structural allowance has a uniform original-size
polynomial. The stage loop contributes a quadratic factor in the
public bit length, and the outer binary search a linear factor.
The initial cache, seed materialization, emitted proposal and final
gate visits obey the same incidence-size envelope.
-/

namespace BlockFlow.MaxFlow.Input

open Engine BlockFlow.Gen BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.Services
open BlockFlow.Ipm.Driver

variable (P : Input)

/-- Uniform original-input structural allowance after substituting a
per-stage monomial of degree at least one. -/
theorem searchStructuralFee_le (a k C d : ℕ) (hd : 1 ≤ d)
    (hs : P.normalized.onlineMeasuredStepFee a (P.normalized.binaryLimit a k)
      P.normalized.scope k (scaleBits P.normalized.decisionScale) ≤
        C * (P.m + 1) * P.inputBits ^ d) :
    P.normalized.searchStructuralFee a (P.normalized.binaryLimit a k) P.normalized.scope k
        (Front.expected P.normalized) + driverWrapperBill P.m ≤
      (2 * (3740 * C + 1024) + 72) * (P.m + 1) * P.inputBits ^ (d + 3) := by
  let Q := P.normalized
  let e := P.inputBits
  let w := P.m + 1
  let b := scaleBits Q.decisionScale
  let E := w * e ^ (d + 2)
  let H := w * e ^ (d + 3)
  let step := Q.onlineMeasuredStepFee a (Q.binaryLimit a k) Q.scope k b
  let F := 3740 * C + 1024
  have he : 1 ≤ e := by unfold e inputBits; omega
  have hw : 1 ≤ w := by unfold w; omega
  have hb : b ≤ e := P.normalized_bits
  have hb1 : 1 ≤ b := scaleBits_pos Q.decisionScale_two_le
  have hn : Q.n ≤ 2 * w := P.normalized_size.trans_eq (by unfold w; ring)
  have hm : Q.m = P.m := rfl
  have hr : Q.redEdges ≤ 6 * w := by unfold Q redEdges w at *; omega
  have hpow : e ≤ e ^ (d + 2) := by
    have h := Nat.pow_le_pow_right he (show 1 ≤ d + 2 by omega)
    simpa using h
  have heE : e ≤ E := hpow.trans (Nat.le_mul_of_pos_left _ hw)
  have hwE : w ≤ E := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ he)
  have hE : 1 ≤ E := hw.trans hwE
  have hpowH : e ≤ e ^ (d + 3) := by
    have h := Nat.pow_le_pow_right he (show 1 ≤ d + 3 by omega)
    simpa using h
  have hwH : w ≤ H := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ he)
  have hstage : (loopLimits b).fuel * step ≤ 3740 * C * E := calc
    _ ≤ (3740 * e ^ 2) * (C * w * e ^ d) :=
      Nat.mul_le_mul ((loop_fuel_le b hb1).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _))) hs
    _ = _ := by unfold E; rw [pow_add]; ring
  have hbase : 57 * Q.redEdges + 8 * Q.n + 2 * (100 * b) + 8 +
      Q.seedScanBill + Q.searchMoveBill ≤ 1024 * E := by
    unfold seedScanBill searchMoveBill
    have hmw : Q.m + 1 = w := by rw [hm]
    have hmE : Q.m + 1 ≤ E := by rw [hmw]; exact hwE
    change 57 * Q.redEdges + 8 * Q.n + 2 * (100 * b) + 8 +
      32 * (Q.n + Q.redEdges + Q.m + 1) + 16 * (Q.m + 1) ≤ _
    omega
  have hthreshold : Q.seededThresholdStructuralFee a (Q.binaryLimit a k) Q.scope k
      (Front.expected Q) + Q.searchMoveBill ≤ F * E := by
    unfold seededThresholdStructuralFee
    rw [headerLimits_expected]
    change 57 * Q.redEdges + 8 * Q.n + 2 * (100 * b) + 8 + Q.seedScanBill +
      (loopLimits b).fuel * step + Q.searchMoveBill ≤ F * E
    unfold F
    rw [Nat.add_mul]
    omega
  have hsearch : Q.searchBudget + 1 ≤ 2 * e := by
    have h := Q.searchBudget_le_bits
    omega
  unfold searchStructuralFee driverWrapperBill
  change (Q.searchBudget + 1) * (Q.seededThresholdStructuralFee a (Q.binaryLimit a k) Q.scope k
    (Front.expected Q) + Q.searchMoveBill) + 8 * (Q.m + 1) + 64 * w ≤ _
  calc
    _ ≤ (2 * e) * (F * E) + 8 * (Q.m + 1) + 64 * w :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul hsearch hthreshold) _) _
    _ = 2 * F * H + 72 * w := by
      rw [hm]
      unfold E H
      change _ = 2 * F * (w * e ^ (d + 3)) + 72 * w
      rw [show d + 3 = d + 2 + 1 by omega, pow_succ]
      change (2 * e) * (F * (w * e ^ (d + 2))) + 8 * w + 64 * w = _
      ring
    _ ≤ (2 * F + 72) * H := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hwH) _
    _ = _ := by unfold H F; ring

-- Sketch: Substitute the proved stage monomial into the search
-- recurrence with its additional three logarithmic factors.
theorem fullStructuralFee_bound (a k : ℕ) :
    ∃ C d : ℕ, ∀ P : Input,
      P.normalized.searchStructuralFee (a + 2) (P.normalized.binaryLimit (a + 2) k)
          P.normalized.scope k (Front.expected P.normalized) + driverWrapperBill P.m ≤
        C * (P.m + 1) * P.inputBits ^ d := by
  obtain ⟨C, d, hd, h⟩ := onlineMeasuredStepFee_bound (a + 2) k
  exact ⟨2 * (3740 * C + 1024) + 72, d + 3, fun P =>
    P.searchStructuralFee_le (a + 2) k C d (by omega) (h P)⟩

-- Sketch: The actual full measured method obeys the raw recurrence
-- on every scalar and random reply path. Enlarge it by the
-- original-input polynomial bound.
theorem fullMeasuredInstalledM_bound (a k : ℕ) :
    ∃ C d : ℕ, ∀ {V : Type} [Inhabited V] (hCost : ℕ) (hc : 1 ≤ hCost)
      (s : Stages) (hs : s.Valid) (P : Input),
      (fullMeasuredInstalledM (V := V) s a hCost k (Check.graph P)).Ensures (fun out =>
        out.cost ≤ C * (P.m + 1) * P.inputBits ^ d) := by
  obtain ⟨C, d, h⟩ := fullStructuralFee_bound a k
  exact ⟨C, d, fun hCost hc s hs P =>
    (P.fullMeasuredInstalledM_work s hs a hCost k hc).weaken
      (fun _ hout => Nat.le_trans hout (h P))⟩

end BlockFlow.MaxFlow.Input
