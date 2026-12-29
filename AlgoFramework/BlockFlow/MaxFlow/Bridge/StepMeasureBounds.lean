import BlockFlow.MaxFlow.Bridge.TicketMeasureBounds
import BlockFlow.MaxFlow.Driver.OnlineStepMeasure
import BlockFlow.MaxFlow.Driver.BoundaryMeasureBounds
import BlockFlow.Impl.Online.RefineMeasureBudget

/-!
# Original-input bound of each measured stage action

The fixed static passes, sparse trim and dispatch setup, complete
grid boundary and prepaid scalar controller are all linear in the
actual reduced size. The scale-bit exponent of the numerical guard
dominates these lower-order count factors.
-/

namespace BlockFlow.MaxFlow.Input

open BlockFlow.Gen BlockFlow.Impl BlockFlow.Impl.Services BlockFlow.Ipm.Driver

variable (P : Input)

/-- Coefficient outside the ticket service in one measured move. -/
def stepLocalCoefficient (a k : ℕ) : ℕ := 12000000 + 32 * k + 18 * (a + 15)

-- Sketch: Substitute the original-input bounds of the normalized
-- dimensions and the public scale bit count in the static,
-- numerical-refinement and boundary estimates.
theorem normalized_onlineMeasuredStepFee_le (a k limit T : ℕ)
    (ht : ticketStructuralFee a limit P.normalized.scope ≤ T) :
    P.normalized.onlineMeasuredStepFee a limit P.normalized.scope k
        (scaleBits P.normalized.decisionScale) ≤
      T + stepLocalCoefficient a k * (P.m + 1) * P.inputBits ^ 27 := by
  let Q := P.normalized
  let e := P.inputBits
  let w := P.m + 1
  let b := scaleBits Q.decisionScale
  let E := w * e ^ 27
  have he : 1 ≤ e := by unfold e inputBits; omega
  have hb : b ≤ e := P.normalized_bits
  have hw : 1 ≤ w := by unfold w; omega
  have hn : Q.n ≤ 2 * w := P.normalized_size.trans_eq (by unfold w; ring)
  have hm : Q.m = P.m := rfl
  have hr : Q.redEdges ≤ 6 * w := by unfold Q redEdges w at *; omega
  have hsz : Q.n + Q.redEdges + 1 ≤ 9 * w := by omega
  have hb' : b + 1 ≤ 2 * e := by omega
  have hE1 : w * e ≤ E := by
    exact Nat.mul_le_mul_left _ (by
      have hh : e ^ 1 ≤ e ^ 27 := Nat.pow_le_pow_right he (by decide)
      simpa using hh)
  have hEw : w ≤ E := (Nat.le_mul_of_pos_right _ he).trans hE1
  have hEe : e ≤ E := (Nat.le_mul_of_pos_left _ hw).trans hE1
  have hE : 1 ≤ E := hw.trans hEw
  have hB : Q.dispatchFee k b ≤ 4 * k * E := calc
    _ ≤ k * (4 * w) * e ^ 27 := by
      unfold dispatchFee
      gcongr
      omega
    _ = _ := by unfold E; ring
  have hrun : 600000 * (b + 1) * (Q.n + Q.redEdges + 1) ≤ 10800000 * E := calc
    _ ≤ 600000 * (2 * e) * (9 * w) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hb') hsz
    _ = 10800000 * (w * e) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hE1
  have hretry : 18 * ((a + 15) * b) ≤ 18 * (a + 15) * E := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (hb.trans hEe)
  have hgrid : Q.boundaryStructuralFee b ≤ 192000 * E := calc
    _ ≤ 24000 * (b + 1) * (Q.n + Q.m + 1) := Q.boundaryStructuralFee_linear _
    _ ≤ 24000 * (2 * e) * (4 * w) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hb') (by omega)
    _ = 192000 * (w * e) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hE1
  have hstatic : Q.staticScanBill + (Q.n + 44 * Q.redEdges + 6) + 4 ≤ 1024 * E := by
    unfold staticScanBill
    omega
  have href := Online.refineMeasuredFee_le_of a limit Q.scope Q.n Q.redEdges
    (Q.dispatchFee k b) b (4 * k * E) T hB ht
  have hR : Online.refineMeasuredFee a limit Q.scope Q.n Q.redEdges (Q.dispatchFee k b) b ≤
      T + 10800000 * E + 32 * k * E + 18 * (a + 15) * E := calc
    _ ≤ T + 600000 * (b + 1) * (Q.n + Q.redEdges + 1) + 8 * (4 * k * E) +
      18 * ((a + 15) * b) := href
    _ ≤ _ := by
      rw [show 8 * (4 * k * E) = 32 * k * E by ring]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hrun _) le_rfl) hretry
  unfold onlineMeasuredStepFee stepLocalCoefficient
  change Q.staticScanBill + (Q.n + 44 * Q.redEdges + 6) +
    Online.refineMeasuredFee a limit Q.scope Q.n Q.redEdges (Q.dispatchFee k b) b + 4 +
    Q.boundaryStructuralFee b ≤ T + (12000000 + 32 * k + 18 * (a + 15)) * w * e ^ 27
  rw [Nat.mul_assoc]
  change _ ≤ T + (12000000 + 32 * k + 18 * (a + 15)) * E
  rw [Nat.add_mul, Nat.add_mul]
  omega

-- Sketch: The ticket bound has exponent at least 28. Enlarge the
-- local stage terms to the same degree, and add the coefficients.
theorem onlineMeasuredStepFee_bound (a k : ℕ) :
    ∃ C d : ℕ, 28 ≤ d ∧ ∀ P : Input,
      P.normalized.onlineMeasuredStepFee a (P.normalized.binaryLimit a k)
        P.normalized.scope k (scaleBits P.normalized.decisionScale) ≤
          C * (P.m + 1) * P.inputBits ^ d := by
  obtain ⟨C, d, hd, h⟩ := ticketStructuralFee_bound a k
  refine ⟨C + stepLocalCoefficient a k, d, hd, ?_⟩
  intro P
  have he : 1 ≤ P.inputBits := by unfold inputBits; omega
  refine (P.normalized_onlineMeasuredStepFee_le a k _ _ (h P)).trans ?_
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right he (by omega))) _

end BlockFlow.MaxFlow.Input
