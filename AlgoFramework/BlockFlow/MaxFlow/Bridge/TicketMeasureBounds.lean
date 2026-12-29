import BlockFlow.MaxFlow.Bridge.ScopeBudget
import BlockFlow.Impl.Services.TicketMeasureWork

/-!
# Original-input bound for the measured ticket service

The complete graph coefficient is polynomial in the public size
logarithm. Settings and trial-list headers add a linear logarithmic
term. Each numeric pair record is covered by the prepaid binary
draw allowance. These facts yield one uniform monomial in the
actual original edge count and input bit length.
-/

namespace BlockFlow.MaxFlow.Input

open Engine BlockFlow.Gen BlockFlow.Impl BlockFlow.Impl.Services
open BlockFlow.Impl.Settings BlockFlow.Approx.Level BlockFlow.Ipm.Driver

variable (P : Input)

/-- Public coefficient of the settings and trial-header term. -/
def ticketLocalCoefficient (a : ℕ) : ℕ :=
  (1000000000000 + 8 * settingsWidthCoeff) *
    (112 + Nat.clog 2 (a + 1)) + 8 * (a + 15) + 64

-- Sketch: The known scale bits are bounded by the input statistic.
-- Settings arithmetic and trial header materialization have only
-- a linear dependence on those bits.
theorem scope_ticketStructuralFee_le (a limit : ℕ) :
    ticketStructuralFee a limit P.normalized.scope ≤
      P.normalized.scope.graphFee (graphLowerCoefficient a) + 16 * limit +
        ticketLocalCoefficient a * P.inputBits := by
  let e := P.inputBits
  let b := scaleBits P.normalized.decisionScale
  let A := 112 + Nat.clog 2 (a + 1)
  let W := measuredSettingsWidth a b
  have he : 1 ≤ e := by unfold e inputBits; omega
  have hb : b ≤ e := P.normalized_bits
  have hW : W ≤ A * e := by
    unfold W measuredSettingsWidth A
    rw [Nat.add_mul]
    have h1 := Nat.mul_le_mul_left 112 hb
    have h2 : Nat.clog 2 (a + 1) ≤ Nat.clog 2 (a + 1) * e :=
      Nat.le_mul_of_pos_right _ he
    omega
  let S := 1000000000000 + 8 * settingsWidthCoeff
  let R := 8 * (a + 15)
  unfold ticketStructuralFee ticketLocalCoefficient
  change P.normalized.scope.graphFee (graphLowerCoefficient a) +
    (1000000000000 * W + 16) +
    (16 * limit + 8 * ((a + 15) * b) + 8 * (settingsWidthCoeff * W + 1) + 32) + 8 ≤
      P.normalized.scope.graphFee (graphLowerCoefficient a) + 16 * limit +
        (S * A + R + 64) * e
  calc
    _ = P.normalized.scope.graphFee (graphLowerCoefficient a) + 16 * limit +
      (S * W + R * b + 64) := by unfold S R; ring
    _ ≤ P.normalized.scope.graphFee (graphLowerCoefficient a) + 16 * limit +
      (S * (A * e) + R * e + 64 * e) := by
        apply Nat.add_le_add_left
        exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hW)
          (Nat.mul_le_mul_left _ hb)) (Nat.le_mul_of_pos_right _ he)
    _ = _ := by ring

-- Sketch: Combine the graph's polynomial bound with the public
-- per-call binary allowance and the linear logarithmic settings
-- term. Raise each summand to a common original-input exponent.
theorem ticketStructuralFee_bound (a k : ℕ) :
    ∃ C d : ℕ, 28 ≤ d ∧ ∀ P : Input,
      ticketStructuralFee a (P.normalized.binaryLimit a k) P.normalized.scope ≤
        C * (P.m + 1) * P.inputBits ^ d := by
  obtain ⟨G, d, hG⟩ := scope_price (graphLowerCoefficient_polylog a) 0
  let D := max d 28
  refine ⟨G + 16 * randomnessFactor a k + ticketLocalCoefficient a, D, le_max_right _ _, ?_⟩
  intro P
  let e := P.inputBits
  let w := P.m + 1
  let C := ticketLocalCoefficient a
  let R := randomnessFactor a k
  have he : 1 ≤ e := by unfold e inputBits; omega
  have hw : 1 ≤ w := by unfold w; omega
  have hG' : P.normalized.scope.graphFee (graphLowerCoefficient a) ≤ G * w * e ^ d := by
    have h := hG P
    rw [Nat.add_zero] at h
    exact h
  have hGe : G * w * e ^ d ≤ G * w * e ^ D :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right he (le_max_left _ _))
  have hR : P.normalized.binaryLimit a k ≤ R * w * e ^ D :=
    (P.normalized_binaryLimit a k).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right he (le_max_right _ _)))
  have hC : C * e ≤ C * w * e ^ D := calc
    _ ≤ C * w * e := by
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hw)
    _ ≤ _ := by
      have hD : 1 ≤ D := by unfold D; omega
      have hh : e ^ 1 ≤ e ^ D := Nat.pow_le_pow_right he hD
      exact Nat.mul_le_mul_left _ (by simpa using hh)
  refine (P.scope_ticketStructuralFee_le a _).trans ?_
  calc
    _ ≤ G * w * e ^ D + 16 * (R * w * e ^ D) + C * w * e ^ D :=
      Nat.add_le_add (Nat.add_le_add (hG'.trans hGe) (Nat.mul_le_mul_left _ hR)) hC
    _ = _ := by change _ = (G + 16 * R + C) * w * e ^ D; ring

end BlockFlow.MaxFlow.Input
