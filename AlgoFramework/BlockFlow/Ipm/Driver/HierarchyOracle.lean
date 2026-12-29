import BlockFlow.Ipm.Driver.SplitEnvelope
import BlockFlow.Ipm.Driver.Retry

/-!
# I1: the hierarchy as an adaptive IPM cut provider

Rebuild the hierarchy at the current positive split weights. The
uniform bound on the data scale supplies one quality and overlap
for all calls. A target exponent a+1 at the scaled graph size pays
for every hierarchy call in the IPM action budget.
-/

namespace BlockFlow.Ipm.Driver

open Engine BlockFlow.Approx.Level BlockFlow.Gen BlockFlow.Ipm.PriceRep
open scoped ENNReal

variable {I : BlockInstance} {R : ℝ}

/-- The uniform quality factor, with the same error exponent in
every game of every call. -/
noncomputable def cutQuality (R : ℝ) (a : ℕ) : ℝ :=
  qualityBound (cutSize R) (gameExponent (a + 1))

/-- The number of levels bounds cut occurrences per vertex. -/
noncomputable def cutOverlap (R : ℝ) : ℕ := levelCountBound (cutSize R)

/-- Risk allocated to a single cut reply. -/
noncomputable def cutRisk (R : ℝ) (a : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / ((cutSize R : ℝ) + 1) ^ (a + 1))

/-- The provider for every actual trim of the chosen schedule. -/
noncomputable def hierarchyOracle (hR : 2 ≤ R) (hs : (I.n + I.m : ℝ) ≤ R) (a : ℕ) :
    BoundedOracle I R (cutQuality R a) (cutOverlap R) (cutRisk R a) :=
  BoundedOracle.ofSampler (by unfold cutQuality; positivity)
    (fun _ hX => oracleLaw (splitGraph I.G) (hX.envelope hR hs) (a + 1))
    (fun _ hX => oracleLaw_almost (splitGraph I.G) (hX.envelope hR hs) (a + 1))

-- Sketch: Twice the action count is at most B¹⁵, where B is
-- the dyadic scale. This is absorbed by one power of B³⁵+1.
theorem cutRisk_total {f0 : Fin I.m → ℝ} {L : ℝ} (hR : 2 ≤ R) (a : ℕ) :
    (actionLimit (chosenSchedule I f0 L R) : ℝ≥0∞) * cutRisk R a ≤
      ENNReal.ofReal ((1 / R ^ a) / 2) := by
  let N := actionLimit (chosenSchedule I f0 L R)
  have hb := hR.trans (le_dyadicScale R)
  have hN : (N : ℝ) ≤ dyadicScale R ^ 14 := actionLimit_le_dyadic hR
  have hs : 2 * (N : ℝ) ≤ (cutSize R : ℝ) + 1 := by
    rw [cutSize_eq]
    calc
      _ ≤ dyadicScale R * dyadicScale R ^ 14 :=
        mul_le_mul hb hN (by positivity) (by linarith)
      _ = dyadicScale R ^ 15 := by ring
      _ ≤ dyadicScale R ^ 35 := pow_le_pow_right₀ (by linarith) (by decide)
      _ ≤ _ := le_add_of_nonneg_right zero_le_one
  have hr : 0 < R := by linarith
  have hu : R ≤ (cutSize R : ℝ) + 1 := by linarith [cutSize_ge hR]
  have hpow : 2 * (N : ℝ) * R ^ a ≤ ((cutSize R : ℝ) + 1) ^ (a + 1) := by
    rw [pow_succ']
    exact mul_le_mul hs (pow_le_pow_left₀ hr.le hu _) (by positivity) (by positivity)
  have herr : (N : ℝ) * (1 / ((cutSize R : ℝ) + 1) ^ (a + 1)) ≤ (1 / R ^ a) / 2 := by
    field_simp
    linarith
  have h := ENNReal.ofReal_le_ofReal herr
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] at h
  exact h

end BlockFlow.Ipm.Driver
