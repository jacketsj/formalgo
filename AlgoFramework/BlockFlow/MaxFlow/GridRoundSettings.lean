import BlockFlow.MaxFlow.GridExactDataPlan
import BlockFlow.Impl.GridExit.Active

/-!
# L7: exact integer grid-rounding settings

The same public scale-bit count is used at every decision
threshold. Set the common denominator to 2^(100ℓ), and choose
the integer search bracket ±2^(149ℓ). The bracket has width
2^(149ℓ+1), so that many exact comparison steps suffice.
The powers are computed by charged integer-doubling plans.
-/

namespace BlockFlow.Impl.GridExit

open Engine BlockFlow.Gen

/-- Common settings with both powers built by charged integer
doublings. The bit count is supplied by the public scale. -/
def settingsPlan (ell : ℕ) : Charged RoundSettings :=
  (Charged.pay 2 (100 * ell, 149 * ell)).thenDo fun k =>
    (BlockFlow.MaxFlow.Input.powerTwoPlan k.1).thenDo fun μ =>
      (BlockFlow.MaxFlow.Input.powerTwoPlan k.2).thenDo fun radius =>
        Charged.pay 2 ⟨μ, radius, k.2 + 1⟩

/-- The actual settings are the intended denominator, radius and
fixed number of halving steps. -/
-- Sketch: Substitute the charged power computations.
theorem settingsPlan_value (ell : ℕ) :
    (settingsPlan ell).value = ⟨2 ^ (100 * ell), 2 ^ (149 * ell), 149 * ell + 1⟩ := by
  simp [settingsPlan]

/-- The exact settings have positive denominator and exact
power-of-two initial bracket width. -/
-- Sketch: Twice the radius is the successor power of two.
theorem settingsPlan_valid (ell : ℕ) : (settingsPlan ell).value.Valid := by
  rw [settingsPlan_value]
  constructor
  · exact pow_pos (by decide) _
  · push_cast
    rw [pow_succ]
    ring

/-- Settings construction is linear in the public scale-bit
count, including both power-building scans. -/
-- Sketch: Sum the two charged doubling loops and fixed-size
-- local settings arithmetic.
theorem settingsPlan_cost (ell : ℕ) : (settingsPlan ell).cost = 498 * ell + 6 := by
  simp [settingsPlan]
  omega

/-- At the common decision scale the denominator is exactly
the existing chosen exit-grid denominator. -/
-- Sketch: Unfold exitGridBits.
theorem settingsPlan_denom (R : ℝ) :
    (settingsPlan (scaleBits R)).value.denom = 2 ^ BlockFlow.Ipm.Driver.exitGridBits R := by
  rw [settingsPlan_value]
  rfl

/-- The radius is the certified public power used by the
active-state scalar range theorem. -/
-- Sketch: Read the second field of the settings record.
theorem settingsPlan_radius (ell : ℕ) :
    (settingsPlan ell).value.radius = 2 ^ (149 * ell) := by rw [settingsPlan_value]

/-- Halving count is uniform at the scale-bit count. -/
-- Sketch: Read the third field of the settings record.
theorem settingsPlan_steps (ell : ℕ) :
    (settingsPlan ell).value.steps = 149 * ell + 1 := by rw [settingsPlan_value]

end BlockFlow.Impl.GridExit
