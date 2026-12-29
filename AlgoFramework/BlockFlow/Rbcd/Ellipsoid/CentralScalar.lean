import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Central-cut ellipsoid geometry

Paper §5.2: the exact ellipsoid update separates the cut-normal
direction and its orthogonal complement. This scalar inequality
is the two-coordinate quadratic estimate behind containment in
every dimension at least two. -/
namespace BlockFlow.Rbcd.Ellipsoid

/-- New parallel radius for a unit starting ball. -/
noncomputable def parallel (d : ℝ) : ℝ := d / (d + 1)

/-- New perpendicular radius for a unit starting ball. -/
noncomputable def perpendicular (d : ℝ) : ℝ := d / Real.sqrt (d ^ 2 - 1)

-- Sketch: The product of the two nonpositive endpoint factors
-- r and (minus) r+1 is nonpositive on the retained half ball.
-- Expanding the new quadratic form leaves precisely that term.
theorem central_quadratic {d r s : ℝ} (hd : 2 ≤ d)
    (hr : -1 ≤ r) (hr0 : r ≤ 0) (hs : s ≤ 1 - r ^ 2) :
    (((d + 1) * r + 1) ^ 2 + (d ^ 2 - 1) * s) / d ^ 2 ≤ 1 := by
  have hpos : 0 < d ^ 2 := by positivity
  have hcoef : 0 ≤ d ^ 2 - 1 := by nlinarith
  apply (div_le_iff₀ hpos).2
  have hm := mul_le_mul_of_nonneg_left hs hcoef
  have hn : 2 * (d + 1) * (r * (r + 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (mul_nonpos_of_nonpos_of_nonneg hr0 (by linarith))
  calc
    _ ≤ ((d + 1) * r + 1) ^ 2 + (d ^ 2 - 1) * (1 - r ^ 2) := by linarith
    _ = d ^ 2 + 2 * (d + 1) * (r * (r + 1)) := by ring
    _ ≤ 1 * d ^ 2 := by linarith

-- Sketch: The normal and perpendicular eigenvalues of the new
-- shape are exactly the squares of these two radii.
theorem parallel_sq {d : ℝ} (hd : 2 ≤ d) :
    parallel d ^ 2 = d ^ 2 / (d ^ 2 - 1) * (1 - 2 / (d + 1)) := by
  unfold parallel
  have h₁ : d + 1 ≠ 0 := by linarith
  have h₂ : d ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp
  ring

theorem perpendicular_sq {d : ℝ} (hd : 2 ≤ d) :
    perpendicular d ^ 2 = d ^ 2 / (d ^ 2 - 1) := by
  unfold perpendicular
  rw [div_pow, Real.sq_sqrt (by nlinarith : 0 ≤ d ^ 2 - 1)]

end BlockFlow.Rbcd.Ellipsoid
