import BlockFlow.Applications.Scaling.SmoothClip.Calculus
import BlockFlow.Gen.Curvature
import BlockFlow.Core.Problem

/-! # Scaled clipped costs with a convex nonnegative base

The base is a general load function, not necessarily linear.
Composing it with the quadratic clipping preserves closed-orthant
convexity, nonnegativity, continuity, and twice differentiability.
-/
namespace BlockFlow.Applications.Scaling.SmoothClip

variable {J : ℕ}

noncomputable def normalized (F : (Fin J → ℝ) → ℝ) (r : ℝ) (x : Fin J → ℝ) : ℝ :=
  F x / r

noncomputable def cost (F : (Fin J → ℝ) → ℝ) (p : ℕ) (r : ℝ) (x : Fin J → ℝ) : ℝ :=
  clip p (normalized F r x)

theorem normalized_convex {F : (Fin J → ℝ) → ℝ} {r : ℝ} (hr : 0 < r)
    (hF : ConvexOn ℝ (Nonneg J) F) :
    ConvexOn ℝ (Nonneg J) (normalized F r) := by
  rw [show normalized F r = (fun x => r⁻¹ * F x) by funext x; exact div_eq_inv_mul _ _]
  simpa only [smul_eq_mul] using hF.smul (inv_nonneg.mpr hr.le)

theorem cost_nonneg {F : (Fin J → ℝ) → ℝ} (p : ℕ) {r : ℝ} (hr : 0 < r)
    (hn : ∀ x ∈ Nonneg J, 0 ≤ F x) {x : Fin J → ℝ} (hx : x ∈ Nonneg J) :
    0 ≤ cost F p r x := nonneg p (div_nonneg (hn x hx) hr.le)

-- Sketch: First use convexity of the scaled inner cost. The
-- outer clipping is monotone on nonnegative values, and its own
-- convexity then bounds the weighted outer values.
theorem cost_convex {F : (Fin J → ℝ) → ℝ} (p : ℕ) {r : ℝ} (hr : 0 < r)
    (hn : ∀ x ∈ Nonneg J, 0 ≤ F x) (hF : ConvexOn ℝ (Nonneg J) F) :
    ConvexOn ℝ (Nonneg J) (cost F p r) := by
  let U := normalized F r
  have hU := normalized_convex hr hF
  have hnon (x : Fin J → ℝ) (hx : x ∈ Nonneg J) : 0 ≤ U x := div_nonneg (hn x hx) hr.le
  refine ⟨hF.1,?_⟩
  intro x hx y hy a b ha hb hab
  have hxy := hF.1 hx hy ha hb hab
  have hsum : 0 ≤ a*U x+b*U y := add_nonneg (mul_nonneg ha (hnon x hx))
    (mul_nonneg hb (hnon y hy))
  exact ((monotone p) (hnon _ hxy) hsum (hU.2 hx hy ha hb hab)).trans
    ((convex p).2 (hnon x hx) (hnon y hy) ha hb hab)

theorem cost_contDiff {F : (Fin J → ℝ) → ℝ} (p : ℕ) (r : ℝ)
    (hF : ContDiffOn ℝ 2 F (Nonneg J)) :
    ContDiffOn ℝ 2 (cost F p r) (Nonneg J) :=
  (contDiff_clip p).comp_contDiffOn (hF.div_const r)

end BlockFlow.Applications.Scaling.SmoothClip
