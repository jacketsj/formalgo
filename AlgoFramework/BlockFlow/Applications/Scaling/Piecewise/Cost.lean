import BlockFlow.Applications.Scaling.Piecewise.Calculus
import BlockFlow.Gen.Curvature.General
import BlockFlow.Core.Problem

/-! # Exact clipped composition with a C¹ base

The base is continuous on the nonnegative orthant, convex and
nonnegative there, and continuously differentiable on its open
interior. Tangent clipping preserves these requirements.
-/
namespace BlockFlow.Applications.Scaling.Piecewise

open Gen.Curvature

variable {J : ℕ}

noncomputable def normalized (F : (Fin J → ℝ) → ℝ) (r : ℝ) (x : Fin J → ℝ) : ℝ :=
  F x/r

noncomputable def cost (F : (Fin J → ℝ) → ℝ) (p : ℕ) (r : ℝ) (x : Fin J → ℝ) : ℝ :=
  clipped p (normalized F r x)

theorem normalized_convex {F : (Fin J → ℝ) → ℝ} {r : ℝ} (hr : 0 < r)
    (hF : ConvexOn ℝ (Nonneg J) F) :
    ConvexOn ℝ (Nonneg J) (normalized F r) := by
  rw [show normalized F r = (fun x => r⁻¹ * F x) by funext x; exact div_eq_inv_mul _ _]
  simpa only [smul_eq_mul] using hF.smul (inv_nonneg.mpr hr.le)

theorem cost_nonneg {F : (Fin J → ℝ) → ℝ} (p : ℕ) {r : ℝ} (hr : 0 < r)
    (hn : ∀ x ∈ Nonneg J, 0 ≤ F x) {x : Fin J → ℝ} (hx : x ∈ Nonneg J) :
    0 ≤ cost F p r x := clipped_nonneg p (div_nonneg (hn x hx) hr.le)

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
  exact ((monotone_clipped p) (hnon _ hxy) hsum (hU.2 hx hy ha hb hab)).trans
    ((convex_clipped p).2 (hnon x hx) (hnon y hy) ha hb hab)

theorem cost_continuous {F : (Fin J → ℝ) → ℝ} (p : ℕ) (r : ℝ)
    (hF : ContinuousOn F (Nonneg J)) : ContinuousOn (cost F p r) (Nonneg J) :=
  (contDiff_clipped p).continuous.comp_continuousOn (hF.div_const r)

theorem cost_c1 {F : (Fin J → ℝ) → ℝ} (p : ℕ) (r : ℝ)
    (hF : ContDiffOn ℝ 1 F posOrthant) : ContDiffOn ℝ 1 (cost F p r) posOrthant :=
  (contDiff_clipped p).comp_contDiffOn (hF.div_const r)

end BlockFlow.Applications.Scaling.Piecewise
