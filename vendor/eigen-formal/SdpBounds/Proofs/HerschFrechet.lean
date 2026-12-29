import SdpBounds.Proofs.HerschConformal

/-!
# Fréchet derivative of the Hersch transformation

`HerschConformal` computed directional derivatives along affine lines.  For
cellwise chain rules and energy bookkeeping we also need the bundled
Fréchet derivative.  This file proves the ambient rational derivative,
identifies its pointwise action with the earlier formula, and records the
exact conformal norm identity after composition with an arbitrary
unit-sphere-valued differentiable map.
-/

open scoped RealInnerProductSpace

namespace SdpBounds
namespace Hersch

open Multigraph
open Filter Topology

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The derivative of `numer a` in the sphere variable. -/
noncomputable def numerDerivativeCLM (a : E) : E →L[ℝ] E :=
  (1 - normSq a) • ContinuousLinearMap.id ℝ E +
    (2 • innerSL ℝ a).smulRight a

@[simp] theorem numerDerivativeCLM_apply (a h : E) :
    numerDerivativeCLM a h = numerDerivative a h := by
  unfold numerDerivativeCLM numerDerivative
  simp only [ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  module

/-- The ambient quotient-rule derivative of `transform a` at `x`. -/
noncomputable def rawTransformDerivativeCLM
    (a x : E) : E →L[ℝ] E :=
  ((-((denom a x)⁻¹ ^ 2)) • (2 • innerSL ℝ a)).smulRight
      (numer a x) +
    (denom a x)⁻¹ • numerDerivativeCLM a

@[simp] theorem rawTransformDerivativeCLM_apply
    (a x h : E) :
    rawTransformDerivativeCLM a x h =
      rawTransformDerivative a x h := by
  unfold rawTransformDerivativeCLM rawTransformDerivative
  simp only [ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, numerDerivativeCLM_apply]
  rw [show (-(denom a x)⁻¹ * (2 * inner ℝ a h) *
        (denom a x)⁻¹) =
      -((denom a x)⁻¹ ^ 2) * (2 * inner ℝ a h) by
    ring]
  module

/-- The displayed continuous linear map is the genuine ambient Fréchet
derivative wherever the rational denominator is nonzero. -/
theorem hasFDerivAt_transform
    (a x : E) (hd : denom a x ≠ 0) :
    HasFDerivAt (transform a)
      (rawTransformDerivativeCLM a x) x := by
  have hinner :
      HasFDerivAt (fun z : E => inner ℝ a z)
        (innerSL ℝ a) x :=
    (innerSL ℝ a).hasFDerivAt
  have hden :
      HasFDerivAt (denom a)
        (2 • innerSL ℝ a) x := by
    have hfun : denom a = fun z : E => (1 + normSq a) + 2 * inner ℝ a z := by
      funext z; unfold denom; ring
    rw [hfun]
    exact ((hinner.const_mul 2).const_add (1 + normSq a)).congr_fderiv (by
      ext h
      simp only [ContinuousLinearMap.smul_apply,
        innerSL_apply_apply, two_smul])
  have hscalar :
      HasFDerivAt
        (fun z : E => 2 * (1 + inner ℝ a z))
        (2 • innerSL ℝ a) x :=
    ((hinner.const_add 1).const_mul 2).congr_fderiv (by
      ext h
      simp only [ContinuousLinearMap.smul_apply,
        innerSL_apply_apply, two_smul])
  have hfirst :
      HasFDerivAt
        (fun z : E => (1 - normSq a) • z)
        ((1 - normSq a) • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id (x := x)).const_smul (1 - normSq a)
  have hsecond :
      HasFDerivAt
        (fun z : E => (2 * (1 + inner ℝ a z)) • a)
        ((2 • innerSL ℝ a).smulRight a) x :=
    hscalar.smul_const a
  have hnum :
      HasFDerivAt (numer a) (numerDerivativeCLM a) x := by
    unfold numer numerDerivativeCLM
    exact hfirst.add hsecond
  have hinv :=
    (hasFDerivAt_inv hd).comp x hden
  have hprod := hinv.smul hnum
  change
    HasFDerivAt
      (fun z : E => (denom a z)⁻¹ • numer a z) _ x at hprod
  change HasFDerivAt (transform a) _ x
  refine hprod.congr_fderiv ?_
  ext h
  simp only [rawTransformDerivativeCLM,
    ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply,
    innerSL_apply_apply, Function.comp_apply]
  have hpow :
      -(denom a x ^ 2)⁻¹ =
        -((denom a x)⁻¹ ^ 2) := by
    rw [inv_pow]
  rw [hpow]
  module

/-- On the unit sphere the denominator is automatically nonzero, so the
ambient Fréchet derivative is available without a separate side
condition. -/
theorem hasFDerivAt_transform_of_unit
    {a x : E} (ha : normSq a < 1) (hx : normSq x = 1) :
    HasFDerivAt (transform a)
      (rawTransformDerivativeCLM a x) x :=
  hasFDerivAt_transform a x
    (ne_of_gt (denom_pos ha hx))

/-- The derivative of a differentiable map whose squared norm is locally
constant one is tangent to the sphere. -/
theorem inner_fderiv_eq_zero_of_unit
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → E} {f' : V →L[ℝ] E} {x : V}
    (hf : HasFDerivAt f f' x)
    (hunit : ∀ᶠ y in 𝓝 x, normSq (f y) = 1)
    (v : V) :
    inner ℝ (f x) (f' v) = 0 := by
  have hnorm :
      HasFDerivAt (fun y : V => normSq (f y))
        (((2 : ℕ) • innerSL ℝ (f x)).comp f') x := by
    simpa only [normSq, Function.comp_def] using
      (hasStrictFDerivAt_norm_sq (f x)).hasFDerivAt.comp x hf
  have heq :
      (fun y : V => normSq (f y)) =ᶠ[𝓝 x]
        fun _y : V => (1 : ℝ) :=
    hunit
  have hzero :
      HasFDerivAt (fun _y : V => (1 : ℝ)) 0 x :=
    hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x
  have hderiv :
      (((2 : ℕ) • innerSL ℝ (f x)).comp f') = 0 := by
    exact (hnorm.congr_of_eventuallyEq heq.symm).unique hzero
  have happ := congrArg (fun L : V →L[ℝ] ℝ => L v) hderiv
  simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply, two_nsmul,
    ContinuousLinearMap.add_apply, innerSL_apply_apply] at happ
  linarith

/-- Complete chain rule and exact conformal scale for a differentiable
unit-sphere-valued map. -/
theorem hasFDerivAt_transform_comp_conformal
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → E} {f' : V →L[ℝ] E} {x : V}
    {a : E}
    (ha : normSq a < 1)
    (hf : HasFDerivAt f f' x)
    (hunit : ∀ᶠ y in 𝓝 x, normSq (f y) = 1)
    (v : V) :
    HasFDerivAt (transform a ∘ f)
        ((rawTransformDerivativeCLM a (f x)).comp f') x ∧
      normSq
          ((rawTransformDerivativeCLM a (f x)).comp f' v) =
        ((1 - normSq a) / denom a (f x)) ^ 2 *
          normSq (f' v) := by
  have hx : normSq (f x) = 1 :=
    hunit.self_of_nhds
  have htan :
      inner ℝ (f x) (f' v) = 0 :=
    inner_fderiv_eq_zero_of_unit hf hunit v
  constructor
  · exact (hasFDerivAt_transform_of_unit ha hx).comp x hf
  · rw [ContinuousLinearMap.comp_apply,
      rawTransformDerivativeCLM_apply,
      rawTransformDerivative_eq_tangent ha hx htan]
    exact normSq_tangentTransformDerivative ha hx htan

end Hersch
end SdpBounds
