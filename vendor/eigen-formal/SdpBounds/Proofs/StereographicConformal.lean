import SdpBounds.Proofs.StandardSphere
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Differential conformality of the normalized stereographic map

The standard projective-line model in `StandardSphere` is built from an
isometry followed by `stereoInvFun`.  This file records the full derivative
of its ambient rational formula and proves directly that, on the equatorial
hyperplane, the derivative multiplies every squared norm by the same scalar.
-/

open scoped RealInnerProductSpace

namespace SdpBounds
namespace StereographicConformal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Differential of `stereoInvFunAux v` at `w`, written pointwise. -/
noncomputable def stereoDerivative (v w h : E) : E :=
  let d := ‖w‖ ^ 2 + 4
  (4 / d) • h +
    (-8 * inner ℝ w h / d ^ 2) • w +
    (16 * inner ℝ w h / d ^ 2) • v

/-- The differential bundled as a continuous linear map. -/
noncomputable def stereoDerivativeCLM (v w : E) : E →L[ℝ] E :=
  let d := ‖w‖ ^ 2 + 4
  (4 / d) • ContinuousLinearMap.id ℝ E +
    (-8 / d ^ 2) • InnerProductSpace.rankOne ℝ w w +
    (16 / d ^ 2) • InnerProductSpace.rankOne ℝ v w

@[simp] theorem stereoDerivativeCLM_apply (v w h : E) :
    stereoDerivativeCLM v w h = stereoDerivative v w h := by
  unfold stereoDerivativeCLM stereoDerivative
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.rankOne_def,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  module

/-- The displayed linear map is the actual Fréchet derivative of mathlib's
ambient stereographic-inverse formula. -/
theorem hasFDerivAt_stereoInvFunAux (v w : E) :
    HasFDerivAt (stereoInvFunAux v)
      (stereoDerivativeCLM v w) w := by
  let s : E → ℝ := fun x => ‖x‖ ^ 2
  let q : E → ℝ := fun x => (s x + 4)⁻¹
  let N : E → E :=
    fun x => (4 : ℝ) • x + (s x - 4) • v
  have hs :
      HasFDerivAt s (2 • innerSL ℝ w) w := by
    exact (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have hden :
      HasFDerivAt (fun x => s x + 4)
        (2 • innerSL ℝ w) w :=
    hs.add_const 4
  have hd : s w + 4 ≠ 0 := by
    dsimp only [s]
    positivity
  have hq :=
    (hasFDerivAt_inv hd).comp w hden
  have hfour :
      HasFDerivAt (fun x : E => (4 : ℝ) • x)
        ((4 : ℝ) • ContinuousLinearMap.id ℝ E) w := by
    exact (hasFDerivAt_id (x := w)).const_smul 4
  have hsecond :
      HasFDerivAt (fun x : E => (s x - 4) • v)
        ((2 • innerSL ℝ w).smulRight v) w := by
    simpa using (hs.sub_const 4).smul_const v
  have hN :
      HasFDerivAt N
        ((4 : ℝ) • ContinuousLinearMap.id ℝ E +
          (2 • innerSL ℝ w).smulRight v) w :=
    hfour.add hsecond
  have hraw := hq.smul hN
  change HasFDerivAt (fun x => q x • N x) _ w at hraw
  have heq : (fun x => q x • N x) = stereoInvFunAux v := by
    funext x
    rfl
  rw [heq] at hraw
  convert hraw using 1
  ext h
  simp only [ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, smul_add, smul_smul,
    stereoDerivativeCLM_apply]
  unfold stereoDerivative
  dsimp only [q, N, s]
  have hd : ‖w‖ ^ 2 + 4 ≠ 0 := by positivity
  simp only [Function.comp_apply]
  simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.smul_apply, innerSL_apply_apply]
  simp only [smul_add, smul_smul]
  have hA :
      4 / (‖w‖ ^ 2 + 4) =
        (‖w‖ ^ 2 + 4)⁻¹ * 4 := by
    simp only [div_eq_mul_inv]
    ring
  have hB :
      -8 * inner ℝ w h / (‖w‖ ^ 2 + 4) ^ 2 =
        ((2 : ℝ) • inner ℝ w h) •
            -((‖w‖ ^ 2 + 4) ^ 2)⁻¹ * 4 := by
    simp only [div_eq_mul_inv, smul_eq_mul]
    ring
  have hC :
      16 * inner ℝ w h / (‖w‖ ^ 2 + 4) ^ 2 =
        ((‖w‖ ^ 2 + 4)⁻¹ * 2) • inner ℝ w h +
          ((2 : ℝ) • inner ℝ w h) •
            -((‖w‖ ^ 2 + 4) ^ 2)⁻¹ * (‖w‖ ^ 2 - 4) := by
    simp only [div_eq_mul_inv, smul_eq_mul, ← inv_pow]
    calc
      16 * inner ℝ w h * (‖w‖ ^ 2 + 4)⁻¹ ^ 2 =
          (‖w‖ ^ 2 + 4)⁻¹ * 2 * inner ℝ w h *
              ((‖w‖ ^ 2 + 4) * (‖w‖ ^ 2 + 4)⁻¹) +
            (2 * inner ℝ w h) * (-(‖w‖ ^ 2 + 4)⁻¹ ^ 2) *
              (‖w‖ ^ 2 - 4) := by ring
      _ = (‖w‖ ^ 2 + 4)⁻¹ * 2 * inner ℝ w h +
            (2 * inner ℝ w h) * (-(‖w‖ ^ 2 + 4)⁻¹ ^ 2) *
              (‖w‖ ^ 2 - 4) := by
        rw [mul_inv_cancel₀ hd]
        ring
  rw [hA, hB, hC]
  module

/-- On the hyperplane orthogonal to the unit north pole, stereographic
inverse is conformal with squared scale `16 / (‖w‖² + 4)²`. -/
theorem norm_sq_stereoDerivative
    {v w h : E}
    (hv : ‖v‖ = 1)
    (hw : inner ℝ v w = 0)
    (hh : inner ℝ v h = 0) :
    ‖stereoDerivative v w h‖ ^ 2 =
      (4 / (‖w‖ ^ 2 + 4)) ^ 2 * ‖h‖ ^ 2 := by
  let s : ℝ := ‖w‖ ^ 2
  let H : ℝ := inner ℝ w h
  let d : ℝ := s + 4
  have hd : d ≠ 0 := by
    dsimp only [d, s]
    positivity
  have hwv : inner ℝ w v = 0 := by
    rw [real_inner_comm]
    exact hw
  have hhv : inner ℝ h v = 0 := by
    rw [real_inner_comm]
    exact hh
  have hhw : inner ℝ h w = H := by
    rw [real_inner_comm]
  have hvsq : ‖v‖ ^ 2 = 1 := by rw [hv]; norm_num
  have hwsq : ‖w‖ ^ 2 = s := rfl
  change
    ‖(4 / d) • h + (-8 * H / d ^ 2) • w +
        (16 * H / d ^ 2) • v‖ ^ 2 =
      (4 / d) ^ 2 * ‖h‖ ^ 2
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, mul_pow, sq_abs, hw, hwv, hh, hhv,
    hhw, hwsq, zero_mul, mul_zero, add_zero, hvsq, one_mul, mul_one]
  field_simp [hd]
  dsimp only [d]
  ring

/-- Derivative formula and its conformal norm factor in one statement. -/
theorem hasFDerivAt_stereoInvFunAux_conformal
    {v w h : E}
    (hv : ‖v‖ = 1)
    (hw : inner ℝ v w = 0)
    (hh : inner ℝ v h = 0) :
    HasFDerivAt (stereoInvFunAux v)
        (stereoDerivativeCLM v w) w ∧
      ‖stereoDerivativeCLM v w h‖ ^ 2 =
        (4 / (‖w‖ ^ 2 + 4)) ^ 2 * ‖h‖ ^ 2 := by
  exact ⟨hasFDerivAt_stereoInvFunAux v w, by
    rw [stereoDerivativeCLM_apply]
    exact norm_sq_stereoDerivative hv hw hh⟩

namespace StandardChart

open Jacobians
open StandardSphere

/-- The real-linear isometric inclusion of the affine complex chart into
the ambient three-dimensional Euclidean space. -/
noncomputable def complexToAmbientCLM : ℂ →L[ℝ] Sphere3 :=
  (ℝ ∙ north)ᗮ.subtypeL.comp
    complexHyperplaneIsometry.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem complexToAmbientCLM_apply (z : ℂ) :
    complexToAmbientCLM z = (complexToHyperplane z : Sphere3) := by
  rfl

@[simp] theorem norm_complexToAmbientCLM (z : ℂ) :
    ‖complexToAmbientCLM z‖ = ‖z‖ := by
  rw [complexToAmbientCLM_apply]
  exact norm_complexToHyperplane z

/-- The affine-chart differential of the normalized projective-line sphere
map. -/
noncomputable def derivative (z : ℂ) : ℂ →L[ℝ] Sphere3 :=
  (stereoDerivativeCLM north
    (complexToHyperplane z : Sphere3)).comp complexToAmbientCLM

/-- The normalized sphere vector, in its finite complex chart, has the
displayed Fréchet derivative. -/
theorem hasFDerivAt_vector_coe (z : ℂ) :
    HasFDerivAt
      (fun w : ℂ => StandardSphere.vector (w : RiemannSphere))
      (derivative z) z := by
  have hinner :
      HasFDerivAt (fun w : ℂ => complexToAmbientCLM w)
        complexToAmbientCLM z :=
    complexToAmbientCLM.hasFDerivAt
  have houter :=
    hasFDerivAt_stereoInvFunAux north
      (complexToHyperplane z : Sphere3)
  have hcomp := houter.comp z hinner
  simp_rw [StandardSphere.vector_coe, ← complexToAmbientCLM_apply]
  exact hcomp

/-- The affine chart is conformal, with the exact stereographic scale. -/
theorem norm_sq_derivative (z h : ℂ) :
    ‖derivative z h‖ ^ 2 =
      (4 / (‖z‖ ^ 2 + 4)) ^ 2 * ‖h‖ ^ 2 := by
  let w : (ℝ ∙ north)ᗮ := complexToHyperplane z
  let k : (ℝ ∙ north)ᗮ := complexHyperplaneIsometry h
  have hw : inner ℝ north (w : Sphere3) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  have hk : inner ℝ north (k : Sphere3) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp k.property
  have hconf :=
    norm_sq_stereoDerivative (v := north) (w := (w : Sphere3))
      (h := (k : Sphere3)) norm_north hw hk
  have hw_norm : ‖(w : Sphere3)‖ = ‖z‖ := by
    exact norm_complexToHyperplane z
  have hk_norm : ‖(k : Sphere3)‖ = ‖h‖ := by
    exact complexHyperplaneIsometry.norm_map h
  unfold derivative
  rw [ContinuousLinearMap.comp_apply, stereoDerivativeCLM_apply]
  change
    ‖stereoDerivative north
        (complexToHyperplane z : Sphere3)
        (complexToAmbientCLM h)‖ ^ 2 =
      (4 / (‖z‖ ^ 2 + 4)) ^ 2 * ‖h‖ ^ 2
  rw [show complexToAmbientCLM h = (k : Sphere3) by rfl]
  rw [show (complexToHyperplane z : Sphere3) = (w : Sphere3) by rfl]
  rw [hconf]
  rw [hw_norm, hk_norm]

/-- Derivative formula and conformal scale for the standard finite chart. -/
theorem hasFDerivAt_vector_coe_conformal (z h : ℂ) :
    HasFDerivAt
        (fun w : ℂ => StandardSphere.vector (w : RiemannSphere))
        (derivative z) z ∧
      ‖derivative z h‖ ^ 2 =
        (4 / (‖z‖ ^ 2 + 4)) ^ 2 * ‖h‖ ^ 2 :=
  ⟨hasFDerivAt_vector_coe z, norm_sq_derivative z h⟩

end StandardChart

end StereographicConformal
end SdpBounds
