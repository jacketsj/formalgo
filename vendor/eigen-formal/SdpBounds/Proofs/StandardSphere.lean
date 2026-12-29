import Jacobians.ProjectiveLine
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# A conformally normalized projective-line sphere model

`RiemannSphere.homeoSphere` is intentionally only a topological
homeomorphism: internally it may choose an arbitrary real linear
equivalence before stereographic projection.  Energy calculations require
an isometric, hence conformal, normalization.  This file fixes the north
pole in `EuclideanSpace ℝ (Fin 3)` and constructs the real-linear isometry
`ℂ ≃ₗᵢ[ℝ] (ℝ north)ᗮ` explicitly from real and imaginary coordinates.
Composing its one-point extension with stereographic projection gives the
canonical sphere model to be used by the SDP proof.
-/

open scoped RealInnerProductSpace

namespace SdpBounds
namespace StandardSphere

open Jacobians

abbrev Sphere3 := EuclideanSpace ℝ (Fin 3)

/-- The chosen north pole. -/
noncomputable def north : Sphere3 := !₂[0, 0, 1]

@[simp] theorem north_apply_zero : north 0 = 0 := rfl
@[simp] theorem north_apply_one : north 1 = 0 := rfl
@[simp] theorem north_apply_two : north 2 = 1 := rfl

theorem norm_north : ‖north‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [north, Fin.sum_univ_succ]

/-- Complex coordinates embedded as the equatorial hyperplane. -/
noncomputable def complexToHyperplane (z : ℂ) :
    (ℝ ∙ north)ᗮ :=
  ⟨!₂[z.re, z.im, 0], by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [north, PiLp.inner_apply, Fin.sum_univ_succ]⟩

@[simp] theorem complexToHyperplane_apply_zero (z : ℂ) :
    (complexToHyperplane z : Sphere3) 0 = z.re := rfl

@[simp] theorem complexToHyperplane_apply_one (z : ℂ) :
    (complexToHyperplane z : Sphere3) 1 = z.im := rfl

@[simp] theorem complexToHyperplane_apply_two (z : ℂ) :
    (complexToHyperplane z : Sphere3) 2 = 0 := rfl

/-- Reading the first two real coordinates of the equatorial hyperplane as
a complex number. -/
noncomputable def hyperplaneToComplex
    (x : (ℝ ∙ north)ᗮ) : ℂ :=
  ⟨(x : Sphere3) 0, (x : Sphere3) 1⟩

private theorem hyperplane_apply_two_eq_zero
    (x : (ℝ ∙ north)ᗮ) :
    (x : Sphere3) 2 = 0 := by
  have hx :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property)
  simpa [north, PiLp.inner_apply, Fin.sum_univ_succ] using hx

/-- The coordinate maps are mutually inverse. -/
theorem complexToHyperplane_leftInverse :
    Function.LeftInverse hyperplaneToComplex complexToHyperplane := by
  intro z
  apply Complex.ext <;> rfl

/-- The coordinate maps are mutually inverse. -/
theorem complexToHyperplane_rightInverse :
    Function.RightInverse hyperplaneToComplex complexToHyperplane := by
  intro x
  apply Subtype.ext
  ext i
  fin_cases i
  · rfl
  · rfl
  · simpa using (hyperplane_apply_two_eq_zero x).symm

/-- The explicit real-linear equivalence from the complex plane to the
equatorial hyperplane. -/
noncomputable def complexHyperplaneLinearEquiv :
    ℂ ≃ₗ[ℝ] (ℝ ∙ north)ᗮ where
  toFun := complexToHyperplane
  invFun := hyperplaneToComplex
  left_inv := complexToHyperplane_leftInverse
  right_inv := complexToHyperplane_rightInverse
  map_add' z w := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [complexToHyperplane]
  map_smul' r z := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [complexToHyperplane]

/-- The explicit coordinate equivalence preserves the Euclidean norm. -/
theorem norm_complexToHyperplane (z : ℂ) :
    ‖complexToHyperplane z‖ = ‖z‖ := by
  change ‖(complexToHyperplane z : Sphere3)‖ = ‖z‖
  rw [EuclideanSpace.norm_eq, Complex.norm_def]
  simp [complexToHyperplane, Fin.sum_univ_succ, Complex.normSq_apply]
  ring_nf

/-- Isometric equatorial coordinates.  This is the normalization missing
from a merely topological projective-line/sphere homeomorphism. -/
noncomputable def complexHyperplaneIsometry :
    ℂ ≃ₗᵢ[ℝ] (ℝ ∙ north)ᗮ where
  toLinearEquiv := complexHyperplaneLinearEquiv
  norm_map' := norm_complexToHyperplane

/-- Canonical conformally normalized identification of the projective line
with the unit sphere. -/
noncomputable def homeomorph :
    RiemannSphere ≃ₜ Metric.sphere (0 : Sphere3) 1 :=
  complexHyperplaneIsometry.toHomeomorph.onePointCongr.trans
    (onePointHyperplaneHomeoUnitSphere norm_north)

/-- The underlying unit vector. -/
noncomputable def vector (w : RiemannSphere) : Sphere3 :=
  (homeomorph w : Sphere3)

@[simp] theorem vector_coe (z : ℂ) :
    vector (z : RiemannSphere) =
      stereoInvFunAux north (complexToHyperplane z : Sphere3) := by
  rfl

@[simp] theorem vector_infty :
    vector (OnePoint.infty : RiemannSphere) = north := by
  rfl

theorem continuous_vector : Continuous vector :=
  continuous_subtype_val.comp homeomorph.continuous

theorem vector_injective : Function.Injective vector := by
  intro x y h
  apply homeomorph.injective
  exact Subtype.ext h

@[simp] theorem norm_vector (w : RiemannSphere) :
    ‖vector w‖ = 1 := by
  simpa only [vector, Metric.mem_sphere, dist_zero_right] using
    (homeomorph w).property

end StandardSphere
end SdpBounds
