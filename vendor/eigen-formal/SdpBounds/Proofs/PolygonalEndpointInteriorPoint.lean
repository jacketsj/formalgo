import SdpBounds.Proofs.PolygonalEndpointSectorWedge
import SdpBounds.Proofs.PolygonalRawConvexity

/-!
# A strict interior direction in every endpoint sector

The fixed interior point of each literal polygon lies strictly between the
two boundary rays of each of its endpoint sectors.  It is used to split a
possibly straight (`π`-angle) sector into two nondegenerate triangles.
-/

namespace SdpBounds
namespace PolygonalEndpointInteriorPoint

open PolygonalEndpointDevelopment
open PolygonalEndpointCombinatorics
open PolygonalEndpointAngles
open PolygonalEndpointGeometry
open PolygonalEndpointLink
open PolygonalEndpointOrientation
open PolygonalEndpointOrientedCycle
open PolygonalEndpointSectorSupport
open PolygonalEndpointSectorWedge
open PolygonalEndpointConeTransition
open PolygonalRawConvexity

variable {G : Multigraph}

theorem rayCrossAt_rawInteriorPoint
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    rayCrossAt B p (rawInteriorPoint B (rawPoint B p)) =
      interiorCross B p := by
  unfold rayCrossAt interiorCross
  rw [rawCoord_rawInteriorPoint]

/-- In the positive initial-ray frame, the polygon interior has strictly
positive imaginary coordinate. -/
theorem developedInterior_im_pos
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    0 <
      (rayAngularCoord B
        (developedOrientedRay B
          (actualRegularity B) u i).1.2.1
        (rawInteriorPoint B
          (developedOrientedRay B
            (actualRegularity B) u i).1.1.1)).im := by
  let p : EndpointFlag B :=
    (developedOrientedRay B
      (actualRegularity B) u i).1.2.1
  have hp : rayOrientation B p = true :=
    (developedOrientedRay B
      (actualRegularity B) u i).property
  have hcross : 0 < interiorCross B p :=
    (interiorCross_pos_iff_orientation B p).mpr hp
  have heq :=
    rayCrossAt_eq_norm_mul_im_rayAngularCoord B p
      (rawInteriorPoint B (rawPoint B p))
  rw [rayCrossAt_rawInteriorPoint B p] at heq
  have hnorm :
      0 < ‖rayDerivative B p‖ :=
    norm_pos_iff.mpr (rayDerivative_ne_zero B p)
  have hpraw :
      rawPoint B p =
        (developedOrientedRay B
          (actualRegularity B) u i).1.1.1 :=
    (developedOrientedRay B
      (actualRegularity B) u i).1.2.property
  dsimp only [p] at heq hnorm hcross ⊢
  rw [hpraw] at heq
  nlinarith

/-- In the terminal-ray frame, the same polygon interior has strictly
negative imaginary coordinate. -/
theorem developedInterior_turn_im_neg
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    (rayAngularCoord B
      (turnRay B (actualRegularity B)
        (developedOrientedRay B
          (actualRegularity B) u i).1).2.1
      (rawInteriorPoint B
        (developedOrientedRay B
          (actualRegularity B) u i).1.1.1)).im < 0 := by
  let r : VertexRay B u :=
    (developedOrientedRay B
      (actualRegularity B) u i).1
  let q : EndpointFlag B :=
    (turnRay B (actualRegularity B) r).2.1
  have hq : rayOrientation B q = false := by
    change vertexRayOrientation B
      (turnRay B (actualRegularity B) r) = false
    rw [vertexRayOrientation_turnRay]
    have hr :
        vertexRayOrientation B r = true :=
      (developedOrientedRay B
        (actualRegularity B) u i).property
    rw [hr]
    rfl
  have hcross : interiorCross B q < 0 :=
    (interiorCross_neg_iff_orientation_false B q).mpr hq
  have heq :=
    rayCrossAt_eq_norm_mul_im_rayAngularCoord B q
      (rawInteriorPoint B (rawPoint B q))
  rw [rayCrossAt_rawInteriorPoint B q] at heq
  have hnorm :
      0 < ‖rayDerivative B q‖ :=
    norm_pos_iff.mpr (rayDerivative_ne_zero B q)
  have hraw :
      rawPoint B q =
        (developedOrientedRay B
          (actualRegularity B) u i).1.1.1 := by
    exact (rawPoint_turn_eq B (actualRegularity B) r).trans
      (developedOrientedRay B
        (actualRegularity B) u i).1.2.property
  dsimp only [q, r] at heq hnorm hcross ⊢
  rw [hraw] at heq
  nlinarith

/-- The principal argument of the fixed polygon interior is strictly
between the two developed boundary angles. -/
theorem developedInterior_arg_mem_Ioo
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    Complex.arg
        (rayAngularCoord B
          (developedOrientedRay B
            (actualRegularity B) u i).1.2.1
          (rawInteriorPoint B
            (developedOrientedRay B
              (actualRegularity B) u i).1.1.1)) ∈
      Set.Ioo 0 (developedDirectedAngle B u i) := by
  let r : VertexRay B u :=
    (developedOrientedRay B
      (actualRegularity B) u i).1
  let q := turnRay B (actualRegularity B) r
  let x :=
    rawInteriorPoint B
      (developedOrientedRay B
        (actualRegularity B) u i).1.1.1
  let z : ℂ := rayAngularCoord B r.2.1 x
  let zq : ℂ := rayAngularCoord B q.2.1 x
  let θ : ℝ := developedDirectedAngle B u i
  have hzIm : 0 < z.im :=
    developedInterior_im_pos B u i
  have hqIm : zq.im < 0 :=
    developedInterior_turn_im_neg B u i
  have hargBounds :=
    developedRay_arg_mem B u i x
      (rawCellIndex_rawInteriorPoint B
        (developedOrientedRay B
          (actualRegularity B) u i).1.1.1)
  have hargPos : 0 < Complex.arg z := by
    have hnonneg :
        0 ≤ Complex.arg z :=
      Complex.arg_nonneg_iff.mpr hzIm.le
    apply lt_of_le_of_ne hnonneg
    intro hzero
    have himzero :
        z.im = 0 :=
      (Complex.arg_eq_zero_iff.mp hzero.symm).2
    linarith
  refine ⟨hargPos, ?_⟩
  have hargLe : Complex.arg z ≤ θ :=
    hargBounds.2
  apply lt_of_le_of_ne hargLe
  intro heq
  have hrel :
      z = zq * Complex.exp (Complex.I * (θ : ℝ)) := by
    have h :=
      rayAngularCoord_eq_turn_mul_sectorUnitRatio
        B (actualRegularity B) r x
    rw [sectorUnitRatio_eq_exp] at h
    exact h
  have hqeq :
      zq = z * Complex.exp (-Complex.I * (θ : ℝ)) := by
    rw [hrel]
    rw [mul_assoc, ← Complex.exp_add]
    convert (mul_one zq).symm using 1 <;> simp <;> ring
  have hpolar :
      z =
        (‖z‖ : ℂ) *
          Complex.exp (Complex.I * (θ : ℝ)) := by
    rw [← heq]
    rw [mul_comm Complex.I]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  have hqreal : zq = (‖z‖ : ℂ) := by
    rw [hqeq, hpolar, mul_assoc, ← Complex.exp_add]
    simp
  rw [hqreal] at hqIm
  simp at hqIm

end PolygonalEndpointInteriorPoint
end SdpBounds
