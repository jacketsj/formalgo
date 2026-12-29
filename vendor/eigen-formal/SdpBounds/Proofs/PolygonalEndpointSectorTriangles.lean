import SdpBounds.Proofs.ComplexWedgeBarycentric
import SdpBounds.Proofs.PolygonalEndpointInteriorPoint
import SdpBounds.Proofs.PolygonalRawCellEmbedding
import SdpBounds.Proofs.PolygonalEndpointSideNeighborhood

/-!
# Nondegenerate triangles inside every endpoint sector

The initial side midpoint, a fixed strict polygon-interior point, and the
terminal side midpoint split each developed sector into two nondegenerate
triangles.  This supplies a uniform positive radial wedge inside the actual
raw polygon, not merely inside its tangent cone.
-/

namespace SdpBounds
namespace PolygonalEndpointSectorTriangles

open ComplexWedgeBarycentric
open PolygonalEndpointCombinatorics
open PolygonalEndpointConeTransition
open PolygonalEndpointDevelopment
open PolygonalEndpointGeometry
open PolygonalEndpointInteriorPoint
open PolygonalEndpointAngles
open PolygonalEndpointLink
open PolygonalEndpointOrientedCycle
open PolygonalEndpointSectorSupport
open PolygonalEndpointSideNeighborhood
open PolygonalRawCellEmbedding
open PolygonalRawConvexity
open PolygonalGlueClosed
open PolygonalSurfaceQuotient

variable {G : Multigraph}

noncomputable def initialRaw
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    RawCell B :=
  raySample B
    (developedOrientedRay B (actualRegularity B) u i).1.2.1

noncomputable def terminalRaw
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    RawCell B :=
  raySample B
    (turnRay B (actualRegularity B)
      (developedOrientedRay B
        (actualRegularity B) u i).1).2.1

noncomputable def interiorRaw
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    RawCell B :=
  rawInteriorPoint B
    (developedOrientedRay B
      (actualRegularity B) u i).1.1.1

noncomputable def initialVector
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) : ℂ :=
  rayAngularCoord B
    (developedOrientedRay B
      (actualRegularity B) u i).1.2.1
    (initialRaw B u i)

noncomputable def terminalVector
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) : ℂ :=
  rayAngularCoord B
    (developedOrientedRay B
      (actualRegularity B) u i).1.2.1
    (terminalRaw B u i)

noncomputable def interiorVector
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) : ℂ :=
  rayAngularCoord B
    (developedOrientedRay B
      (actualRegularity B) u i).1.2.1
    (interiorRaw B u i)

noncomputable def initialRadius
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) : ℝ :=
  normalizedSideRadius B
    (developedOrientedRay B
      (actualRegularity B) u i).1.2.1
    (glueMidpoint B
      (developedOrientedRay B
        (actualRegularity B) u i).1.2.1.1)

noncomputable def terminalRadius
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) : ℝ :=
  normalizedSideRadius B
    (turnRay B (actualRegularity B)
      (developedOrientedRay B
        (actualRegularity B) u i).1).2.1
    (glueMidpoint B
      (turnRay B (actualRegularity B)
        (developedOrientedRay B
          (actualRegularity B) u i).1).2.1.1)

theorem normalizedSideRadius_glueMidpoint_pos
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    0 <
      normalizedSideRadius B p
        (glueMidpoint B p.1) := by
  unfold normalizedSideRadius glueMidpoint
  have hL : 0 < glueLength B p.1 :=
    glueLength_pos B p.1
  have hD : 0 < ‖rayDerivative B p‖ :=
    norm_pos_iff.mpr (rayDerivative_ne_zero B p)
  cases h : p.2.2 <;>
    simp only [h, Bool.false_eq_true, if_false, if_true]
  · exact mul_pos (by linarith) hD
  · exact mul_pos (by linarith) hD

theorem initialRadius_pos
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    0 < initialRadius B u i :=
  normalizedSideRadius_glueMidpoint_pos B _

theorem terminalRadius_pos
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    0 < terminalRadius B u i :=
  normalizedSideRadius_glueMidpoint_pos B _

theorem initialVector_polar
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    initialVector B u i =
      (initialRadius B u i : ℂ) *
        Complex.exp ((0 : ℂ) * Complex.I) := by
  unfold initialVector initialRaw raySample initialRadius
  rw [rayAngularCoord_glueSide]
  simp [normalizedSideRadius]

theorem terminalVector_polar
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    terminalVector B u i =
      (terminalRadius B u i : ℂ) *
        Complex.exp
          ((developedDirectedAngle B u i : ℂ) *
            Complex.I) := by
  unfold terminalVector terminalRaw raySample terminalRadius
  rw [rayAngularCoord_turn_glueSide,
    sectorUnitRatio_eq_exp]
  congr 2
  unfold developedDirectedAngle
  ring

theorem interiorVector_polar
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    interiorVector B u i =
      (‖interiorVector B u i‖ : ℂ) *
        Complex.exp
          ((Complex.arg (interiorVector B u i) : ℂ) *
            Complex.I) := by
  exact
    (Complex.norm_mul_exp_arg_mul_I
      (interiorVector B u i)).symm

theorem interiorVector_arg_mem
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    Complex.arg (interiorVector B u i) ∈
      Set.Ioo 0 (developedDirectedAngle B u i) := by
  exact developedInterior_arg_mem_Ioo B u i

theorem interiorVector_norm_pos
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    0 < ‖interiorVector B u i‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have him := developedInterior_im_pos B u i
  change 0 < (interiorVector B u i).im at him
  rw [hz] at him
  simp at him

theorem initial_interior_cross_pos
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    0 <
      orientedCross
        (initialVector B u i)
        (interiorVector B u i) := by
  rw [initialVector_polar, interiorVector_polar]
  apply orientedCross_polar_pos
  · exact initialRadius_pos B u i
  · exact interiorVector_norm_pos B u i
  · have h := (interiorVector_arg_mem B u i).1
    simpa using h
  · have harg := (interiorVector_arg_mem B u i).2
    have hθ := PolygonalEndpointSectorWedge.developedDirectedAngle_le_pi
      B u i
    have h0 := (interiorVector_arg_mem B u i).1
    linarith

theorem interior_terminal_cross_pos
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    0 <
      orientedCross
        (interiorVector B u i)
        (terminalVector B u i) := by
  rw [interiorVector_polar, terminalVector_polar]
  apply orientedCross_polar_pos
  · exact interiorVector_norm_pos B u i
  · exact terminalRadius_pos B u i
  · have h := (interiorVector_arg_mem B u i).2
    linarith
  · have hθ := PolygonalEndpointSectorWedge.developedDirectedAngle_le_pi
      B u i
    have h0 := (interiorVector_arg_mem B u i).1
    linarith

theorem rawCellIndex_initialRaw
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    rawCellIndex B (initialRaw B u i) =
      rawCellIndex B
        (developedOrientedRay B
          (actualRegularity B) u i).1.1.1 := by
  unfold initialRaw
  exact
    (rawCellIndex_raySample_eq_rawPoint B _).trans
      (congrArg (rawCellIndex B)
        (developedOrientedRay B
          (actualRegularity B) u i).1.2.property)

theorem rawCellIndex_terminalRaw
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    rawCellIndex B (terminalRaw B u i) =
      rawCellIndex B
        (developedOrientedRay B
          (actualRegularity B) u i).1.1.1 := by
  unfold terminalRaw
  exact
    (rawCellIndex_raySample_eq_rawPoint B _).trans
      (congrArg (rawCellIndex B)
        ((rawPoint_turn_eq B (actualRegularity B)
          (developedOrientedRay B
            (actualRegularity B) u i).1).trans
          (developedOrientedRay B
            (actualRegularity B) u i).1.2.property))

theorem rawCellIndex_interiorRaw
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    rawCellIndex B (interiorRaw B u i) =
      rawCellIndex B
        (developedOrientedRay B
          (actualRegularity B) u i).1.1.1 :=
  rawCellIndex_rawInteriorPoint B _

/-- The normalized angular coordinate preserves Euclidean distance from
its selected raw endpoint. -/
theorem norm_rayAngularCoord
    (B : RibbonBlueprint G) (p : EndpointFlag B)
    (x : RawCell B) :
    ‖rayAngularCoord B p x‖ =
      dist (rawCoord B x)
        (rawCoord B (rawPoint B p)) := by
  unfold rayAngularCoord rayAlignedCoord
  rw [norm_mul, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    dist_eq_norm]
  have hD : ‖rayDerivative B p‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (rayDerivative_ne_zero B p)
  field_simp

/-- Barycentric raw coordinates become the same barycentric combination
in the affine angular frame based at the common endpoint. -/
theorem rayAngularCoord_barycentric
    (B : RibbonBlueprint G) (p : EndpointFlag B)
    {o a b x : RawCell B}
    (ho : rawPoint B p = o)
    (left right : ℝ)
    (hx :
      rawCoord B x =
        (1 - left - right) • rawCoord B o +
          left • rawCoord B a +
          right • rawCoord B b) :
    rayAngularCoord B p x =
      left • rayAngularCoord B p a +
        right • rayAngularCoord B p b := by
  unfold rayAngularCoord rayAlignedCoord
  rw [ho]
  rw [hx]
  simp only [Complex.real_smul]
  push_cast
  ring

noncomputable def leftTriangleRadius
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) : ℝ :=
  orientedCross
      (initialVector B u i) (interiorVector B u i) /
    (‖initialVector B u i‖ + ‖interiorVector B u i‖)

noncomputable def rightTriangleRadius
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) : ℝ :=
  orientedCross
      (interiorVector B u i) (terminalVector B u i) /
    (‖interiorVector B u i‖ + ‖terminalVector B u i‖)

theorem leftTriangleRadius_pos
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    0 < leftTriangleRadius B u i :=
  wedgeRadius_pos (initial_interior_cross_pos B u i)

theorem rightTriangleRadius_pos
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    0 < rightTriangleRadius B u i :=
  wedgeRadius_pos (interior_terminal_cross_pos B u i)

theorem developedSector_rawPoint
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    (developedSector B u i).1 =
      rawPoint B
        (developedOrientedRay B
          (actualRegularity B) u i).1.2.1 :=
  (congrArg Subtype.val
    (developedOrientedRay_sector B
      (actualRegularity B) u i).symm).trans
    (developedOrientedRay B
      (actualRegularity B) u i).1.2.property.symm

noncomputable def sectorStarRadius
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) : ℝ :=
  Classical.choose
    (exists_coordBall_subset B
      (developedSector B u i).1
      (sectorStarPiece B (developedSector B u i))
      (isOpen_sectorStarPiece B (developedSector B u i))
      (sector_mem_sectorStarPiece B (developedSector B u i)))

theorem sectorStarRadius_pos
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    0 < sectorStarRadius B u i :=
  (Classical.choose_spec
    (exists_coordBall_subset B
      (developedSector B u i).1
      (sectorStarPiece B (developedSector B u i))
      (isOpen_sectorStarPiece B (developedSector B u i))
      (sector_mem_sectorStarPiece B (developedSector B u i)))).1

theorem mem_sectorStarPiece_of_coord_dist
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (x : RawCell B)
    (hcell :
      rawCellIndex B x =
        rawCellIndex B (developedSector B u i).1)
    (hdist :
      dist (rawCoord B x)
          (rawCoord B (developedSector B u i).1) <
        sectorStarRadius B u i) :
    x ∈ sectorStarPiece B (developedSector B u i) :=
  (Classical.choose_spec
    (exists_coordBall_subset B
      (developedSector B u i).1
      (sectorStarPiece B (developedSector B u i))
      (isOpen_sectorStarPiece B (developedSector B u i))
      (sector_mem_sectorStarPiece B (developedSector B u i)))).2
    x hcell hdist

/-- A positive radius which is simultaneously contained in both sector
triangles and in the refined raw star piece. -/
noncomputable def sectorSafeRadius
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) : ℝ :=
  min (sectorStarRadius B u i)
    (min (leftTriangleRadius B u i)
      (rightTriangleRadius B u i))

theorem sectorSafeRadius_pos
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    0 < sectorSafeRadius B u i := by
  unfold sectorSafeRadius
  exact lt_min
    (sectorStarRadius_pos B u i)
    (lt_min
      (leftTriangleRadius_pos B u i)
      (rightTriangleRadius_pos B u i))

theorem sectorSafeRadius_le_star
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    sectorSafeRadius B u i ≤ sectorStarRadius B u i :=
  min_le_left _ _

theorem sectorSafeRadius_le_left
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    sectorSafeRadius B u i ≤ leftTriangleRadius B u i :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem sectorSafeRadius_le_right
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    sectorSafeRadius B u i ≤ rightTriangleRadius B u i :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- Every sufficiently short polar vector in a developed sector is
realized by a point of its genuine refined raw star piece. -/
theorem exists_raw_of_polar
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (r : ℝ) (hr : 0 < r)
    (φ :
      Set.Ico (0 : ℝ)
        (developedDirectedAngle B u i))
    (hrsafe : r < sectorSafeRadius B u i) :
    ∃ x : RawCell B,
      x ∈ sectorStarPiece B (developedSector B u i) ∧
      rayAngularCoord B
          (developedOrientedRay B
            (actualRegularity B) u i).1.2.1 x =
        (r : ℂ) *
          Complex.exp ((φ : ℂ) * Complex.I) := by
  let p : EndpointFlag B :=
    (developedOrientedRay B
      (actualRegularity B) u i).1.2.1
  let o : RawCell B := (developedSector B u i).1
  let z : ℂ :=
    (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  let γ : ℝ := Complex.arg (interiorVector B u i)
  have hφ0 : 0 ≤ (φ : ℝ) := φ.property.1
  have hφθ :
      (φ : ℝ) <
        developedDirectedAngle B u i :=
    φ.property.2
  have hγ0 : 0 < γ :=
    (interiorVector_arg_mem B u i).1
  have hγθ :
      γ < developedDirectedAngle B u i :=
    (interiorVector_arg_mem B u i).2
  have hθπ :
      developedDirectedAngle B u i ≤ Real.pi :=
    PolygonalEndpointSectorWedge.developedDirectedAngle_le_pi
      B u i
  have hzNorm : ‖z‖ = r := by
    dsimp only [z]
    rw [mul_comm (φ : ℂ) Complex.I]
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  by_cases hφγ : (φ : ℝ) ≤ γ
  · let left :=
      leftCoeff
        (initialVector B u i)
        (interiorVector B u i) z
    let right :=
      rightCoeff
        (initialVector B u i)
        (interiorVector B u i) z
    have hcross :
        0 <
          orientedCross
            (initialVector B u i)
            (interiorVector B u i) :=
      initial_interior_cross_pos B u i
    have haz :
        0 ≤
          orientedCross
            (initialVector B u i) z := by
      rw [initialVector_polar]
      dsimp only [z]
      apply orientedCross_polar_nonneg
      · exact (initialRadius_pos B u i).le
      · exact hr.le
      · linarith
      · linarith
    have hzb :
        0 ≤
          orientedCross z
            (interiorVector B u i) := by
      rw [interiorVector_polar]
      dsimp only [z]
      apply orientedCross_polar_nonneg
      · exact hr.le
      · exact (interiorVector_norm_pos B u i).le
      · linarith
      · linarith
    have hleft : 0 ≤ left :=
      leftCoeff_nonneg hcross hzb
    have hright : 0 ≤ right :=
      rightCoeff_nonneg hcross haz
    have hsum : left + right ≤ 1 := by
      apply (coeff_sum_lt_one hcross hzb haz ?_).le
      rw [hzNorm]
      exact hrsafe.trans_le
        (sectorSafeRadius_le_left B u i)
    obtain ⟨x, hxcell, hxcoord⟩ :=
      exists_rawBarycentric B
        (rawCellIndex_initialRaw B u i).symm
        (rawCellIndex_interiorRaw B u i).symm
        left right hleft hright hsum
    have hangular :
        rayAngularCoord B p x = z := by
      rw [rayAngularCoord_barycentric B p
        (developedSector_rawPoint B u i).symm
        left right hxcoord]
      exact left_smul_add_right_smul hcross.ne'
    have hdist :
        dist (rawCoord B x) (rawCoord B o) = r := by
      dsimp only [o, p]
      rw [developedSector_rawPoint B u i]
      rw [← norm_rayAngularCoord B p x,
        hangular, hzNorm]
    refine ⟨x, ?_, hangular⟩
    apply mem_sectorStarPiece_of_coord_dist B u i x hxcell
    rw [hdist]
    exact hrsafe.trans_le
      (sectorSafeRadius_le_star B u i)
  · have hγφ : γ < (φ : ℝ) := lt_of_not_ge hφγ
    let left :=
      leftCoeff
        (interiorVector B u i)
        (terminalVector B u i) z
    let right :=
      rightCoeff
        (interiorVector B u i)
        (terminalVector B u i) z
    have hcross :
        0 <
          orientedCross
            (interiorVector B u i)
            (terminalVector B u i) :=
      interior_terminal_cross_pos B u i
    have haz :
        0 ≤
          orientedCross
            (interiorVector B u i) z := by
      rw [interiorVector_polar]
      dsimp only [z]
      apply orientedCross_polar_nonneg
      · exact (interiorVector_norm_pos B u i).le
      · exact hr.le
      · linarith
      · linarith
    have hzb :
        0 ≤
          orientedCross z
            (terminalVector B u i) := by
      rw [terminalVector_polar]
      dsimp only [z]
      apply orientedCross_polar_nonneg
      · exact hr.le
      · exact (terminalRadius_pos B u i).le
      · linarith
      · linarith
    have hleft : 0 ≤ left :=
      leftCoeff_nonneg hcross hzb
    have hright : 0 ≤ right :=
      rightCoeff_nonneg hcross haz
    have hsum : left + right ≤ 1 := by
      apply (coeff_sum_lt_one hcross hzb haz ?_).le
      rw [hzNorm]
      exact hrsafe.trans_le
        (sectorSafeRadius_le_right B u i)
    obtain ⟨x, hxcell, hxcoord⟩ :=
      exists_rawBarycentric B
        (rawCellIndex_interiorRaw B u i).symm
        (rawCellIndex_terminalRaw B u i).symm
        left right hleft hright hsum
    have hangular :
        rayAngularCoord B p x = z := by
      rw [rayAngularCoord_barycentric B p
        (developedSector_rawPoint B u i).symm
        left right hxcoord]
      exact left_smul_add_right_smul hcross.ne'
    have hdist :
        dist (rawCoord B x) (rawCoord B o) = r := by
      dsimp only [o, p]
      rw [developedSector_rawPoint B u i]
      rw [← norm_rayAngularCoord B p x,
        hangular, hzNorm]
    refine ⟨x, ?_, hangular⟩
    apply mem_sectorStarPiece_of_coord_dist B u i x hxcell
    rw [hdist]
    exact hrsafe.trans_le
      (sectorSafeRadius_le_star B u i)

end PolygonalEndpointSectorTriangles
end SdpBounds
