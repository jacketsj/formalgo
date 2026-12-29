import SdpBounds.Proofs.PolygonalEndpointCellCompatibility
import SdpBounds.Proofs.PolygonalFlatChartTypes

/-!
# Affine cell coordinates on the two sides of a polygonal seam

The signed seam coordinate has two canonical raw representatives, one in
each adjacent closed polygon.  Their ordinary polygon coordinates are
globally defined nonconstant complex-affine functions of the seam
coordinate.  Keeping these functions defined on all of `ℂ` is useful at
the central gluing line, where neither strict-cell chart itself is defined.
-/

open scoped ContDiff

namespace SdpBounds
namespace PolygonalSeamAffineCoordinates

open PolygonalEndpointGeometry
open PolygonalEndpointCellCompatibility
open PolygonalEndpointConeTransition
open PolygonalEndpointDevelopment
open PolygonalEndpointOrientedCycle
open PolygonalFlatChartTypes
open PolygonalFlatCompatibility

variable {G : Multigraph}

noncomputable local instance seamDomainTopologicalSpace
    (B : RibbonBlueprint G) (s : SeamIndex B) :
    TopologicalSpace (SeamDomain B s) := by
  rcases s with d | fd | fdi | fd <;> infer_instance

/-- Ordinary polygon coordinate of the representative on the positive
side, as a globally defined function of the seam coordinate. -/
noncomputable def positiveCoord
    (B : RibbonBlueprint G) :
    SeamIndex B → ℂ → ℂ
  | Sum.inl d => squareBandToSquare B d
  | Sum.inr (Sum.inl ⟨_f, d⟩) => bandCapToCap B d
  | Sum.inr (Sum.inr (Sum.inl ⟨_f, d, i⟩)) =>
      squareCapToCap B d i
  | Sum.inr (Sum.inr (Sum.inr ⟨f, d⟩)) =>
      capSeamToRight B f d

/-- Ordinary polygon coordinate of the representative on the negative
side, as a globally defined function of the seam coordinate. -/
noncomputable def negativeCoord
    (B : RibbonBlueprint G) :
    SeamIndex B → ℂ → ℂ
  | Sum.inl d => squareBandToBand B d
  | Sum.inr (Sum.inl ⟨_f, d⟩) => bandCapToBand B d
  | Sum.inr (Sum.inr (Sum.inl ⟨_f, d, i⟩)) =>
      squareCapToSquare B d i
  | Sum.inr (Sum.inr (Sum.inr ⟨f, d⟩)) =>
      capSeamToLeft B f d

/-- The complex coordinate used by the seam chart on its parameter
domain.  The cap--cap case includes the orientation-correcting
conjugation already built into that chart. -/
noncomputable def parameterCoord
    (B : RibbonBlueprint G) :
    (s : SeamIndex B) → SeamDomain B s → ℂ
  | Sum.inl d, p =>
      PolygonalSquareBandSeam.offExceptionalCoord B d p
  | Sum.inr (Sum.inl ⟨f, d⟩), p =>
      PolygonalBandCapSeam.offExceptionalCoord B f d p
  | Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩)), p =>
      PolygonalSquareCapSeam.offExceptionalCoord B f d i p
  | Sum.inr (Sum.inr (Sum.inr ⟨f, d⟩)), p =>
      PolygonalCapSeam.offExceptionalConjCoord B f d p

theorem parameterCoord_isOpenEmbedding
    (B : RibbonBlueprint G) (s : SeamIndex B) :
    Topology.IsOpenEmbedding (parameterCoord B s) := by
  rcases s with d | s
  · exact PolygonalSquareBandSeam.offExceptionalCoord_isOpenEmbedding B d
  · rcases s with fd | s
    · exact
        PolygonalBandCapSeam.offExceptionalCoord_isOpenEmbedding
          B fd.1 fd.2
    · rcases s with fdi | fd
      · exact
          PolygonalSquareCapSeam.offExceptionalCoord_isOpenEmbedding
            B fdi.1 fdi.2.1 fdi.2.2
      · exact
          PolygonalCapSeam.offExceptionalConjCoord_isOpenEmbedding
            B fd.1 fd.2

theorem seamChart_target
    (B : RibbonBlueprint G) (s : SeamIndex B) :
    (seamChart B s).target = Set.range (parameterCoord B s) := by
  rcases s with d | s
  · exact PolygonalStrictCharts.squareBandSeamChart_target B d
  · rcases s with fd | s
    · exact PolygonalStrictCharts.bandCapSeamChart_target B fd.1 fd.2
    · rcases s with fdi | fd
      · exact PolygonalStrictCharts.squareCapSeamChart_target
          B fdi.1 fdi.2.1 fdi.2.2
      · exact PolygonalStrictCharts.capSeamChart_target B fd.1 fd.2

theorem seamChart_symm_parameterCoord
    (B : RibbonBlueprint G) (s : SeamIndex B)
    (p : SeamDomain B s) :
    (seamChart B s).symm (parameterCoord B s p) =
      seamMap B s p := by
  rcases s with d | s
  · exact
      PolygonalStrictCharts.squareBandSeamChart_symm_offExceptionalCoord
        B d p
  · rcases s with fd | s
    · exact
        PolygonalStrictCharts.bandCapSeamChart_symm_offExceptionalCoord
          B fd.1 fd.2 p
    · rcases s with fdi | fd
      · exact
          PolygonalStrictCharts.squareCapSeamChart_symm_offExceptionalCoord
            B fdi.1 fdi.2.1 fdi.2.2 p
      · exact
          PolygonalStrictCharts.capSeamChart_symm_offExceptionalConjCoord
            B fd.1 fd.2 p

theorem seamDepth_eq_zero_iff_parameterCoord_im
    (B : RibbonBlueprint G) (s : SeamIndex B)
    (p : SeamDomain B s) :
    seamDepth B s p = 0 ↔ (parameterCoord B s p).im = 0 := by
  rcases s with d | s
  · rfl
  · rcases s with fd | s
    · rfl
    · rcases s with fdi | fd
      · rfl
      · simp [seamDepth, parameterCoord,
          PolygonalCapSeam.offExceptionalConjCoord,
          PolygonalCapSeam.offExceptionalCoord,
          Complex.equivRealProdCLM_symm_apply]

theorem continuous_seamPositiveRaw
    (B : RibbonBlueprint G) (s : SeamIndex B) :
    Continuous (seamPositiveRaw B s) := by
  rcases s with d | s
  · change Continuous (fun p :
      PolygonalSquareBandSeam.OffExceptionalDomain B d =>
      PolygonalSurfaceQuotient.rawSquare B (G.dartVertex d)
        (PolygonalSquareBandSeam.squareNear B d p.1))
    exact continuous_inl.comp
      (continuous_sigmaMk.comp
        ((PolygonalSquareBandSeam.continuous_squareNear B d).comp
          continuous_subtype_val))
  · rcases s with fd | s
    · change Continuous (fun p :
        PolygonalBandCapSeam.OffExceptionalDomain B fd.1 fd.2 =>
        PolygonalSurfaceQuotient.rawCapTriangle B fd.1 fd.2
          (PolygonalBandCapSeam.capNear B fd.1 fd.2 p.1))
      exact continuous_inr.comp
        (continuous_inr.comp
          (continuous_inl.comp
            (continuous_sigmaMk.comp
              (continuous_sigmaMk.comp
                ((PolygonalBandCapSeam.continuous_capNear
                    B fd.1 fd.2).comp continuous_subtype_val)))))
    · rcases s with fdi | fd
      · change Continuous (fun p :
          PolygonalSquareCapSeam.OffExceptionalDomain
            B fdi.1 fdi.2.1 fdi.2.2 =>
          PolygonalSurfaceQuotient.rawCapTriangle B fdi.1 fdi.2.1
            (PolygonalSquareCapSeam.capNear
              B fdi.1 fdi.2.1 fdi.2.2 p.1))
        exact continuous_inr.comp
          (continuous_inr.comp
            (continuous_inl.comp
              (continuous_sigmaMk.comp
                (continuous_sigmaMk.comp
                  ((PolygonalSquareCapSeam.continuous_capNear
                      B fdi.1 fdi.2.1 fdi.2.2).comp
                    continuous_subtype_val)))))
      · change Continuous (fun p :
          PolygonalCapSeam.OffExceptionalDomain B fd.1 fd.2 =>
          PolygonalSurfaceQuotient.rawCapTriangle B fd.1 fd.2
            (PolygonalCapSeam.rightNear B fd.1 fd.2 p.1))
        exact continuous_inr.comp
          (continuous_inr.comp
            (continuous_inl.comp
              (continuous_sigmaMk.comp
                (continuous_sigmaMk.comp
                  ((PolygonalCapSeam.continuous_rightNear
                      B fd.1 fd.2).comp continuous_subtype_val)))))

theorem continuous_seamNegativeRaw
    (B : RibbonBlueprint G) (s : SeamIndex B) :
    Continuous (seamNegativeRaw B s) := by
  rcases s with d | s
  · change Continuous (fun p :
      PolygonalSquareBandSeam.OffExceptionalDomain B d =>
      PolygonalSurfaceQuotient.rawBand B d.1
        (PolygonalSquareBandSeam.bandNear B d p.1))
    exact continuous_inr.comp
      (continuous_inl.comp
        (continuous_sigmaMk.comp
          ((PolygonalSquareBandSeam.continuous_bandNear B d).comp
            continuous_subtype_val)))
  · rcases s with fd | s
    · change Continuous (fun p :
        PolygonalBandCapSeam.OffExceptionalDomain B fd.1 fd.2 =>
        PolygonalSurfaceQuotient.rawBand B (fd.2 : G.Dart).1
          (PolygonalBandCapSeam.bandNear B fd.1 fd.2 p.1))
      exact continuous_inr.comp
        (continuous_inl.comp
          (continuous_sigmaMk.comp
            ((PolygonalBandCapSeam.continuous_bandNear
                B fd.1 fd.2).comp continuous_subtype_val)))
    · rcases s with fdi | fd
      · change Continuous (fun p :
          PolygonalSquareCapSeam.OffExceptionalDomain
            B fdi.1 fdi.2.1 fdi.2.2 =>
          PolygonalSurfaceQuotient.rawSquare B
            (G.dartVertex
              (FaceCycles.facePerm B.rotationSystem fdi.2.1))
            (PolygonalSquareCapSeam.squareNear
              B fdi.1 fdi.2.1 fdi.2.2 p.1))
        exact continuous_inl.comp
          (continuous_sigmaMk.comp
            ((PolygonalSquareCapSeam.continuous_squareNear
                B fdi.1 fdi.2.1 fdi.2.2).comp
              continuous_subtype_val))
      · change Continuous (fun p :
          PolygonalCapSeam.OffExceptionalDomain B fd.1 fd.2 =>
          PolygonalSurfaceQuotient.rawCapTriangle B fd.1
            (PolygonalCapSeam.NextDart B fd.1 fd.2)
            (PolygonalCapSeam.leftNear B fd.1 fd.2 p.1))
        exact continuous_inr.comp
          (continuous_inr.comp
            (continuous_inl.comp
              (continuous_sigmaMk.comp
                (continuous_sigmaMk.comp
                  ((PolygonalCapSeam.continuous_leftNear
                      B fd.1 fd.2).comp continuous_subtype_val)))))

theorem rawCoord_positive
    (B : RibbonBlueprint G) (s : SeamIndex B)
    (p : SeamDomain B s)
    (hp : 0 ≤ seamDepth B s p) :
    rawCoord B (seamPositiveRaw B s p) =
      positiveCoord B s (parameterCoord B s p) := by
  rcases s with d | s
  · change 0 ≤ p.1.1.2 at hp
    simp [seamPositiveRaw, positiveCoord, parameterCoord,
      squareBandToSquare, PolygonalSquareBandSeam.squareNear,
      PolygonalSquareBandSeam.offExceptionalCoord,
      Complex.equivRealProdCLM_symm_apply, hp]
    ring
  · rcases s with fd | s
    · change 0 ≤ p.1.1.2 at hp
      simp [seamPositiveRaw, positiveCoord, parameterCoord,
        bandCapToCap, PolygonalBandCapSeam.capNear,
        PolygonalBandCapSeam.offExceptionalCoord,
        PolygonalPlanarCoordinates.openFaceCoord,
        Complex.equivRealProdCLM_symm_apply, hp]
      ring
    · rcases s with fdi | fd
      · change 0 ≤ p.1.1.2 at hp
        simp [seamPositiveRaw, positiveCoord, parameterCoord,
          squareCapToCap, PolygonalSquareCapSeam.capNear,
          PolygonalSquareCapSeam.offExceptionalCoord,
          PolygonalPlanarCoordinates.openFaceCoord,
          Complex.equivRealProdCLM_symm_apply, hp]
        ring
      · change 0 ≤ p.1.1.2 at hp
        apply Complex.ext <;>
          simp [seamPositiveRaw, positiveCoord, parameterCoord,
          capSeamToRight, PolygonalCapSeam.rightNear,
          PolygonalCapSeam.rightNormalPoint,
          PolygonalCapSeam.offExceptionalConjCoord,
          PolygonalCapSeam.offExceptionalCoord,
          Complex.equivRealProdCLM_symm_apply, hp,
          Complex.mul_re, Complex.mul_im,
          Complex.inv_re, Complex.inv_im,
          Complex.div_re, Complex.div_im] <;>
          field_simp [ne_of_gt
          (RibbonBoundaryGeometry.capRadius_pos B fd.1)]
        <;> ring

theorem rawCoord_negative
    (B : RibbonBlueprint G) (s : SeamIndex B)
    (p : SeamDomain B s)
    (hp : seamDepth B s p ≤ 0) :
    rawCoord B (seamNegativeRaw B s p) =
      negativeCoord B s (parameterCoord B s p) := by
  rcases s with d | s
  · change p.1.1.2 ≤ 0 at hp
    apply Complex.ext <;>
      simp [seamNegativeRaw, negativeCoord, parameterCoord,
      squareBandToBand, PolygonalSquareBandSeam.bandNear,
      PolygonalSquareBandSeam.offExceptionalCoord,
      Complex.equivRealProdCLM_symm_apply, hp,
      Complex.mul_re, Complex.mul_im] <;>
      split_ifs <;> simp_all <;> ring
  · rcases s with fd | s
    · change p.1.1.2 ≤ 0 at hp
      apply Complex.ext <;>
        simp [seamNegativeRaw, negativeCoord, parameterCoord,
        bandCapToBand, PolygonalBandCapSeam.bandNear,
        PolygonalBandCapSeam.offExceptionalCoord,
        Complex.equivRealProdCLM_symm_apply, hp,
        Complex.mul_re, Complex.mul_im] <;>
        split_ifs <;> simp_all <;> ring
    · rcases s with fdi | fd
      · change p.1.1.2 ≤ 0 at hp
        apply Complex.ext <;>
          simp [seamNegativeRaw, negativeCoord, parameterCoord,
          squareCapToSquare, PolygonalSquareCapSeam.squareNear,
          PolygonalSquareCapSeam.squareNearPoint,
          PolygonalSquareCapSeam.offExceptionalCoord,
          Complex.equivRealProdCLM_symm_apply, hp,
          Complex.mul_re, Complex.mul_im] <;>
          split_ifs <;> simp_all <;> ring
      · change p.1.1.2 ≤ 0 at hp
        apply Complex.ext <;>
          simp [seamNegativeRaw, negativeCoord, parameterCoord,
          capSeamToLeft, PolygonalCapSeam.leftNear,
          PolygonalCapSeam.leftNormalPoint,
          PolygonalCapSeam.offExceptionalConjCoord,
          PolygonalCapSeam.offExceptionalCoord,
          Complex.equivRealProdCLM_symm_apply, hp,
          Complex.mul_re, Complex.mul_im,
          Complex.inv_re, Complex.inv_im,
          Complex.div_re, Complex.div_im] <;>
          field_simp [ne_of_gt
          (RibbonBoundaryGeometry.capRadius_pos B fd.1)]
        <;> ring

theorem analyticAt_positiveCoord
    (B : RibbonBlueprint G) (s : SeamIndex B) (z : ℂ) :
    AnalyticAt ℂ (positiveCoord B s) z := by
  rcases s with d | s
  · exact (contDiff_squareBandToSquare B d).contDiffAt.analyticAt
  · rcases s with fd | s
    · exact (contDiff_bandCapToCap B fd.2).contDiffAt.analyticAt
    · rcases s with fdi | fd
      · exact
          (contDiff_squareCapToCap B fdi.2.1 fdi.2.2).contDiffAt.analyticAt
      · exact (contDiff_capSeamToRight B fd.1 fd.2).contDiffAt.analyticAt

theorem analyticAt_negativeCoord
    (B : RibbonBlueprint G) (s : SeamIndex B) (z : ℂ) :
    AnalyticAt ℂ (negativeCoord B s) z := by
  rcases s with d | s
  · exact (contDiff_squareBandToBand B d).contDiffAt.analyticAt
  · rcases s with fd | s
    · exact (contDiff_bandCapToBand B fd.2).contDiffAt.analyticAt
    · rcases s with fdi | fd
      · exact
          (contDiff_squareCapToSquare B fdi.2.1 fdi.2.2).contDiffAt.analyticAt
      · exact (contDiff_capSeamToLeft B fd.1 fd.2).contDiffAt.analyticAt

/-- Linear coefficient of the positive-side affine coordinate. -/
noncomputable def positiveCoeff
    (B : RibbonBlueprint G) : SeamIndex B → ℂ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl _)) => 1
  | Sum.inr (Sum.inr (Sum.inr ⟨f, d⟩)) =>
      let R := RibbonBoundaryGeometry.capRadius B f
      let S := RibbonBoundaryGeometry.faceStepLength B d
      let H := IsoscelesCapTriangle.height R S
      ⟨S / (2 * R), -(H / R)⟩

/-- Linear coefficient of the negative-side affine coordinate. -/
noncomputable def negativeCoeff
    (B : RibbonBlueprint G) : SeamIndex B → ℂ
  | Sum.inl d =>
      if d.2 = false then Complex.I else -Complex.I
  | Sum.inr (Sum.inl ⟨_f, d⟩) =>
      if (d : G.Dart).2 = false then 1 else -1
  | Sum.inr (Sum.inr (Sum.inl ⟨_f, _d, i⟩)) =>
      if (i : Fin 6) = 1 then -1
      else if (i : Fin 6) = 2 then Complex.I
      else if (i : Fin 6) = 3 then 1
      else if (i : Fin 6) = 4 then -Complex.I
      else -1
  | Sum.inr (Sum.inr (Sum.inr ⟨f, d⟩)) =>
      let k := PolygonalCapSeam.NextDart B f d
      let R := RibbonBoundaryGeometry.capRadius B f
      let S := RibbonBoundaryGeometry.faceStepLength B k
      let H := IsoscelesCapTriangle.height R S
      ⟨-(S / (2 * R)), -(H / R)⟩

theorem positiveCoeff_ne_zero
    (B : RibbonBlueprint G) (s : SeamIndex B) :
    positiveCoeff B s ≠ 0 := by
  rcases s with d | s
  · exact one_ne_zero
  · rcases s with fd | s
    · exact one_ne_zero
    · rcases s with fdi | fd
      · exact one_ne_zero
      · intro h
        have hre := congrArg Complex.re h
        simp [positiveCoeff] at hre
        have hS :=
          RibbonBoundaryGeometry.faceStepLength_pos B fd.2
        have hR :=
          RibbonBoundaryGeometry.capRadius_pos B fd.1
        rcases hre with hre | hre <;> linarith

theorem negativeCoeff_ne_zero
    (B : RibbonBlueprint G) (s : SeamIndex B) :
    negativeCoeff B s ≠ 0 := by
  rcases s with d | s
  · by_cases h : d.2 = false <;>
      simp [negativeCoeff, h, Complex.I_ne_zero]
  · rcases s with fd | s
    · by_cases h : (fd.2 : G.Dart).2 = false <;>
        simp [negativeCoeff, h]
    · rcases s with fdi | fd
      · by_cases h1 : (fdi.2.2 : Fin 6) = 1
        · simp [negativeCoeff, h1]
        · by_cases h2 : (fdi.2.2 : Fin 6) = 2
          · simp [negativeCoeff, h1, h2, Complex.I_ne_zero]
          · by_cases h3 : (fdi.2.2 : Fin 6) = 3
            · simp [negativeCoeff, h1, h2, h3]
            · by_cases h4 : (fdi.2.2 : Fin 6) = 4 <;>
                simp [negativeCoeff, h1, h2, h3, h4,
                  Complex.I_ne_zero]
      · intro h
        have hre := congrArg Complex.re h
        simp [negativeCoeff] at hre
        have hS :=
          RibbonBoundaryGeometry.faceStepLength_pos B
            (PolygonalCapSeam.NextDart B fd.1 fd.2)
        have hR :=
          RibbonBoundaryGeometry.capRadius_pos B fd.1
        rcases hre with hre | hre <;> linarith

theorem hasDerivAt_positiveCoord
    (B : RibbonBlueprint G) (s : SeamIndex B) (z : ℂ) :
    HasDerivAt (positiveCoord B s) (positiveCoeff B s) z := by
  rcases s with d | s
  · change HasDerivAt
      (fun w : ℂ =>
        (RibbonPlacement.intervalStart B d : ℂ) + w) 1 z
    exact (hasDerivAt_id z).const_add
      (RibbonPlacement.intervalStart B d : ℂ)
  · rcases s with fd | s
    · change HasDerivAt
        (fun w : ℂ =>
          (-(RibbonBoundaryGeometry.faceStepLength B fd.2) / 2 : ℂ) + w)
        1 z
      exact (hasDerivAt_id z).const_add
        (-(RibbonBoundaryGeometry.faceStepLength B fd.2) / 2 : ℂ)
    · rcases s with fdi | fd
      · change HasDerivAt
          (squareCapToCap B fdi.2.1 fdi.2.2) 1 z
        unfold squareCapToCap
        exact ((hasDerivAt_id z).const_add
          ((-(RibbonBoundaryGeometry.faceStepLength B fdi.2.1) / 2 +
            RibbonBoundarySegments.segmentOffset
              B fdi.2.1 fdi.2.2 : ℝ) : ℂ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w => by push_cast; dsimp)
      · change HasDerivAt
          (fun w : ℂ =>
            positiveCoeff B (Sum.inr (Sum.inr (Sum.inr fd))) * w +
              (⟨0,
                IsoscelesCapTriangle.height
                  (RibbonBoundaryGeometry.capRadius B fd.1)
                  (RibbonBoundaryGeometry.faceStepLength B fd.2)⟩ : ℂ))
          (positiveCoeff B (Sum.inr (Sum.inr (Sum.inr fd)))) z
        exact (((hasDerivAt_id z).const_mul (positiveCoeff B
          (Sum.inr (Sum.inr (Sum.inr fd))))).add_const
            (⟨0,
              IsoscelesCapTriangle.height
                (RibbonBoundaryGeometry.capRadius B fd.1)
                (RibbonBoundaryGeometry.faceStepLength B fd.2)⟩ : ℂ)).congr_deriv
          (by ring)

theorem deriv_positiveCoord_ne_zero
    (B : RibbonBlueprint G) (s : SeamIndex B) (z : ℂ) :
    deriv (positiveCoord B s) z ≠ 0 := by
  rw [(hasDerivAt_positiveCoord B s z).deriv]
  exact positiveCoeff_ne_zero B s

theorem rayAngularCoord_eq_affine_rawCoord
    (B : RibbonBlueprint G)
    (p : PolygonalEndpointCombinatorics.EndpointFlag B)
    (x : PolygonalSurfaceQuotient.RawCell B) :
    rayAngularCoord B p x =
      rayAngularAffine B p (rawCoord B x) := by
  unfold rayAngularCoord
    PolygonalEndpointGeometry.rayAlignedCoord
    rayAngularAffine
  ring

/-- The explicit endpoint-cell formula can be evaluated on any raw point
by feeding it that raw polygon's ordinary coordinate. -/
theorem endpointCellFormula_rawCoord
    (B : RibbonBlueprint G)
    (u : PolygonalEndpointCombinatorics.EndpointVertex B)
    (i : Fin
      (Fintype.card (PolygonalEndpointLink.Sector B u)))
    (x : PolygonalSurfaceQuotient.RawCell B) :
    endpointCellFormula B u i (rawCoord B x) =
      developedConeCoord B u i x := by
  unfold endpointCellFormula developedConeCoord
  rw [← rayAngularCoord_eq_affine_rawCoord]

end PolygonalSeamAffineCoordinates
end SdpBounds
