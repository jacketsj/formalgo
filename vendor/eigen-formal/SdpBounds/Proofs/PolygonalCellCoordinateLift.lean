import SdpBounds.Proofs.PolygonalFlatPairCompatibility

/-!
# Raw-coordinate lifts of strict cell charts
-/

namespace SdpBounds
namespace PolygonalCellCoordinateLift

open PolygonalCellOverlap
open PolygonalEndpointGeometry
open PolygonalFlatChartTypes
open PolygonalInteriorCharts
open PolygonalPlanarCoordinates
open PolygonalStrictCharts
open PolygonalSurfaceQuotient

variable {G : Multigraph}

/-- Ordinary complex coordinate on a strict raw cell. -/
noncomputable def cellCoord
    (B : RibbonBlueprint G) :
    (c : CellIndex B) → CellDomain B c → ℂ
  | Sum.inl _, p => openUnitSquareCoord p
  | Sum.inr (Sum.inl e), p => openBandCoord B e p
  | Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩)), p =>
      openFaceCoord B f d p
  | Sum.inr (Sum.inr (Sum.inr _)), p =>
      openUnitSquareCoord p

noncomputable def unitSquareParamChart :
    OpenPartialHomeomorph OpenUnitSquareCell ℂ :=
  openUnitSquareCoord_isOpenEmbedding.toOpenPartialHomeomorph
    openUnitSquareCoord

noncomputable def bandParamChart
    (B : RibbonBlueprint G) (e : G.Edge) :
    OpenPartialHomeomorph (OpenBandRectangleCell B e) ℂ :=
  (openBandCoord_isOpenEmbedding B e).toOpenPartialHomeomorph
    (openBandCoord B e)

noncomputable def faceParamChart
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    OpenPartialHomeomorph (OpenFaceTriangle B f d) ℂ :=
  (openFaceCoord_isOpenEmbedding B f d).toOpenPartialHomeomorph
    (openFaceCoord B f d)

/-- Raw representative reconstructed from a strict-cell complex
coordinate.  Its value outside the coordinate image is irrelevant. -/
noncomputable def cellRawLift
    (B : RibbonBlueprint G) :
    (c : CellIndex B) → ℂ → RawCell B
  | Sum.inl v, z =>
      rawSquare B v (unitSquareParamChart.symm z).1
  | Sum.inr (Sum.inl e), z =>
      rawBand B e ((bandParamChart B e).symm z).1
  | Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩)), z =>
      rawCapTriangle B f d ((faceParamChart B f d).symm z).1
  | Sum.inr (Sum.inr (Sum.inr v)), z =>
      rawIsolatedCap B v (unitSquareParamChart.symm z).1

theorem cellChart_target_eq_paramTarget
    (B : RibbonBlueprint G) (c : CellIndex B) :
    (cellChart B c).target =
      match c with
      | Sum.inl _ => unitSquareParamChart.target
      | Sum.inr (Sum.inl e) => (bandParamChart B e).target
      | Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩)) =>
          (faceParamChart B f d).target
      | Sum.inr (Sum.inr (Sum.inr _)) =>
          unitSquareParamChart.target := by
  rcases c with v | c
  · change (squareChart B v).target =
      unitSquareParamChart.target
    rw [squareChart_target]
    simp [unitSquareParamChart]
  · rcases c with e | c
    · change (bandChart B e).target =
        (bandParamChart B e).target
      rw [bandChart_target]
      simp [bandParamChart]
    · rcases c with fd | v
      · change (capTriangleChart B fd.1 fd.2).target =
          (faceParamChart B fd.1 fd.2).target
        simp [capTriangleChart, faceParamChart]
      · change (isolatedCapChart B v).target =
          unitSquareParamChart.target
        simp [isolatedCapChart, unitSquareParamChart]

theorem continuousAt_cellRawLift
    (B : RibbonBlueprint G) (c : CellIndex B)
    {z : ℂ} (hz : z ∈ (cellChart B c).target) :
    ContinuousAt (cellRawLift B c) z := by
  rw [cellChart_target_eq_paramTarget] at hz
  rcases c with v | c
  · exact
      (continuous_inl.comp
        (continuous_sigmaMk.comp continuous_subtype_val)).continuousAt.comp
        (unitSquareParamChart.continuousAt_symm hz)
  · rcases c with e | c
    · exact
        (continuous_inr.comp
          (continuous_inl.comp
            (continuous_sigmaMk.comp continuous_subtype_val))).continuousAt.comp
          ((bandParamChart B e).continuousAt_symm hz)
    · rcases c with fd | v
      · have hraw :
            Continuous
              (fun p : OpenFaceTriangle B fd.1 fd.2 =>
                rawCapTriangle B fd.1 fd.2 p.1) := by
          have hd :
              Continuous
                (fun p : OpenFaceTriangle B fd.1 fd.2 =>
                  (⟨fd.2, p.1⟩ :
                    Σ d : RibbonCellComplex.FaceDart
                        B.rotationSystem fd.1,
                      CapMetricGluing.FaceTriangle B fd.1 d)) :=
            continuous_sigmaMk.comp continuous_subtype_val
          have hf :
              Continuous
                (fun p : OpenFaceTriangle B fd.1 fd.2 =>
                  (⟨fd.1, ⟨fd.2, p.1⟩⟩ :
                    Σ f : B.rotationSystem.Face,
                      Σ d : RibbonCellComplex.FaceDart
                          B.rotationSystem f,
                        CapMetricGluing.FaceTriangle B f d)) :=
            continuous_sigmaMk.comp hd
          exact continuous_inr.comp
            (continuous_inr.comp (continuous_inl.comp hf))
        exact hraw.continuousAt.comp
          ((faceParamChart B fd.1 fd.2).continuousAt_symm hz)
      · exact
          (continuous_inr.comp
            (continuous_inr.comp
              (continuous_inr.comp
                (continuous_sigmaMk.comp
                  continuous_subtype_val)))).continuousAt.comp
            (unitSquareParamChart.continuousAt_symm hz)

@[simp] theorem rawCoord_cellRaw
    (B : RibbonBlueprint G) (c : CellIndex B)
    (p : CellDomain B c) :
    rawCoord B (cellRaw B c p) = cellCoord B c p := by
  rcases c with v | c
  · rfl
  · rcases c with e | c
    · rfl
    · rcases c with fd | v <;> rfl

theorem cellChart_apply_cellMap
    (B : RibbonBlueprint G) (c : CellIndex B)
    (p : CellDomain B c) :
    cellChart B c (cellMap B c p) = cellCoord B c p := by
  rcases c with v | c
  · exact squareChart_apply_openSquareMap B v p
  · rcases c with e | c
    · exact bandChart_apply_openBandMap B e p
    · rcases c with fd | v
      · exact capTriangleChart_apply_openCapTriangleMap
          B fd.1 fd.2 p
      · exact isolatedCapChart_apply_openIsolatedCapMap B v p

theorem cellChart_symm_cellCoord
    (B : RibbonBlueprint G) (c : CellIndex B)
    (p : CellDomain B c) :
    (cellChart B c).symm (cellCoord B c p) =
      cellMap B c p := by
  rw [← cellChart_apply_cellMap B c p]
  apply OpenPartialHomeomorph.left_inv
  rw [cellChart_source]
  exact ⟨p, rfl⟩

theorem rawCoord_cellRawLift
    (B : RibbonBlueprint G) (c : CellIndex B)
    {z : ℂ} (hz : z ∈ (cellChart B c).target) :
    rawCoord B (cellRawLift B c z) = z := by
  rw [cellChart_target_eq_paramTarget] at hz
  rcases c with v | c
  · change
      openUnitSquareCoord (unitSquareParamChart.symm z) = z
    exact unitSquareParamChart.rightInvOn hz
  · rcases c with e | c
    · change
        openBandCoord B e ((bandParamChart B e).symm z) = z
      exact (bandParamChart B e).rightInvOn hz
    · rcases c with fd | v
      · change
          openFaceCoord B fd.1 fd.2
            ((faceParamChart B fd.1 fd.2).symm z) = z
        exact (faceParamChart B fd.1 fd.2).rightInvOn hz
      · change
          openUnitSquareCoord (unitSquareParamChart.symm z) = z
        exact unitSquareParamChart.rightInvOn hz

theorem cellRawLift_eq_cellRaw_of_coord
    (B : RibbonBlueprint G) (c : CellIndex B)
    (p : CellDomain B c) :
    cellRawLift B c (cellCoord B c p) = cellRaw B c p := by
  rcases c with v | c
  · change
      rawSquare B v
          (unitSquareParamChart.symm
            (openUnitSquareCoord p)).1 =
        rawSquare B v p.1
    congr 1
    exact congrArg Subtype.val
      (unitSquareParamChart.leftInvOn
        (show p ∈ Set.univ from Set.mem_univ p))
  · rcases c with e | c
    · change
        rawBand B e
            ((bandParamChart B e).symm
              (openBandCoord B e p)).1 =
          rawBand B e p.1
      congr 1
      exact congrArg Subtype.val
        ((bandParamChart B e).leftInvOn
          (show p ∈ Set.univ from Set.mem_univ p))
    · rcases c with fd | v
      · change
          rawCapTriangle B fd.1 fd.2
              ((faceParamChart B fd.1 fd.2).symm
                (openFaceCoord B fd.1 fd.2 p)).1 =
            rawCapTriangle B fd.1 fd.2 p.1
        congr 1
        exact congrArg Subtype.val
          ((faceParamChart B fd.1 fd.2).leftInvOn
            (show p ∈ Set.univ from Set.mem_univ p))
      · change
          rawIsolatedCap B v
              (unitSquareParamChart.symm
                (openUnitSquareCoord p)).1 =
            rawIsolatedCap B v p.1
        congr 1
        exact congrArg Subtype.val
          (unitSquareParamChart.leftInvOn
            (show p ∈ Set.univ from Set.mem_univ p))

theorem exists_cellRaw_eq_cellRawLift
    (B : RibbonBlueprint G) (c : CellIndex B)
    (z : ℂ) :
    ∃ p : CellDomain B c,
      cellRawLift B c z = cellRaw B c p := by
  rcases c with v | c
  · exact ⟨unitSquareParamChart.symm z, rfl⟩
  · rcases c with e | c
    · exact ⟨(bandParamChart B e).symm z, rfl⟩
    · rcases c with fd | v
      · exact
          ⟨(faceParamChart B fd.1 fd.2).symm z, rfl⟩
      · exact ⟨unitSquareParamChart.symm z, rfl⟩

theorem cellRawLift_ne_rawPoint
    (B : RibbonBlueprint G) (c : CellIndex B)
    (z : ℂ) (flag : PolygonalEndpointCombinatorics.EndpointFlag B) :
    cellRawLift B c z ≠
      PolygonalEndpointCombinatorics.rawPoint B flag := by
  obtain ⟨p, hp⟩ := exists_cellRaw_eq_cellRawLift B c z
  rw [hp]
  simpa [PolygonalEndpointCombinatorics.rawPoint] using
    cellRaw_ne_glueSide B c p flag.1
      (PolygonalGlueClosed.glueEndpointParam
        B flag.1 flag.2.2) flag.2.1

theorem cellChart_symm_eq_quotientMap_cellRawLift
    (B : RibbonBlueprint G) (c : CellIndex B)
    {z : ℂ} (hz : z ∈ (cellChart B c).target) :
    (cellChart B c).symm z =
      quotientMap B (cellRawLift B c z) := by
  rw [cellChart_target_eq_paramTarget] at hz
  rcases c with v | c
  · let p := unitSquareParamChart.symm z
    have hp : cellCoord B (Sum.inl v) p = z :=
      unitSquareParamChart.rightInvOn hz
    rw [← hp, cellChart_symm_cellCoord,
      cellRawLift_eq_cellRaw_of_coord, quotientMap_cellRaw]
  · rcases c with e | c
    · let p := (bandParamChart B e).symm z
      have hp :
          cellCoord B (Sum.inr (Sum.inl e)) p = z :=
        (bandParamChart B e).rightInvOn hz
      rw [← hp, cellChart_symm_cellCoord,
        cellRawLift_eq_cellRaw_of_coord, quotientMap_cellRaw]
    · rcases c with fd | v
      · let p := (faceParamChart B fd.1 fd.2).symm z
        have hp :
            cellCoord B
              (Sum.inr (Sum.inr (Sum.inl fd))) p = z :=
          (faceParamChart B fd.1 fd.2).rightInvOn hz
        rw [← hp, cellChart_symm_cellCoord,
          cellRawLift_eq_cellRaw_of_coord, quotientMap_cellRaw]
      · let p := unitSquareParamChart.symm z
        have hp :
            cellCoord B
              (Sum.inr (Sum.inr (Sum.inr v))) p = z :=
          unitSquareParamChart.rightInvOn hz
        rw [← hp, cellChart_symm_cellCoord,
          cellRawLift_eq_cellRaw_of_coord, quotientMap_cellRaw]

end PolygonalCellCoordinateLift
end SdpBounds
