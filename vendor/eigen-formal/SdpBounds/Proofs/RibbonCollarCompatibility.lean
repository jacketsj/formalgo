import SdpBounds.Proofs.AffineCollarAverages
import SdpBounds.Proofs.DominantRibbonFunctions
import SdpBounds.Proofs.RibbonAnalyticAssembly
import SdpBounds.Proofs.UnitRibbonCollars

/-!
# Exact compatibility of square and strip collar averages

This file transports the real affine identities from
`AffineCollarAverages` through the probability unit-square subtype and then
applies them to the literal strip map.  The result is the exact equality
required by `RibbonAnalyticAssembly.Data.collar_compatibility`, including
the reversed parameterization at the target end.
-/

open scoped unitInterval ENNReal

namespace SdpBounds
namespace RibbonCollarCompatibility

open MeasureTheory Set
open Multigraph
open UnitRibbonCollars
open AffineCollarAverages

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Coordinatewise coercion from the probability unit square to the real
plane. -/
def unitSquareCoe :
    unitInterval × unitInterval → ℝ × ℝ :=
  Prod.map ((↑) : unitInterval → ℝ) ((↑) : unitInterval → ℝ)

theorem measurableEmbedding_unitSquareCoe :
    MeasurableEmbedding unitSquareCoe :=
  unitInterval.measurableEmbedding_coe.prodMap
    unitInterval.measurableEmbedding_coe

theorem measurePreserving_unitSquareCoe :
    MeasurePreserving unitSquareCoe
      SquareEstimate.squareMeasure
      (((volume : Measure ℝ).restrict (Set.Icc 0 1)).prod
        ((volume : Measure ℝ).restrict (Set.Icc 0 1))) :=
  unitInterval.measurePreserving_coe.prod
    unitInterval.measurePreserving_coe

/-- Continuous extension of a function on the closed unit square to the
whole real coordinate plane, obtained by clamping both coordinates. -/
noncomputable def ambientExtension
    (F : unitInterval × unitInterval → E) :
    ℝ × ℝ → E :=
  fun p =>
    F (Set.projIcc 0 1 (by norm_num) p.1,
      Set.projIcc 0 1 (by norm_num) p.2)

theorem continuous_ambientExtension
    (F : unitInterval × unitInterval → E)
    (hF : Continuous F) :
    Continuous (ambientExtension F) := by
  exact hF.comp
    ((continuous_projIcc.comp continuous_fst).prodMk
      (continuous_projIcc.comp continuous_snd))

@[simp]
theorem ambientExtension_unitSquareCoe
    (F : unitInterval × unitInterval → E)
    (p : unitInterval × unitInterval) :
    ambientExtension F (unitSquareCoe p) = F p := by
  unfold ambientExtension unitSquareCoe
  change
    F (Set.projIcc 0 1 (by norm_num) (p.1 : ℝ),
      Set.projIcc 0 1 (by norm_num) (p.2 : ℝ)) = F p
  rw [Set.projIcc_of_mem (h := by norm_num) p.1.property,
    Set.projIcc_of_mem (h := by norm_num) p.2.property]

/-- The product of the two restricted real unit-interval measures is
Lebesgue measure restricted to the real unit square. -/
theorem restrictedUnitSquare_prod :
    ((volume : Measure ℝ).restrict (Set.Icc 0 1)).prod
        ((volume : Measure ℝ).restrict (Set.Icc 0 1)) =
      ((volume : Measure ℝ).prod volume).restrict
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
  Measure.prod_restrict _ _

/-- Set averages on the subtype unit square equal real-plane set averages
on any set contained in the real unit square. -/
theorem setAverage_preimage_unitSquareCoe
    (F : unitInterval × unitInterval → E)
    (S : Set (ℝ × ℝ))
    (hS : S ⊆ Set.Icc 0 1 ×ˢ Set.Icc 0 1) :
    (⨍ p in unitSquareCoe ⁻¹' S, F p
        ∂SquareEstimate.squareMeasure) =
      ⨍ p in S, ambientExtension F p
        ∂((volume : Measure ℝ).prod volume) := by
  let ν : Measure (ℝ × ℝ) :=
    ((volume : Measure ℝ).restrict (Set.Icc 0 1)).prod
      ((volume : Measure ℝ).restrict (Set.Icc 0 1))
  let ρ : Measure (ℝ × ℝ) :=
    (volume : Measure ℝ).prod volume
  have hν : ν = ρ.restrict
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    restrictedUnitSquare_prod
  have hrest : ν.restrict S = ρ.restrict S := by
    rw [hν, Measure.restrict_restrict_of_subset hS]
  have hint :
      (∫ p in unitSquareCoe ⁻¹' S, F p
          ∂SquareEstimate.squareMeasure) =
        ∫ p in S, ambientExtension F p ∂ρ := by
    calc
      (∫ p in unitSquareCoe ⁻¹' S, F p
          ∂SquareEstimate.squareMeasure) =
          ∫ p in unitSquareCoe ⁻¹' S,
            ambientExtension F (unitSquareCoe p)
            ∂SquareEstimate.squareMeasure := by
        apply integral_congr_ae
        filter_upwards with p
        rw [ambientExtension_unitSquareCoe]
      _ = ∫ p in S, ambientExtension F p ∂ν := by
        exact
          (measurePreserving_unitSquareCoe.setIntegral_preimage_emb
            measurableEmbedding_unitSquareCoe
            (ambientExtension F) S)
      _ = ∫ p in S, ambientExtension F p ∂ρ := by
        change
          (∫ p, ambientExtension F p ∂ν.restrict S) =
            ∫ p, ambientExtension F p ∂ρ.restrict S
        rw [hrest]
  have hmeasure :
      SquareEstimate.squareMeasure.real
          (unitSquareCoe ⁻¹' S) =
        ρ.real S := by
    have hm :=
      measurePreserving_unitSquareCoe.measure_preimage_emb
        measurableEmbedding_unitSquareCoe S
    rw [measureReal_def, measureReal_def, hm]
    change ENNReal.toReal (ν S) = ENNReal.toReal (ρ S)
    have hsrest :
        ν S = ρ S := by
      have := congrArg (fun μ : Measure (ℝ × ℝ) => μ S) hrest
      simpa using this
    rw [hsrest]
  rw [setAverage_eq, setAverage_eq, hmeasure, hint]

variable {G : Multigraph}

/-- The real collar rectangle lies inside the real unit square for every
reserved ribbon interval. -/
theorem collarRectangle_subset_unitSquare
    (B : RibbonBlueprint G) (d : G.Dart) :
    collarRectangle (RibbonPlacement.intervalStart B d)
        (B.width d.1) ⊆
      Set.Icc 0 1 ×ˢ Set.Icc 0 1 := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hs := RibbonPlacement.intervalStart_nonneg B d
  have he := RibbonPlacement.interval_end_le_one B d
  exact
    ⟨⟨hs.trans hx.1, hx.2.le.trans he⟩,
      ⟨hy.1, hy.2.le.trans (by norm_num)⟩⟩

/-- The subtype preimage of the real collar rectangle is literally the
collar region already used by the square estimate. -/
theorem preimage_collarRectangle
    (B : RibbonBlueprint G) (d : G.Dart) :
    unitSquareCoe ⁻¹'
        collarRectangle (RibbonPlacement.intervalStart B d)
          (B.width d.1) =
      unitCollarRegion B d := by
  ext p
  simp only [Set.mem_preimage, collarRectangle, Set.mem_prod,
    Set.mem_Ico, unitSquareCoe, Prod.map_apply, Prod.fst, Prod.snd,
    unitCollarRegion, unitDartInterval, unitIntervalStart,
    unitIntervalEnd, quarter, RibbonBlueprint.dartWidth]
  rfl

/-- A collar average of a continuous subtype-square function can be read
as the corresponding normalized real-coordinate collar average. -/
theorem unitCollar_setAverage_eq_ambient
    (B : RibbonBlueprint G) (d : G.Dart)
    (F : unitInterval × unitInterval → E)
    (hF : Continuous F) :
    (⨍ p in unitCollarRegion B d, F p
        ∂SquareEstimate.squareMeasure) =
      ⨍ p in
          collarRectangle (RibbonPlacement.intervalStart B d)
            (B.width d.1),
        ambientExtension F p
        ∂((volume : Measure ℝ).prod volume) := by
  rw [← preimage_collarRectangle B d]
  exact setAverage_preimage_unitSquareCoe F _
    (collarRectangle_subset_unitSquare B d)

/-- Normalized unit-square coordinates of the source collar part of the
literal strip. -/
noncomputable def sourceSquarePoint
    (B : RibbonBlueprint G) (e : G.Edge)
    (p : unitInterval × unitInterval) :
    unitInterval × unitInterval :=
  (⟨RibbonPlacement.intervalStart B (e, false) +
      B.width e * (p.2 : ℝ), by
    have hs := RibbonPlacement.intervalStart_nonneg B (e, false)
    have he := RibbonPlacement.interval_end_le_one B (e, false)
    have hw := B.width_pos e
    have hu0 := p.2.property.1
    have hu1 := p.2.property.2
    change
      RibbonPlacement.intervalStart B (e, false) +
          B.width e ≤ 1 at he
    exact
      ⟨add_nonneg hs (mul_nonneg hw.le hu0), by
        nlinarith⟩⟩,
   ⟨PolygonalRibbonStrip.sourceDepth p.1,
      PolygonalRibbonStrip.sourceDepth_nonneg p.1,
      PolygonalRibbonStrip.sourceDepth_le_one p.1⟩)

/-- Normalized unit-square coordinates of the target collar part. -/
noncomputable def targetSquarePoint
    (B : RibbonBlueprint G) (e : G.Edge)
    (p : unitInterval × unitInterval) :
    unitInterval × unitInterval :=
  (⟨RibbonPlacement.intervalStart B (e, true) +
      B.width e * (1 - (p.2 : ℝ)), by
    have hs := RibbonPlacement.intervalStart_nonneg B (e, true)
    have he := RibbonPlacement.interval_end_le_one B (e, true)
    have hw := B.width_pos e
    have hu0 := p.2.property.1
    have hu1 := p.2.property.2
    change
      RibbonPlacement.intervalStart B (e, true) +
          B.width e ≤ 1 at he
    exact
      ⟨add_nonneg hs
          (mul_nonneg hw.le (sub_nonneg.mpr hu1)), by
        nlinarith⟩⟩,
   ⟨PolygonalRibbonStrip.targetDepth p.1,
      PolygonalRibbonStrip.targetDepth_nonneg p.1,
      PolygonalRibbonStrip.targetDepth_le_one p.1⟩)

theorem unitSquareCell_sourceSquarePoint
    (B : RibbonBlueprint G) (e : G.Edge)
    (p : unitInterval × unitInterval) :
    PolygonalSquareMeasure.unitSquareCell
        (sourceSquarePoint B e p) =
      PolygonalRibbonStrip.sourceCollarCell B e p := by
  apply Subtype.ext
  rfl

theorem unitSquareCell_targetSquarePoint
    (B : RibbonBlueprint G) (e : G.Edge)
    (p : unitInterval × unitInterval) :
    PolygonalSquareMeasure.unitSquareCell
        (targetSquarePoint B e p) =
      PolygonalRibbonStrip.targetCollarCell B e p := by
  apply Subtype.ext
  rfl

/-- Clamping the explicit affine source coordinates gives exactly
`sourceSquarePoint`. -/
theorem ambientExtension_sourceSquarePoint
    (B : RibbonBlueprint G) (e : G.Edge)
    (F : unitInterval × unitInterval → E)
    (p : unitInterval × unitInterval) :
    ambientExtension F
        (RibbonPlacement.intervalStart B (e, false) +
            B.width e * (p.2 : ℝ),
          1 / 4 - (3 / 2) * (p.1 : ℝ)) =
      F (sourceSquarePoint B e p) := by
  unfold ambientExtension sourceSquarePoint
  apply congrArg F
  apply Prod.ext
  · apply Subtype.ext
    rw [Set.coe_projIcc]
    have hs := RibbonPlacement.intervalStart_nonneg B (e, false)
    have he := RibbonPlacement.interval_end_le_one B (e, false)
    have hw := B.width_pos e
    have hu0 := p.2.property.1
    have hu1 := p.2.property.2
    change
      RibbonPlacement.intervalStart B (e, false) +
          B.width e ≤ 1 at he
    change
      max 0 (min 1
        (RibbonPlacement.intervalStart B (e, false) +
          B.width e * (p.2 : ℝ))) =
        RibbonPlacement.intervalStart B (e, false) +
          B.width e * (p.2 : ℝ)
    rw [min_eq_right (by nlinarith),
      max_eq_right
        (add_nonneg hs (mul_nonneg hw.le hu0))]
  · apply Subtype.ext
    rw [Set.coe_projIcc]
    have hr0 := p.1.property.1
    have hr1 := p.1.property.2
    change
      max 0 (min 1
        (1 / 4 - (3 / 2) * (p.1 : ℝ))) =
        PolygonalRibbonStrip.sourceDepth p.1
    rw [min_eq_right (by nlinarith)]
    rfl

/-- The analogous clamping identity at the target end. -/
theorem ambientExtension_targetSquarePoint
    (B : RibbonBlueprint G) (e : G.Edge)
    (F : unitInterval × unitInterval → E)
    (p : unitInterval × unitInterval) :
    ambientExtension F
        (RibbonPlacement.intervalStart B (e, true) +
            B.width e * (1 - (p.2 : ℝ)),
          (3 / 2) * (p.1 : ℝ) - 5 / 4) =
      F (targetSquarePoint B e p) := by
  unfold ambientExtension targetSquarePoint
  apply congrArg F
  apply Prod.ext
  · apply Subtype.ext
    rw [Set.coe_projIcc]
    have hs := RibbonPlacement.intervalStart_nonneg B (e, true)
    have he := RibbonPlacement.interval_end_le_one B (e, true)
    have hw := B.width_pos e
    have hu0 := p.2.property.1
    have hu1 := p.2.property.2
    change
      RibbonPlacement.intervalStart B (e, true) +
          B.width e ≤ 1 at he
    change
      max 0 (min 1
        (RibbonPlacement.intervalStart B (e, true) +
          B.width e * (1 - (p.2 : ℝ)))) =
        RibbonPlacement.intervalStart B (e, true) +
          B.width e * (1 - (p.2 : ℝ))
    rw [min_eq_right (by nlinarith),
      max_eq_right
        (add_nonneg hs
          (mul_nonneg hw.le (sub_nonneg.mpr hu1)))]
  · apply Subtype.ext
    rw [Set.coe_projIcc]
    have hr0 := p.1.property.1
    have hr1 := p.1.property.2
    change
      max 0 (min 1
        ((3 / 2) * (p.1 : ℝ) - 5 / 4)) =
        PolygonalRibbonStrip.targetDepth p.1
    rw [min_eq_right (by nlinarith)]
    unfold PolygonalRibbonStrip.targetDepth
    change
      max 0 ((3 / 2) * (p.1 : ℝ) - 5 / 4) =
        min (1 / 4)
          (max 0 ((3 / 2) * (p.1 : ℝ) - 5 / 4))
    rw [min_eq_right]
    exact max_le (by norm_num) (by nlinarith)

/-- Exact source-collar average in normalized subtype coordinates. -/
theorem sourceSquarePoint_average
    (B : RibbonBlueprint G) (e : G.Edge)
    (F : unitInterval × unitInterval → E)
    (hF : Continuous F) :
    (∫ r : unitInterval,
        (∫ u : unitInterval,
          F (sourceSquarePoint B e (r, u))
          ∂(volume : Measure unitInterval))
        ∂BandEndMeasures.leftEndMeasure) =
      ⨍ p in unitCollarRegion B (e, false), F p
        ∂SquareEstimate.squareMeasure := by
  calc
    (∫ r : unitInterval,
        (∫ u : unitInterval,
          F (sourceSquarePoint B e (r, u))
          ∂(volume : Measure unitInterval))
        ∂BandEndMeasures.leftEndMeasure) =
        ∫ r : unitInterval,
          (∫ u : unitInterval,
            ambientExtension F
              (RibbonPlacement.intervalStart B (e, false) +
                  B.width e * (u : ℝ),
                1 / 4 - (3 / 2) * (r : ℝ))
            ∂(volume : Measure unitInterval))
          ∂BandEndMeasures.leftEndMeasure := by
      apply integral_congr_ae
      filter_upwards with r
      apply integral_congr_ae
      filter_upwards with u
      exact (ambientExtension_sourceSquarePoint
        B e F (r, u)).symm
    _ = ⨍ p in
          collarRectangle
            (RibbonPlacement.intervalStart B (e, false))
            (B.width e),
          ambientExtension F p
          ∂((volume : Measure ℝ).prod volume) :=
      sourceParameterAverage_eq_setAverage
        (ambientExtension F) (continuous_ambientExtension F hF)
        (RibbonPlacement.intervalStart B (e, false))
        (B.width e) (B.width_pos e)
    _ = ⨍ p in unitCollarRegion B (e, false), F p
          ∂SquareEstimate.squareMeasure :=
      (unitCollar_setAverage_eq_ambient B (e, false) F hF).symm

/-- Exact target-collar average, including reversal of the transverse
coordinate. -/
theorem targetSquarePoint_average
    (B : RibbonBlueprint G) (e : G.Edge)
    (F : unitInterval × unitInterval → E)
    (hF : Continuous F) :
    (∫ r : unitInterval,
        (∫ u : unitInterval,
          F (targetSquarePoint B e (r, u))
          ∂(volume : Measure unitInterval))
        ∂BandEndMeasures.rightEndMeasure) =
      ⨍ p in unitCollarRegion B (e, true), F p
        ∂SquareEstimate.squareMeasure := by
  calc
    (∫ r : unitInterval,
        (∫ u : unitInterval,
          F (targetSquarePoint B e (r, u))
          ∂(volume : Measure unitInterval))
        ∂BandEndMeasures.rightEndMeasure) =
        ∫ r : unitInterval,
          (∫ u : unitInterval,
            ambientExtension F
              (RibbonPlacement.intervalStart B (e, true) +
                  B.width e * (1 - (u : ℝ)),
                (3 / 2) * (r : ℝ) - 5 / 4)
            ∂(volume : Measure unitInterval))
          ∂BandEndMeasures.rightEndMeasure := by
      apply integral_congr_ae
      filter_upwards with r
      apply integral_congr_ae
      filter_upwards with u
      exact (ambientExtension_targetSquarePoint
        B e F (r, u)).symm
    _ = ⨍ p in
          collarRectangle
            (RibbonPlacement.intervalStart B (e, true))
            (B.width e),
          ambientExtension F p
          ∂((volume : Measure ℝ).prod volume) :=
      targetParameterAverage_eq_setAverage
        (ambientExtension F) (continuous_ambientExtension F hF)
        (RibbonPlacement.intervalStart B (e, true))
        (B.width e) (B.width_pos e)
    _ = ⨍ p in unitCollarRegion B (e, true), F p
          ∂SquareEstimate.squareMeasure :=
      (unitCollar_setAverage_eq_ambient B (e, true) F hF).symm

open PolygonalSurfaceComponents

/-- On the first sixth, the literal quotient strip is the source-square
parameterization in normalized coordinates. -/
theorem stripFunction_eq_sourceVertexFunction
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (F : ComponentSurface B c → E) (z : E)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c)
    (p : unitInterval × unitInterval)
    (hp : (p.1 : ℝ) < 1 / 6) :
    DominantRibbonFunctions.stripFunction B c F z e p =
      DominantRibbonFunctions.vertexFunction B c F z
        (G.source e) (sourceSquarePoint B e p) := by
  simp only [DominantRibbonFunctions.stripFunction,
    DominantRibbonFunctions.vertexFunction, dif_pos he]
  apply congrArg F
  apply Subtype.ext
  unfold PolygonalRibbonStrip.componentStripMap
  change
    PolygonalRibbonStrip.stripMap B e p =
      PolygonalSurfaceQuotient.squareMap B (G.source e)
        (PolygonalSquareMeasure.unitSquareCell
          (sourceSquarePoint B e p))
  unfold PolygonalRibbonStrip.stripMap
  rw [if_pos hp.le]
  unfold PolygonalRibbonStrip.sourceMap
  rw [unitSquareCell_sourceSquarePoint]

/-- On the last sixth, the literal quotient strip is the target-square
parameterization, with its transverse coordinate reversed. -/
theorem stripFunction_eq_targetVertexFunction
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (F : ComponentSurface B c → E) (z : E)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c)
    (p : unitInterval × unitInterval)
    (hp : 5 / 6 < (p.1 : ℝ)) :
    DominantRibbonFunctions.stripFunction B c F z e p =
      DominantRibbonFunctions.vertexFunction B c F z
        (G.target e) (targetSquarePoint B e p) := by
  have het :
      B.rotationSystem.componentOf (G.target e) = c :=
    (B.rotationSystem.component_sound e).symm.trans he
  simp only [DominantRibbonFunctions.stripFunction,
    DominantRibbonFunctions.vertexFunction, dif_pos he, dif_pos het]
  apply congrArg F
  apply Subtype.ext
  unfold PolygonalRibbonStrip.componentStripMap
  change
    PolygonalRibbonStrip.stripMap B e p =
      PolygonalSurfaceQuotient.squareMap B (G.target e)
        (PolygonalSquareMeasure.unitSquareCell
          (targetSquarePoint B e p))
  unfold PolygonalRibbonStrip.stripMap
  rw [if_neg (by linarith : ¬(p.1 : ℝ) ≤ 1 / 6)]
  rw [if_neg (not_le.mpr hp)]
  unfold PolygonalRibbonStrip.targetMap
  rw [unitSquareCell_targetSquarePoint]

/-- The first strip-end average is exactly the collar average on its source
vertex square. -/
theorem sourceStrip_average
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (F : ComponentSurface B c → E) (hF : Continuous F)
    (z : E) (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c) :
    (∫ r : unitInterval,
        (∫ u : unitInterval,
          DominantRibbonFunctions.stripFunction B c F z e (r, u)
          ∂(volume : Measure unitInterval))
        ∂BandEndMeasures.leftEndMeasure) =
      ⨍ p in unitCollarRegion B (e, false),
        DominantRibbonFunctions.vertexFunction B c F z
          (G.source e) p
        ∂SquareEstimate.squareMeasure := by
  have hvertex :
      Continuous
        (DominantRibbonFunctions.vertexFunction B c F z
          (G.source e)) :=
    DominantRibbonFunctions.continuous_vertexFunction
      B c F hF z (G.source e)
  calc
    (∫ r : unitInterval,
        (∫ u : unitInterval,
          DominantRibbonFunctions.stripFunction B c F z e (r, u)
          ∂(volume : Measure unitInterval))
        ∂BandEndMeasures.leftEndMeasure) =
        ∫ r : unitInterval,
          (∫ u : unitInterval,
            DominantRibbonFunctions.vertexFunction B c F z
              (G.source e) (sourceSquarePoint B e (r, u))
            ∂(volume : Measure unitInterval))
          ∂BandEndMeasures.leftEndMeasure := by
      rw [AffineCollarAverages.integral_leftEndMeasure,
        AffineCollarAverages.integral_leftEndMeasure]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ico
      intro r hr
      apply integral_congr_ae
      filter_upwards with u
      exact stripFunction_eq_sourceVertexFunction
        B c F z e he (r, u) hr.2
    _ = ⨍ p in unitCollarRegion B (e, false),
          DominantRibbonFunctions.vertexFunction B c F z
            (G.source e) p
          ∂SquareEstimate.squareMeasure :=
      sourceSquarePoint_average B e
        (DominantRibbonFunctions.vertexFunction B c F z
          (G.source e)) hvertex

/-- The last strip-end average is exactly the target vertex collar
average. -/
theorem targetStrip_average
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (F : ComponentSurface B c → E) (hF : Continuous F)
    (z : E) (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c) :
    (∫ r : unitInterval,
        (∫ u : unitInterval,
          DominantRibbonFunctions.stripFunction B c F z e (r, u)
          ∂(volume : Measure unitInterval))
        ∂BandEndMeasures.rightEndMeasure) =
      ⨍ p in unitCollarRegion B (e, true),
        DominantRibbonFunctions.vertexFunction B c F z
          (G.target e) p
        ∂SquareEstimate.squareMeasure := by
  have hvertex :
      Continuous
        (DominantRibbonFunctions.vertexFunction B c F z
          (G.target e)) :=
    DominantRibbonFunctions.continuous_vertexFunction
      B c F hF z (G.target e)
  calc
    (∫ r : unitInterval,
        (∫ u : unitInterval,
          DominantRibbonFunctions.stripFunction B c F z e (r, u)
          ∂(volume : Measure unitInterval))
        ∂BandEndMeasures.rightEndMeasure) =
        ∫ r : unitInterval,
          (∫ u : unitInterval,
            DominantRibbonFunctions.vertexFunction B c F z
              (G.target e) (targetSquarePoint B e (r, u))
            ∂(volume : Measure unitInterval))
          ∂BandEndMeasures.rightEndMeasure := by
      rw [AffineCollarAverages.integral_rightEndMeasure,
        AffineCollarAverages.integral_rightEndMeasure]
      congr 1
      rw [integral_Ico_eq_integral_Ioc,
        integral_Ico_eq_integral_Ioc]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      apply integral_congr_ae
      filter_upwards with u
      exact stripFunction_eq_targetVertexFunction
        B c F z e he (r, u) hr.1
    _ = ⨍ p in unitCollarRegion B (e, true),
          DominantRibbonFunctions.vertexFunction B c F z
            (G.target e) p
          ∂SquareEstimate.squareMeasure :=
      targetSquarePoint_average B e
        (DominantRibbonFunctions.vertexFunction B c F z
          (G.target e)) hvertex

/-- Ready-to-use assembly theorem: whenever the square and rectangle
analytic packages have the literal pulled-back vertex and strip functions
as their `F` fields, their dart-indexed collar averages agree exactly. -/
theorem collarCompatibility_of_pullbacks
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (F : ComponentSurface B c → E) (hF : Continuous F)
    (z : E)
    (S : VertexSquareAssembly.Data G E)
    (T : RectangleBandAssembly.Data G E B)
    (hS :
      ∀ (v : G.Vertex) (p : unitInterval × unitInterval),
        S.F v p =
          DominantRibbonFunctions.vertexFunction B c F z v p)
    (hT :
      ∀ (e : G.Edge) (p : unitInterval × unitInterval),
        T.F e p =
          DominantRibbonFunctions.stripFunction B c F z e p) :
    ∀ d : G.Dart,
      VertexSquareAssembly.Data.collarAverage B S d =
        AveragedBandAssembly.ScaledData.collarAverage
          T.toScaledData d := by
  have hcollar_ne_zero (d : G.Dart) :
      SquareEstimate.squareMeasure (unitCollarRegion B d) ≠ 0 := by
    intro hzero
    have hreal :=
      squareMeasure_real_unitCollarRegion B d
    rw [measureReal_def, hzero] at hreal
    simp only [ENNReal.toReal_zero] at hreal
    have hw := B.width_pos d.1
    nlinarith
  rintro ⟨e, b⟩
  by_cases he :
      B.rotationSystem.componentOf (G.source e) = c
  · cases b with
    | false =>
        unfold VertexSquareAssembly.Data.collarAverage
        unfold AveragedBandAssembly.ScaledData.collarAverage
        unfold AveragedBandAssembly.ScaledData.leftAverage
        unfold RectangleBandAssembly.Data.toScaledData
        unfold RectangleBandAssembly.Data.H
        unfold CrossSectionAveraging.crossSection
        rw [show G.dartVertex (e, false) = G.source e by rfl]
        change
          (⨍ p in unitCollarRegion B (e, false),
              S.F (G.source e) p
              ∂SquareEstimate.squareMeasure) =
            ∫ r : unitInterval,
              (∫ u : unitInterval, T.F e (r, u))
              ∂BandEndMeasures.leftEndMeasure
        calc
          (⨍ p in unitCollarRegion B (e, false),
              S.F (G.source e) p
              ∂SquareEstimate.squareMeasure) =
              ⨍ p in unitCollarRegion B (e, false),
                DominantRibbonFunctions.vertexFunction B c F z
                  (G.source e) p
                ∂SquareEstimate.squareMeasure := by
            apply setAverage_congr_fun
              (measurableSet_unitCollarRegion B (e, false))
            filter_upwards with p
            intro _hp
            exact hS (G.source e) p
          _ = ∫ r : unitInterval,
                (∫ u : unitInterval,
                  DominantRibbonFunctions.stripFunction
                    B c F z e (r, u))
                ∂BandEndMeasures.leftEndMeasure :=
            (sourceStrip_average B c F hF z e he).symm
          _ = ∫ r : unitInterval,
                (∫ u : unitInterval, T.F e (r, u))
                ∂BandEndMeasures.leftEndMeasure := by
            apply integral_congr_ae
            filter_upwards with r
            apply integral_congr_ae
            filter_upwards with u
            exact (hT e (r, u)).symm
    | true =>
        unfold VertexSquareAssembly.Data.collarAverage
        unfold AveragedBandAssembly.ScaledData.collarAverage
        unfold AveragedBandAssembly.ScaledData.rightAverage
        unfold RectangleBandAssembly.Data.toScaledData
        unfold RectangleBandAssembly.Data.H
        unfold CrossSectionAveraging.crossSection
        rw [show G.dartVertex (e, true) = G.target e by rfl]
        change
          (⨍ p in unitCollarRegion B (e, true),
              S.F (G.target e) p
              ∂SquareEstimate.squareMeasure) =
            ∫ r : unitInterval,
              (∫ u : unitInterval, T.F e (r, u))
              ∂BandEndMeasures.rightEndMeasure
        calc
          (⨍ p in unitCollarRegion B (e, true),
              S.F (G.target e) p
              ∂SquareEstimate.squareMeasure) =
              ⨍ p in unitCollarRegion B (e, true),
                DominantRibbonFunctions.vertexFunction B c F z
                  (G.target e) p
                ∂SquareEstimate.squareMeasure := by
            apply setAverage_congr_fun
              (measurableSet_unitCollarRegion B (e, true))
            filter_upwards with p
            intro _hp
            exact hS (G.target e) p
          _ = ∫ r : unitInterval,
                (∫ u : unitInterval,
                  DominantRibbonFunctions.stripFunction
                    B c F z e (r, u))
                ∂BandEndMeasures.rightEndMeasure :=
            (targetStrip_average B c F hF z e he).symm
          _ = ∫ r : unitInterval,
                (∫ u : unitInterval, T.F e (r, u))
                ∂BandEndMeasures.rightEndMeasure := by
            apply integral_congr_ae
            filter_upwards with r
            apply integral_congr_ae
            filter_upwards with u
            exact (hT e (r, u)).symm
  · have het :
        B.rotationSystem.componentOf (G.target e) ≠ c := by
      intro h
      apply he
      exact (B.rotationSystem.component_sound e).trans h
    cases b with
    | false =>
        unfold VertexSquareAssembly.Data.collarAverage
        unfold AveragedBandAssembly.ScaledData.collarAverage
        unfold AveragedBandAssembly.ScaledData.leftAverage
        unfold RectangleBandAssembly.Data.toScaledData
        unfold RectangleBandAssembly.Data.H
        unfold CrossSectionAveraging.crossSection
        rw [show G.dartVertex (e, false) = G.source e by rfl]
        simp_rw [hS, hT]
        simp [DominantRibbonFunctions.vertexFunction,
          DominantRibbonFunctions.stripFunction, he]
        exact setAverage_const
          (hcollar_ne_zero (e, false))
          (measure_ne_top _ _) z
    | true =>
        unfold VertexSquareAssembly.Data.collarAverage
        unfold AveragedBandAssembly.ScaledData.collarAverage
        unfold AveragedBandAssembly.ScaledData.rightAverage
        unfold RectangleBandAssembly.Data.toScaledData
        unfold RectangleBandAssembly.Data.H
        unfold CrossSectionAveraging.crossSection
        rw [show G.dartVertex (e, true) = G.target e by rfl]
        simp_rw [hS, hT]
        simp [DominantRibbonFunctions.vertexFunction,
          DominantRibbonFunctions.stripFunction, he, het]
        exact setAverage_const
          (hcollar_ne_zero (e, true))
          (measure_ne_top _ _) z

end RibbonCollarCompatibility
end SdpBounds
