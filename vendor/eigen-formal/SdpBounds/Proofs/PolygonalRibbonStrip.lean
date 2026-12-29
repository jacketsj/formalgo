import SdpBounds.Proofs.PolygonalSurfaceComponents
import SdpBounds.Proofs.PolygonalSquareMeasure

/-!
# The literal collar--band--collar strip

The band estimate is applied on a normalized rectangle whose physical long
coordinate has length `3/2`: a quarter-unit collar in the source square,
the unit-long edge band, and a quarter-unit collar in the target square.
This file defines that rectangle as one continuous map into the polygonal
quotient.  In particular, equality at the two break points is proved from
the generating square--band gluing equations.
-/

open scoped unitInterval

namespace SdpBounds
namespace PolygonalRibbonStrip

open Multigraph
open PolygonalSurfaceQuotient

variable {G : Multigraph}

/-- Physical transverse parameter on the source end of a band. -/
noncomputable def sourceParam
    (B : RibbonBlueprint G) (e : G.Edge) (u : unitInterval) :
    RibbonBandGluing.AttachmentParam B (e, false) :=
  ⟨B.width e * (u : ℝ), by
    exact mul_nonneg (B.width_pos e).le u.property.1,
    by
      change B.width e * (u : ℝ) ≤ B.width e
      nlinarith [B.width_pos e, u.property.2]⟩

/-- The target attachment is oppositely oriented. -/
noncomputable def targetParam
    (B : RibbonBlueprint G) (e : G.Edge) (u : unitInterval) :
    RibbonBandGluing.AttachmentParam B (e, true) :=
  ⟨B.width e * (1 - (u : ℝ)), by
    exact mul_nonneg (B.width_pos e).le (sub_nonneg.mpr u.property.2),
    by
      change B.width e * (1 - (u : ℝ)) ≤ B.width e
      nlinarith [B.width_pos e, u.property.1]⟩

/-- Inward depth in the source square.  The clamping merely makes this a
total continuous function; on the source sixth it is `1/4 - (3/2)r`. -/
noncomputable def sourceDepth (r : unitInterval) : ℝ :=
  max 0 (1 / 4 - (3 / 2) * (r : ℝ))

/-- Long coordinate in the unit edge rectangle, clamped outside the
middle two thirds. -/
noncomputable def bandLong (r : unitInterval) : ℝ :=
  max 0 (min 1 ((3 / 2) * (r : ℝ) - 1 / 4))

/-- Inward depth in the target square. -/
noncomputable def targetDepth (r : unitInterval) : ℝ :=
  min (1 / 4) (max 0 ((3 / 2) * (r : ℝ) - 5 / 4))

theorem sourceDepth_nonneg (r : unitInterval) :
    0 ≤ sourceDepth r :=
  le_max_left _ _

theorem sourceDepth_le_one (r : unitInterval) :
    sourceDepth r ≤ 1 := by
  unfold sourceDepth
  rw [max_le_iff]
  constructor
  · norm_num
  · have hr := r.property.1
    norm_num at hr ⊢
    linarith

theorem bandLong_mem (r : unitInterval) :
    0 ≤ bandLong r ∧ bandLong r ≤ 1 := by
  constructor
  · exact le_max_left _ _
  · unfold bandLong
    rw [max_le_iff]
    exact ⟨zero_le_one, min_le_left _ _⟩

theorem targetDepth_nonneg (r : unitInterval) :
    0 ≤ targetDepth r := by
  unfold targetDepth
  exact le_min (by norm_num) (le_max_left _ _)

theorem targetDepth_le_one (r : unitInterval) :
    targetDepth r ≤ 1 :=
  (min_le_left _ _).trans (by norm_num)

/-- Source-collar point in the closed vertex square. -/
noncomputable def sourceCollarCell
    (B : RibbonBlueprint G) (e : G.Edge)
    (p : unitInterval × unitInterval) :
    RibbonBandGluing.UnitSquareCell :=
  ⟨(RibbonPlacement.intervalStart B (e, false) +
      B.width e * (p.2 : ℝ),
      sourceDepth p.1), by
    have hstart := RibbonPlacement.intervalStart_nonneg B (e, false)
    have hend := RibbonPlacement.interval_end_le_one B (e, false)
    have hu0 := p.2.property.1
    have hu1 := p.2.property.2
    have hw := B.width_pos e
    change
      0 ≤ RibbonPlacement.intervalStart B (e, false) +
          B.width e * (p.2 : ℝ) ∧
      RibbonPlacement.intervalStart B (e, false) +
          B.width e * (p.2 : ℝ) ≤ 1 ∧
      0 ≤ sourceDepth p.1 ∧ sourceDepth p.1 ≤ 1
    constructor
    · positivity
    constructor
    · change
        RibbonPlacement.intervalStart B (e, false) +
            B.width e * (p.2 : ℝ) ≤ 1
      change
        RibbonPlacement.intervalStart B (e, false) +
            B.width e ≤ 1 at hend
      nlinarith
    exact ⟨sourceDepth_nonneg _, sourceDepth_le_one _⟩⟩

/-- Middle point in the closed edge rectangle. -/
noncomputable def middleBandCell
    (B : RibbonBlueprint G) (e : G.Edge)
    (p : unitInterval × unitInterval) :
    RibbonBandGluing.BandRectangleCell B e :=
  ⟨(bandLong p.1, B.width e * (p.2 : ℝ)), by
    have hx := bandLong_mem p.1
    have hu0 := p.2.property.1
    have hu1 := p.2.property.2
    have hw := B.width_pos e
    exact ⟨hx.1, hx.2, mul_nonneg hw.le hu0, by nlinarith⟩⟩

/-- Target-collar point in the closed target vertex square. -/
noncomputable def targetCollarCell
    (B : RibbonBlueprint G) (e : G.Edge)
    (p : unitInterval × unitInterval) :
    RibbonBandGluing.UnitSquareCell :=
  ⟨(RibbonPlacement.intervalStart B (e, true) +
      B.width e * (1 - (p.2 : ℝ)),
      targetDepth p.1), by
    have hstart := RibbonPlacement.intervalStart_nonneg B (e, true)
    have hend := RibbonPlacement.interval_end_le_one B (e, true)
    have hu0 := p.2.property.1
    have hu1 := p.2.property.2
    have hw := B.width_pos e
    change
      0 ≤ RibbonPlacement.intervalStart B (e, true) +
          B.width e * (1 - (p.2 : ℝ)) ∧
      RibbonPlacement.intervalStart B (e, true) +
          B.width e * (1 - (p.2 : ℝ)) ≤ 1 ∧
      0 ≤ targetDepth p.1 ∧ targetDepth p.1 ≤ 1
    constructor
    · positivity
    constructor
    · change
        RibbonPlacement.intervalStart B (e, true) +
            B.width e * (1 - (p.2 : ℝ)) ≤ 1
      change
        RibbonPlacement.intervalStart B (e, true) +
            B.width e ≤ 1 at hend
      nlinarith
    exact ⟨targetDepth_nonneg _, targetDepth_le_one _⟩⟩

/-- The source collar, as a map into the quotient. -/
noncomputable def sourceMap
    (B : RibbonBlueprint G) (e : G.Edge) :
    unitInterval × unitInterval → PolygonalSurface B :=
  fun p => squareMap B (G.source e) (sourceCollarCell B e p)

/-- The central edge band, as a map into the quotient. -/
noncomputable def middleMap
    (B : RibbonBlueprint G) (e : G.Edge) :
    unitInterval × unitInterval → PolygonalSurface B :=
  fun p => bandMap B e (middleBandCell B e p)

/-- The target collar, as a map into the quotient. -/
noncomputable def targetMap
    (B : RibbonBlueprint G) (e : G.Edge) :
    unitInterval × unitInterval → PolygonalSurface B :=
  fun p => squareMap B (G.target e) (targetCollarCell B e p)

theorem continuous_sourceMap
    (B : RibbonBlueprint G) (e : G.Edge) :
    Continuous (sourceMap B e) := by
  apply (continuous_squareMap B (G.source e)).comp
  apply Continuous.subtype_mk
  unfold sourceDepth
  fun_prop

theorem continuous_middleMap
    (B : RibbonBlueprint G) (e : G.Edge) :
    Continuous (middleMap B e) := by
  apply (continuous_bandMap B e).comp
  apply Continuous.subtype_mk
  unfold bandLong
  fun_prop

theorem continuous_targetMap
    (B : RibbonBlueprint G) (e : G.Edge) :
    Continuous (targetMap B e) := by
  apply (continuous_squareMap B (G.target e)).comp
  apply Continuous.subtype_mk
  unfold targetDepth
  fun_prop

private theorem source_eq_middle_at_break
    (B : RibbonBlueprint G) (e : G.Edge)
    (p : unitInterval × unitInterval)
    (hp : (p.1 : ℝ) = 1 / 6) :
    sourceMap B e p = middleMap B e p := by
  let t := sourceParam B e p.2
  have hs :
      sourceCollarCell B e p =
        RibbonBandGluing.squareAttach B (e, false) t := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change sourceDepth p.1 = 0
      simp [sourceDepth, hp]
      norm_num
  have hb :
      middleBandCell B e p =
        RibbonBandGluing.bandAttach B (e, false) t := by
    apply Subtype.ext
    apply Prod.ext
    · change bandLong p.1 = 0
      simp [bandLong, hp]
      norm_num
    · rfl
  rw [sourceMap, middleMap, hs, hb]
  exact square_band_eq B (e, false) t

private theorem middle_eq_target_at_break
    (B : RibbonBlueprint G) (e : G.Edge)
    (p : unitInterval × unitInterval)
    (hp : (p.1 : ℝ) = 5 / 6) :
    middleMap B e p = targetMap B e p := by
  let t := targetParam B e p.2
  have hb :
      middleBandCell B e p =
        RibbonBandGluing.bandAttach B (e, true) t := by
    apply Subtype.ext
    apply Prod.ext
    · change bandLong p.1 = 1
      simp [bandLong, hp]
      norm_num
    · change B.width e * (p.2 : ℝ) =
        B.width e - B.width e * (1 - (p.2 : ℝ))
      ring
  have ht :
      targetCollarCell B e p =
        RibbonBandGluing.squareAttach B (e, true) t := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change targetDepth p.1 = 0
      simp [targetDepth, hp]
      norm_num
  rw [middleMap, targetMap, hb, ht]
  exact (square_band_eq B (e, true) t).symm

/-- The exact normalized strip used in the band estimate. -/
noncomputable def stripMap
    (B : RibbonBlueprint G) (e : G.Edge) :
    unitInterval × unitInterval → PolygonalSurface B :=
  fun p =>
    if (p.1 : ℝ) ≤ 1 / 6 then sourceMap B e p
    else if (p.1 : ℝ) ≤ 5 / 6 then middleMap B e p
    else targetMap B e p

theorem continuous_stripMap
    (B : RibbonBlueprint G) (e : G.Edge) :
    Continuous (stripMap B e) := by
  unfold stripMap
  apply Continuous.if_le
      (continuous_sourceMap B e)
      (Continuous.if_le
        (continuous_middleMap B e)
        (continuous_targetMap B e)
        (by fun_prop) (by fun_prop)
        (fun p hp => middle_eq_target_at_break B e p hp))
      (by fun_prop) (by fun_prop)
  intro p hp
  have hle : (p.1 : ℝ) ≤ 5 / 6 := by
    rw [hp]
    norm_num
  rw [if_pos hle]
  exact source_eq_middle_at_break B e p hp

/-- Every strip lies in the rotation-system component of its source. -/
theorem componentMap_stripMap
    (B : RibbonBlueprint G) (e : G.Edge)
    (p : unitInterval × unitInterval) :
    PolygonalSurfaceComponents.componentMap B (stripMap B e p) =
      B.rotationSystem.componentOf (G.source e) := by
  unfold stripMap
  split_ifs
  · rfl
  · rfl
  · exact B.rotationSystem.component_sound e |>.symm

/-- A strip whose source belongs to `c`, with codomain restricted to the
actual component surface. -/
noncomputable def componentStripMap
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c) :
    unitInterval × unitInterval →
      PolygonalSurfaceComponents.ComponentSurface B c :=
  fun p => ⟨stripMap B e p, by
    rw [componentMap_stripMap B e p]
    exact he⟩

theorem continuous_componentStripMap
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c) :
    Continuous (componentStripMap B c e he) :=
  Continuous.subtype_mk (continuous_stripMap B e) _

end PolygonalRibbonStrip
end SdpBounds
