import SdpBounds.Proofs.ComplexAffineGroupoid
import SdpBounds.Proofs.PolygonalSeamOverlap

/-!
# Analytic transitions between seams and adjacent strict cells

The point-set overlap recognition from `PolygonalSeamOverlap`, together
with the literal formulas in `PolygonalFlatCompatibility`, proves that the
six basic seam-to-cell changes of coordinates are restrictions of
nonconstant complex-affine maps.
-/

open scoped ContDiff Manifold

namespace SdpBounds
namespace PolygonalBasicTransitions

open ComplexAffineGroupoid
open PolygonalFlatCompatibility
open PolygonalInteriorCharts
open PolygonalSeamOverlap
open PolygonalStrictCharts

variable {G : Multigraph}

private theorem squareBand_to_square_eq
    (B : RibbonBlueprint G) (d : G.Dart)
    (z : ℂ)
    (hz :
      z ∈
        ((squareBandSeamChart B d).symm.trans
          (squareChart B (G.dartVertex d))).source) :
    ((squareBandSeamChart B d).symm.trans
        (squareChart B (G.dartVertex d))) z =
      z + (RibbonPlacement.intervalStart B d : ℂ) := by
  rw [OpenPartialHomeomorph.trans_source] at hz
  rcases hz with ⟨hz, hzsq⟩
  change z ∈ (squareBandSeamChart B d).target at hz
  rw [squareBandSeamChart_target] at hz
  obtain ⟨p, rfl⟩ := hz
  change
    (squareBandSeamChart B d).symm
        (PolygonalSquareBandSeam.offExceptionalCoord B d p) ∈
      (squareChart B (G.dartVertex d)).source at hzsq
  rw [squareBandSeamChart_symm_offExceptionalCoord] at hzsq
  rw [squareChart_source] at hzsq
  obtain ⟨q, hq⟩ := hzsq
  have hpos :=
    squareBand_depth_pos_of_eq_openSquare B d p q hq.symm
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    squareBandSeamChart_symm_offExceptionalCoord]
  rw [squareChart_apply_squareBandMap_of_pos B d p hpos]
  simp [squareBandToSquare, add_comm]

theorem squareBand_to_square_mem
    (B : RibbonBlueprint G) (d : G.Dart) :
    (squareBandSeamChart B d).symm.trans
        (squareChart B (G.dartVertex d)) ∈
      contDiffGroupoid ω 𝓘(ℂ) := by
  apply mem_of_eq_affine _ 1
    (RibbonPlacement.intervalStart B d : ℂ) one_ne_zero
  intro z hz
  simpa only [one_mul] using squareBand_to_square_eq B d z hz

private theorem squareBand_to_band_eq
    (B : RibbonBlueprint G) (d : G.Dart)
    (z : ℂ)
    (hz :
      z ∈
        ((squareBandSeamChart B d).symm.trans
          (bandChart B d.1)).source) :
    ((squareBandSeamChart B d).symm.trans
        (bandChart B d.1)) z =
      squareBandToBand B d z := by
  rw [OpenPartialHomeomorph.trans_source] at hz
  rcases hz with ⟨hz, hzband⟩
  change z ∈ (squareBandSeamChart B d).target at hz
  rw [squareBandSeamChart_target] at hz
  obtain ⟨p, rfl⟩ := hz
  change
    (squareBandSeamChart B d).symm
        (PolygonalSquareBandSeam.offExceptionalCoord B d p) ∈
      (bandChart B d.1).source at hzband
  rw [squareBandSeamChart_symm_offExceptionalCoord] at hzband
  rw [bandChart_source] at hzband
  obtain ⟨q, hq⟩ := hzband
  have hneg :=
    squareBand_depth_neg_of_eq_openBand B d p q hq.symm
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    squareBandSeamChart_symm_offExceptionalCoord]
  exact
    bandChart_apply_squareBandMap_of_neg
      B d p (not_le.mpr hneg)

theorem squareBand_to_band_mem
    (B : RibbonBlueprint G) (d : G.Dart) :
    (squareBandSeamChart B d).symm.trans
        (bandChart B d.1) ∈
      contDiffGroupoid ω 𝓘(ℂ) := by
  by_cases hd : d.2 = false
  · apply mem_of_eq_affine _ Complex.I 0 Complex.I_ne_zero
    intro z hz
    rw [squareBand_to_band_eq B d z hz]
    simp [squareBandToBand, hd]
  · apply mem_of_eq_affine _ (-Complex.I)
      (1 + Complex.I * B.dartWidth d)
      (neg_ne_zero.mpr Complex.I_ne_zero)
    intro z hz
    rw [squareBand_to_band_eq B d z hz]
    simp [squareBandToBand, hd]
    ring

private theorem bandCap_to_cap_eq
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (z : ℂ)
    (hz :
      z ∈
        ((bandCapSeamChart B f d).symm.trans
          (capTriangleChart B f d)).source) :
    ((bandCapSeamChart B f d).symm.trans
        (capTriangleChart B f d)) z =
      bandCapToCap B d z := by
  rw [OpenPartialHomeomorph.trans_source] at hz
  rcases hz with ⟨hz, hzcap⟩
  change z ∈ (bandCapSeamChart B f d).target at hz
  rw [bandCapSeamChart_target] at hz
  obtain ⟨p, rfl⟩ := hz
  change
    (bandCapSeamChart B f d).symm
        (PolygonalBandCapSeam.offExceptionalCoord B f d p) ∈
      (capTriangleChart B f d).source at hzcap
  rw [bandCapSeamChart_symm_offExceptionalCoord] at hzcap
  rw [capTriangleChart_source] at hzcap
  obtain ⟨q, hq⟩ := hzcap
  have hpos :=
    bandCap_depth_pos_of_eq_openCap B f d p q hq.symm
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    bandCapSeamChart_symm_offExceptionalCoord]
  exact
    capTriangleChart_apply_bandCapMap_of_pos
      B f d p hpos

theorem bandCap_to_cap_mem
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    (bandCapSeamChart B f d).symm.trans
        (capTriangleChart B f d) ∈
      contDiffGroupoid ω 𝓘(ℂ) := by
  apply mem_of_eq_affine _ 1
    (-(RibbonBoundaryGeometry.faceStepLength B d) / 2 : ℂ)
    one_ne_zero
  intro z hz
  rw [bandCap_to_cap_eq B f d z hz]
  simp [bandCapToCap, add_comm]

private theorem bandCap_to_band_eq
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (z : ℂ)
    (hz :
      z ∈
        ((bandCapSeamChart B f d).symm.trans
          (bandChart B (d : G.Dart).1)).source) :
    ((bandCapSeamChart B f d).symm.trans
        (bandChart B (d : G.Dart).1)) z =
      bandCapToBand B d z := by
  rw [OpenPartialHomeomorph.trans_source] at hz
  rcases hz with ⟨hz, hzband⟩
  change z ∈ (bandCapSeamChart B f d).target at hz
  rw [bandCapSeamChart_target] at hz
  obtain ⟨p, rfl⟩ := hz
  change
    (bandCapSeamChart B f d).symm
        (PolygonalBandCapSeam.offExceptionalCoord B f d p) ∈
      (bandChart B (d : G.Dart).1).source at hzband
  rw [bandCapSeamChart_symm_offExceptionalCoord] at hzband
  rw [bandChart_source] at hzband
  obtain ⟨q, hq⟩ := hzband
  have hneg :=
    bandCap_depth_neg_of_eq_openBand B f d p q hq.symm
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    bandCapSeamChart_symm_offExceptionalCoord]
  exact
    bandChart_apply_bandCapMap_of_neg B f d p hneg

theorem bandCap_to_band_mem
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    (bandCapSeamChart B f d).symm.trans
        (bandChart B (d : G.Dart).1) ∈
      contDiffGroupoid ω 𝓘(ℂ) := by
  by_cases hd : (d : G.Dart).2 = false
  · apply mem_of_eq_affine _ 1
      (Complex.I * B.width (d : G.Dart).1) one_ne_zero
    intro z hz
    rw [bandCap_to_band_eq B f d z hz]
    simp [bandCapToBand, hd]
  · apply mem_of_eq_affine _ (-1) 1 (by norm_num)
    intro z hz
    rw [bandCap_to_band_eq B f d z hz]
    simp [bandCapToBand, hd]
    ring

private theorem squareCap_to_cap_eq
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : PolygonalGlueClosed.PositiveSquareSegment B f d)
    (z : ℂ)
    (hz :
      z ∈
        ((squareCapSeamChart B f d i).symm.trans
          (capTriangleChart B f d)).source) :
    ((squareCapSeamChart B f d i).symm.trans
        (capTriangleChart B f d)) z =
      squareCapToCap B d i z := by
  rw [OpenPartialHomeomorph.trans_source] at hz
  rcases hz with ⟨hz, hzcap⟩
  change z ∈ (squareCapSeamChart B f d i).target at hz
  rw [squareCapSeamChart_target] at hz
  obtain ⟨p, rfl⟩ := hz
  change
    (squareCapSeamChart B f d i).symm
        (PolygonalSquareCapSeam.offExceptionalCoord B f d i p) ∈
      (capTriangleChart B f d).source at hzcap
  rw [squareCapSeamChart_symm_offExceptionalCoord] at hzcap
  rw [capTriangleChart_source] at hzcap
  obtain ⟨q, hq⟩ := hzcap
  have hpos :=
    squareCap_depth_pos_of_eq_openCap B f d i p q hq.symm
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    squareCapSeamChart_symm_offExceptionalCoord]
  exact
    capTriangleChart_apply_squareCapMap_of_pos
      B f d i p hpos

theorem squareCap_to_cap_mem
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : PolygonalGlueClosed.PositiveSquareSegment B f d) :
    (squareCapSeamChart B f d i).symm.trans
        (capTriangleChart B f d) ∈
      contDiffGroupoid ω 𝓘(ℂ) := by
  apply mem_of_eq_affine _ 1
    ((-(RibbonBoundaryGeometry.faceStepLength B d) / 2 +
      RibbonBoundarySegments.segmentOffset B d i : ℝ) : ℂ)
    one_ne_zero
  intro z hz
  rw [squareCap_to_cap_eq B f d i z hz]
  simp [squareCapToCap, add_comm]

private theorem squareCap_to_square_eq
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : PolygonalGlueClosed.PositiveSquareSegment B f d)
    (z : ℂ)
    (hz :
      z ∈
        ((squareCapSeamChart B f d i).symm.trans
          (squareChart B
            (G.dartVertex
              (FaceCycles.facePerm B.rotationSystem d)))).source) :
    ((squareCapSeamChart B f d i).symm.trans
        (squareChart B
          (G.dartVertex
            (FaceCycles.facePerm B.rotationSystem d)))) z =
      squareCapToSquare B d i z := by
  rw [OpenPartialHomeomorph.trans_source] at hz
  rcases hz with ⟨hz, hzsq⟩
  change z ∈ (squareCapSeamChart B f d i).target at hz
  rw [squareCapSeamChart_target] at hz
  obtain ⟨p, rfl⟩ := hz
  change
    (squareCapSeamChart B f d i).symm
        (PolygonalSquareCapSeam.offExceptionalCoord B f d i p) ∈
      (squareChart B
        (G.dartVertex
          (FaceCycles.facePerm B.rotationSystem d))).source at hzsq
  rw [squareCapSeamChart_symm_offExceptionalCoord] at hzsq
  rw [squareChart_source] at hzsq
  obtain ⟨q, hq⟩ := hzsq
  have hneg :=
    squareCap_depth_neg_of_eq_openSquare B f d i p q hq.symm
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    squareCapSeamChart_symm_offExceptionalCoord]
  exact
    squareChart_apply_squareCapMap_of_neg
      B f d i p hneg

theorem squareCap_to_square_mem
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : PolygonalGlueClosed.PositiveSquareSegment B f d) :
    (squareCapSeamChart B f d i).symm.trans
        (squareChart B
          (G.dartVertex
            (FaceCycles.facePerm B.rotationSystem d))) ∈
      contDiffGroupoid ω 𝓘(ℂ) := by
  by_cases h1 : (i : Fin 6) = 1
  · apply mem_of_eq_affine _ (-1)
      (RibbonBoundaryGeometry.incomingStart B d : ℂ) (by norm_num)
    intro z hz
    rw [squareCap_to_square_eq B f d i z hz]
    simp [squareCapToSquare, h1]
    ring
  · by_cases h2 : (i : Fin 6) = 2
    · apply mem_of_eq_affine _ Complex.I 0 Complex.I_ne_zero
      intro z hz
      rw [squareCap_to_square_eq B f d i z hz]
      simp [squareCapToSquare, h1, h2]
    · by_cases h3 : (i : Fin 6) = 3
      · apply mem_of_eq_affine _ 1 Complex.I one_ne_zero
        intro z hz
        rw [squareCap_to_square_eq B f d i z hz]
        simp [squareCapToSquare, h1, h2, h3]
        ring
      · by_cases h4 : (i : Fin 6) = 4
        · apply mem_of_eq_affine _ (-Complex.I)
            (1 + Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)
          intro z hz
          rw [squareCap_to_square_eq B f d i z hz]
          simp [squareCapToSquare, h1, h2, h3, h4]
          ring
        · apply mem_of_eq_affine _ (-1) 1 (by norm_num)
          intro z hz
          rw [squareCap_to_square_eq B f d i z hz]
          simp [squareCapToSquare, h1, h2, h3, h4]
          ring

private noncomputable def capRightCoeff
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) : ℂ :=
  let R := RibbonBoundaryGeometry.capRadius B f
  let S := RibbonBoundaryGeometry.faceStepLength B d
  let H := IsoscelesCapTriangle.height R S
  ⟨S / (2 * R), -(H / R)⟩

private noncomputable def capLeftCoeff
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) : ℂ :=
  let k := PolygonalCapSeam.NextDart B f d
  let R := RibbonBoundaryGeometry.capRadius B f
  let S := RibbonBoundaryGeometry.faceStepLength B k
  let H := IsoscelesCapTriangle.height R S
  ⟨-(S / (2 * R)), -(H / R)⟩

private noncomputable def capRightConst
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) : ℂ :=
  ⟨0,
    IsoscelesCapTriangle.height
      (RibbonBoundaryGeometry.capRadius B f)
      (RibbonBoundaryGeometry.faceStepLength B d)⟩

private noncomputable def capLeftConst
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) : ℂ :=
  ⟨0,
    IsoscelesCapTriangle.height
      (RibbonBoundaryGeometry.capRadius B f)
      (RibbonBoundaryGeometry.faceStepLength B
        (PolygonalCapSeam.NextDart B f d))⟩

private theorem capRightCoeff_ne_zero
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    capRightCoeff B f d ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp [capRightCoeff] at hre
  have hS :=
    RibbonBoundaryGeometry.faceStepLength_pos B d
  have hR :=
    RibbonBoundaryGeometry.capRadius_pos B f
  rcases hre with hre | hre <;> linarith

private theorem capLeftCoeff_ne_zero
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    capLeftCoeff B f d ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp [capLeftCoeff] at hre
  have hS :=
    RibbonBoundaryGeometry.faceStepLength_pos B
      (PolygonalCapSeam.NextDart B f d)
  have hR :=
    RibbonBoundaryGeometry.capRadius_pos B f
  rcases hre with hre | hre <;> linarith

private theorem capSeamToRight_eq_affine
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (z : ℂ) :
    capSeamToRight B f d z =
      capRightCoeff B f d * z + capRightConst B f d := by
  rfl

private theorem capSeamToLeft_eq_affine
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (z : ℂ) :
    capSeamToLeft B f d z =
      capLeftCoeff B f d * z + capLeftConst B f d := by
  rfl

private theorem conjCoord_im
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : PolygonalCapSeam.OffExceptionalDomain B f d) :
    (PolygonalCapSeam.offExceptionalConjCoord B f d p).im =
      -p.1.1.2 := by
  simp [PolygonalCapSeam.offExceptionalConjCoord,
    PolygonalCapSeam.offExceptionalCoord,
    Complex.equivRealProdCLM_symm_apply]

theorem capSeam_to_current_mem
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    (capSeamChart B f d).symm.trans
        (capTriangleChart B f d) ∈
      contDiffGroupoid ω 𝓘(ℂ) := by
  let e :=
    (capSeamChart B f d).symm.trans
      (capTriangleChart B f d)
  apply (contDiffGroupoid ω 𝓘(ℂ)).locality
  intro z hz
  rw [OpenPartialHomeomorph.trans_source] at hz
  rcases hz with ⟨hz, hzcap⟩
  change z ∈ (capSeamChart B f d).target at hz
  rw [capSeamChart_target] at hz
  obtain ⟨p, rfl⟩ := hz
  change
    (capSeamChart B f d).symm
        (PolygonalCapSeam.offExceptionalConjCoord B f d p) ∈
      (capTriangleChart B f d).source at hzcap
  rw [capSeamChart_symm_offExceptionalConjCoord] at hzcap
  rw [capTriangleChart_source] at hzcap
  obtain ⟨q, hq⟩ := hzcap
  have hne :=
    capSeam_depth_ne_zero_of_eq_openCurrent
      B f d p q hq.symm
  by_cases hp : 0 < p.1.1.2
  · let s : Set ℂ := {w | w.im < 0}
    have hs : IsOpen s :=
      isOpen_lt Complex.continuous_im continuous_const
    have hpz :
        PolygonalCapSeam.offExceptionalConjCoord B f d p ∈ s := by
      change
        (PolygonalCapSeam.offExceptionalConjCoord B f d p).im < 0
      rw [conjCoord_im]
      linarith
    refine ⟨s, hs, hpz, ?_⟩
    apply mem_of_eq_affine
      (e.restr s)
      (capRightCoeff B f d)
      (capRightConst B f d)
      (capRightCoeff_ne_zero B f d)
    intro w hw
    rw [e.restr_source' s hs] at hw
    rcases hw with ⟨hw, hws⟩
    rw [OpenPartialHomeomorph.trans_source] at hw
    rcases hw with ⟨hw, _⟩
    change w ∈ (capSeamChart B f d).target at hw
    rw [capSeamChart_target] at hw
    obtain ⟨r, rfl⟩ := hw
    have hr : 0 < r.1.1.2 := by
      change
        (PolygonalCapSeam.offExceptionalConjCoord B f d r).im < 0
          at hws
      rw [conjCoord_im] at hws
      linarith
    rw [OpenPartialHomeomorph.restr_apply,
      OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      capSeamChart_symm_offExceptionalConjCoord]
    rw [capTriangleChart_apply_capSeamMap_of_pos
      B f d r hr]
    exact capSeamToRight_eq_affine B f d _
  · have hpneg : p.1.1.2 < 0 := by
      rcases lt_or_eq_of_le (le_of_not_gt hp) with hlt | heq
      · exact hlt
      · exact False.elim (hne heq)
    have hd :=
      capSeam_nextDart_eq_of_neg_eq_openCurrent
        B f d p q hpneg hq.symm
    let s : Set ℂ := {w | 0 < w.im}
    have hs : IsOpen s :=
      isOpen_lt continuous_const Complex.continuous_im
    have hpz :
        PolygonalCapSeam.offExceptionalConjCoord B f d p ∈ s := by
      change
        0 < (PolygonalCapSeam.offExceptionalConjCoord B f d p).im
      rw [conjCoord_im]
      linarith
    refine ⟨s, hs, hpz, ?_⟩
    apply mem_of_eq_affine
      (e.restr s)
      (capLeftCoeff B f d)
      (capLeftConst B f d)
      (capLeftCoeff_ne_zero B f d)
    intro w hw
    rw [e.restr_source' s hs] at hw
    rcases hw with ⟨hw, hws⟩
    rw [OpenPartialHomeomorph.trans_source] at hw
    rcases hw with ⟨hw, _⟩
    change w ∈ (capSeamChart B f d).target at hw
    rw [capSeamChart_target] at hw
    obtain ⟨r, rfl⟩ := hw
    have hr : r.1.1.2 < 0 := by
      change
        0 < (PolygonalCapSeam.offExceptionalConjCoord B f d r).im
          at hws
      rw [conjCoord_im] at hws
      linarith
    rw [OpenPartialHomeomorph.restr_apply,
      OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      capSeamChart_symm_offExceptionalConjCoord]
    have hformula :=
      capTriangleChart_apply_capSeamMap_of_neg
        B f d r hr
    rw [hd] at hformula
    rw [hformula]
    exact capSeamToLeft_eq_affine B f d _

theorem capSeam_to_next_mem
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    (capSeamChart B f d).symm.trans
        (capTriangleChart B f
          (PolygonalCapSeam.NextDart B f d)) ∈
      contDiffGroupoid ω 𝓘(ℂ) := by
  let e :=
    (capSeamChart B f d).symm.trans
      (capTriangleChart B f
        (PolygonalCapSeam.NextDart B f d))
  apply (contDiffGroupoid ω 𝓘(ℂ)).locality
  intro z hz
  rw [OpenPartialHomeomorph.trans_source] at hz
  rcases hz with ⟨hz, hzcap⟩
  change z ∈ (capSeamChart B f d).target at hz
  rw [capSeamChart_target] at hz
  obtain ⟨p, rfl⟩ := hz
  change
    (capSeamChart B f d).symm
        (PolygonalCapSeam.offExceptionalConjCoord B f d p) ∈
      (capTriangleChart B f
        (PolygonalCapSeam.NextDart B f d)).source at hzcap
  rw [capSeamChart_symm_offExceptionalConjCoord] at hzcap
  rw [capTriangleChart_source] at hzcap
  obtain ⟨q, hq⟩ := hzcap
  have hne :=
    capSeam_depth_ne_zero_of_eq_openNext
      B f d p q hq.symm
  by_cases hp : p.1.1.2 < 0
  · let s : Set ℂ := {w | 0 < w.im}
    have hs : IsOpen s :=
      isOpen_lt continuous_const Complex.continuous_im
    have hpz :
        PolygonalCapSeam.offExceptionalConjCoord B f d p ∈ s := by
      change
        0 < (PolygonalCapSeam.offExceptionalConjCoord B f d p).im
      rw [conjCoord_im]
      linarith
    refine ⟨s, hs, hpz, ?_⟩
    apply mem_of_eq_affine
      (e.restr s)
      (capLeftCoeff B f d)
      (capLeftConst B f d)
      (capLeftCoeff_ne_zero B f d)
    intro w hw
    rw [e.restr_source' s hs] at hw
    rcases hw with ⟨hw, hws⟩
    rw [OpenPartialHomeomorph.trans_source] at hw
    rcases hw with ⟨hw, _⟩
    change w ∈ (capSeamChart B f d).target at hw
    rw [capSeamChart_target] at hw
    obtain ⟨r, rfl⟩ := hw
    have hr : r.1.1.2 < 0 := by
      change
        0 < (PolygonalCapSeam.offExceptionalConjCoord B f d r).im
          at hws
      rw [conjCoord_im] at hws
      linarith
    rw [OpenPartialHomeomorph.restr_apply,
      OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      capSeamChart_symm_offExceptionalConjCoord]
    rw [capTriangleChart_apply_capSeamMap_of_neg
      B f d r hr]
    exact capSeamToLeft_eq_affine B f d _
  · have hppos : 0 < p.1.1.2 := by
      rcases lt_or_eq_of_le (le_of_not_gt hp) with hlt | heq
      · exact hlt
      · exact False.elim (hne heq.symm)
    have hd :=
      capSeam_nextDart_eq_of_pos_eq_openNext
        B f d p q hppos hq.symm
    let s : Set ℂ := {w | w.im < 0}
    have hs : IsOpen s :=
      isOpen_lt Complex.continuous_im continuous_const
    have hpz :
        PolygonalCapSeam.offExceptionalConjCoord B f d p ∈ s := by
      change
        (PolygonalCapSeam.offExceptionalConjCoord B f d p).im < 0
      rw [conjCoord_im]
      linarith
    refine ⟨s, hs, hpz, ?_⟩
    apply mem_of_eq_affine
      (e.restr s)
      (capRightCoeff B f d)
      (capRightConst B f d)
      (capRightCoeff_ne_zero B f d)
    intro w hw
    rw [e.restr_source' s hs] at hw
    rcases hw with ⟨hw, hws⟩
    rw [OpenPartialHomeomorph.trans_source] at hw
    rcases hw with ⟨hw, _⟩
    change w ∈ (capSeamChart B f d).target at hw
    rw [capSeamChart_target] at hw
    obtain ⟨r, rfl⟩ := hw
    have hr : 0 < r.1.1.2 := by
      change
        (PolygonalCapSeam.offExceptionalConjCoord B f d r).im < 0
          at hws
      rw [conjCoord_im] at hws
      linarith
    rw [OpenPartialHomeomorph.restr_apply,
      OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      capSeamChart_symm_offExceptionalConjCoord]
    have hformula :=
      capTriangleChart_apply_capSeamMap_of_pos
        B f d r hr
    have hchart :
        capTriangleChart B f
            (PolygonalCapSeam.NextDart B f d) =
          capTriangleChart B f d :=
      congrArg (capTriangleChart B f) hd
    rw [hchart]
    rw [hformula]
    exact capSeamToRight_eq_affine B f d _

end PolygonalBasicTransitions
end SdpBounds
