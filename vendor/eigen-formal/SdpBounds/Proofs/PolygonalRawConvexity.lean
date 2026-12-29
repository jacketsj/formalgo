import SdpBounds.Proofs.PolygonalEndpointSectorSupport
import Mathlib.Analysis.Convex.Segment

/-!
# Convex interpolation inside a labelled raw polygon

All four raw cell kinds are closed convex polygons in their displayed
Euclidean coordinates.  This file packages the elementary but repeatedly
needed consequence: two points with the same raw-cell label can be joined
by a pointwise affine segment which remains in that same labelled cell.
-/

namespace SdpBounds
namespace PolygonalRawConvexity

open PolygonalEndpointGeometry
open PolygonalEndpointOrientation
open PolygonalEndpointSectorSupport
open PolygonalSurfaceQuotient

variable {G : Multigraph}

/-- A fixed strict interior point of the labelled polygon containing `x`.
Its ordinary complex coordinate is exactly `rawInteriorCoord B x`. -/
noncomputable def rawInteriorPoint
    (B : RibbonBlueprint G) : RawCell B → RawCell B
  | Sum.inl ⟨v, _⟩ =>
      rawSquare B v
        ⟨(1 / 2, 1 / 2), by
          norm_num [RibbonBandGluing.InUnitSquare]⟩
  | Sum.inr (Sum.inl ⟨e, _⟩) =>
      rawBand B e
        ⟨(1 / 2, B.width e / 2), by
          have hw := B.width_pos e
          constructor
          · norm_num
          constructor
          · norm_num
          constructor <;> linarith⟩
  | Sum.inr (Sum.inr (Sum.inl ⟨f, d, _⟩)) =>
      rawCapTriangle B f d
        ⟨IsoscelesCapTriangle.toEuclidean
            (0,
              IsoscelesCapTriangle.height
                (RibbonBoundaryGeometry.capRadius B f)
                (RibbonBoundaryGeometry.faceStepLength B d) / 3),
          by
            apply
              PolygonalPlanarCoordinates.closedFacePlane_mem_triangle
                B f d
            let s :=
              RibbonBoundaryGeometry.faceStepLength B (d : G.Dart)
            let H :=
              IsoscelesCapTriangle.height
                (RibbonBoundaryGeometry.capRadius B f) s
            have hs : 0 < s :=
              RibbonBoundaryGeometry.faceStepLength_pos B d
            have hH : 0 < H :=
              IsoscelesCapTriangle.height_pos
                (RibbonBoundaryGeometry.capRadius_pos B f)
                hs.le
                (RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius
                  B f d)
            simp only [PolygonalPlanarCoordinates.InClosedFacePlane,
              IsoscelesCapTriangle.toEuclidean_apply_zero,
              IsoscelesCapTriangle.toEuclidean_apply_one,
              Prod.fst, Prod.snd]
            constructor
            · linarith
            constructor <;> nlinarith⟩
  | Sum.inr (Sum.inr (Sum.inr ⟨v, _⟩)) =>
      rawIsolatedCap B v
        ⟨(1 / 2, 1 / 2), by
          norm_num [RibbonBandGluing.InUnitSquare]⟩

@[simp] theorem rawCellIndex_rawInteriorPoint
    (B : RibbonBlueprint G) (x : RawCell B) :
    rawCellIndex B (rawInteriorPoint B x) =
      rawCellIndex B x := by
  rcases x with ⟨v, p⟩ | ⟨e, p⟩ |
      ⟨f, d, p⟩ | ⟨v, p⟩ <;> rfl

@[simp] theorem rawCoord_rawInteriorPoint
    (B : RibbonBlueprint G) (x : RawCell B) :
    rawCoord B (rawInteriorPoint B x) =
      rawInteriorCoord B x := by
  rcases x with ⟨v, p⟩ | ⟨e, p⟩ |
      ⟨f, d, p⟩ | ⟨v, p⟩ <;>
    simp [rawInteriorPoint, rawCoord, rawInteriorCoord,
      rawSquare, rawBand, rawCapTriangle, rawIsolatedCap,
      IsoscelesCapTriangle.toEuclidean, Complex.ext_iff] <;>
    ring

private theorem convex_inUnitSquare :
    Convex ℝ {p : ℝ × ℝ | RibbonBandGluing.InUnitSquare p} := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp0, hp1, hp2, hp3⟩
  rcases hq with ⟨hq0, hq1, hq2, hq3⟩
  change
    0 ≤ a * p.1 + b * q.1 ∧
      a * p.1 + b * q.1 ≤ 1 ∧
      0 ≤ a * p.2 + b * q.2 ∧
      a * p.2 + b * q.2 ≤ 1
  constructor
  · positivity
  constructor
  · nlinarith
  constructor
  · positivity
  · nlinarith

private theorem convex_inBandRectangle
    (B : RibbonBlueprint G) (e : G.Edge) :
    Convex ℝ
      {p : ℝ × ℝ |
        RibbonBandGluing.InBandRectangle B e p} := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp0, hp1, hp2, hp3⟩
  rcases hq with ⟨hq0, hq1, hq2, hq3⟩
  change
    0 ≤ a * p.1 + b * q.1 ∧
      a * p.1 + b * q.1 ≤ 1 ∧
      0 ≤ a * p.2 + b * q.2 ∧
      a * p.2 + b * q.2 ≤ B.width e
  constructor
  · positivity
  constructor
  · nlinarith
  constructor
  · positivity
  · nlinarith

/-- Existence of affine interpolation inside a fixed labelled raw cell. -/
theorem exists_rawLineMap
    (B : RibbonBlueprint G)
    {x y : RawCell B}
    (hcell : rawCellIndex B x = rawCellIndex B y)
    (t : Set.Icc (0 : ℝ) 1) :
    ∃ z : RawCell B,
      rawCellIndex B z = rawCellIndex B x ∧
      rawCoord B z =
        (1 - (t : ℝ)) • rawCoord B x +
          (t : ℝ) • rawCoord B y := by
  rcases x with ⟨v, p⟩ | ⟨e, p⟩ | ⟨f, d, p⟩ | ⟨v, p⟩ <;>
    rcases y with ⟨w, q⟩ | ⟨e', q⟩ |
      ⟨f', d', q⟩ | ⟨w, q⟩
  all_goals
    simp only [rawCellIndex, Sum.inl.injEq, Sum.inr.injEq,
      Sigma.mk.injEq] at hcell
  · subst w
    let r : ℝ × ℝ :=
      (1 - (t : ℝ)) • p.1 + (t : ℝ) • q.1
    have hr : RibbonBandGluing.InUnitSquare r :=
      convex_inUnitSquare p.property q.property
        (by linarith [t.property.2]) t.property.1
        (by ring)
    refine ⟨rawSquare B v ⟨r, hr⟩, rfl, ?_⟩
    change
      Complex.equivRealProdCLM.symm r =
        (1 - (t : ℝ)) • Complex.equivRealProdCLM.symm p.1 +
          (t : ℝ) • Complex.equivRealProdCLM.symm q.1
    simp only [r, map_add, map_smul]
  all_goals try contradiction
  · subst e'
    let r : ℝ × ℝ :=
      (1 - (t : ℝ)) • p.1 + (t : ℝ) • q.1
    have hr : RibbonBandGluing.InBandRectangle B e r :=
      convex_inBandRectangle B e p.property q.property
        (by linarith [t.property.2]) t.property.1
        (by ring)
    refine ⟨rawBand B e ⟨r, hr⟩, rfl, ?_⟩
    change
      Complex.equivRealProdCLM.symm r =
        (1 - (t : ℝ)) • Complex.equivRealProdCLM.symm p.1 +
          (t : ℝ) • Complex.equivRealProdCLM.symm q.1
    simp only [r, map_add, map_smul]
  all_goals try contradiction
  · obtain ⟨rfl, hdd⟩ := hcell
    cases hdd
    let r :=
      AffineMap.lineMap p.1 q.1 (t : ℝ)
    have hr :
        r ∈ convexHull ℝ
          (CapMetricGluing.vertexSet
            (RibbonBoundaryGeometry.capRadius B f)
            (RibbonBoundaryGeometry.faceStepLength B d)) := by
      exact
        (convex_convexHull ℝ _).lineMap_mem
          p.property q.property t.property
    refine ⟨rawCapTriangle B f d ⟨r, hr⟩, rfl, ?_⟩
    change
      Complex.orthonormalBasisOneI.repr.symm r =
        (1 - (t : ℝ)) •
            Complex.orthonormalBasisOneI.repr.symm p.1 +
          (t : ℝ) •
            Complex.orthonormalBasisOneI.repr.symm q.1
    simp only [r, AffineMap.lineMap_apply_module]
    simp only [map_add, map_smul]
  all_goals try contradiction
  · subst w
    let r : ℝ × ℝ :=
      (1 - (t : ℝ)) • p.1 + (t : ℝ) • q.1
    have hr : RibbonBandGluing.InUnitSquare r :=
      convex_inUnitSquare p.property q.property
        (by linarith [t.property.2]) t.property.1
        (by ring)
    refine ⟨rawIsolatedCap B v ⟨r, hr⟩, rfl, ?_⟩
    change
      Complex.equivRealProdCLM.symm r =
        (1 - (t : ℝ)) • Complex.equivRealProdCLM.symm p.1 +
          (t : ℝ) • Complex.equivRealProdCLM.symm q.1
    simp only [r, map_add, map_smul]

/-- A canonical affine interpolation point, chosen from convexity. -/
noncomputable def rawLineMap
    (B : RibbonBlueprint G)
    {x y : RawCell B}
    (hcell : rawCellIndex B x = rawCellIndex B y)
    (t : Set.Icc (0 : ℝ) 1) :
    RawCell B :=
  Classical.choose (exists_rawLineMap B hcell t)

theorem rawCellIndex_rawLineMap
    (B : RibbonBlueprint G)
    {x y : RawCell B}
    (hcell : rawCellIndex B x = rawCellIndex B y)
    (t : Set.Icc (0 : ℝ) 1) :
    rawCellIndex B (rawLineMap B hcell t) =
      rawCellIndex B x :=
  (Classical.choose_spec (exists_rawLineMap B hcell t)).1

theorem rawCoord_rawLineMap
    (B : RibbonBlueprint G)
    {x y : RawCell B}
    (hcell : rawCellIndex B x = rawCellIndex B y)
    (t : Set.Icc (0 : ℝ) 1) :
    rawCoord B (rawLineMap B hcell t) =
      (1 - (t : ℝ)) • rawCoord B x +
        (t : ℝ) • rawCoord B y :=
  (Classical.choose_spec (exists_rawLineMap B hcell t)).2

/-- Three-point barycentric interpolation in one labelled raw polygon.
The displayed coefficients are exactly the usual triangle coordinates. -/
theorem exists_rawBarycentric
    (B : RibbonBlueprint G)
    {o a b : RawCell B}
    (hoa : rawCellIndex B o = rawCellIndex B a)
    (hob : rawCellIndex B o = rawCellIndex B b)
    (aCoeff bCoeff : ℝ)
    (haCoeff : 0 ≤ aCoeff) (hbCoeff : 0 ≤ bCoeff)
    (hsum : aCoeff + bCoeff ≤ 1) :
    ∃ z : RawCell B,
      rawCellIndex B z = rawCellIndex B o ∧
      rawCoord B z =
        (1 - aCoeff - bCoeff) • rawCoord B o +
          aCoeff • rawCoord B a +
          bCoeff • rawCoord B b := by
  by_cases hs0 : aCoeff + bCoeff = 0
  · have ha0 : aCoeff = 0 := by nlinarith
    have hb0 : bCoeff = 0 := by nlinarith
    subst aCoeff
    subst bCoeff
    refine ⟨o, rfl, ?_⟩
    simp
  · have hspos : 0 < aCoeff + bCoeff :=
      lt_of_le_of_ne
        (add_nonneg haCoeff hbCoeff) (Ne.symm hs0)
    let t : Set.Icc (0 : ℝ) 1 :=
      ⟨bCoeff / (aCoeff + bCoeff),
        div_nonneg hbCoeff hspos.le,
        (div_le_one hspos).mpr (by linarith)⟩
    obtain ⟨q, hqcell, hqcoord⟩ :=
      exists_rawLineMap B (hoa.symm.trans hob) t
    let s : Set.Icc (0 : ℝ) 1 :=
      ⟨aCoeff + bCoeff,
        add_nonneg haCoeff hbCoeff, hsum⟩
    obtain ⟨z, hzcell, hzcoord⟩ :=
      exists_rawLineMap B (hoa.trans hqcell.symm) s
    refine ⟨z, hzcell, ?_⟩
    rw [hzcoord, hqcoord]
    dsimp only [s, t]
    have haid :
        (aCoeff + bCoeff) *
            (1 - bCoeff / (aCoeff + bCoeff)) =
          aCoeff := by
      field_simp [ne_of_gt hspos]
      ring
    have hbid :
        (aCoeff + bCoeff) *
            (bCoeff / (aCoeff + bCoeff)) =
          bCoeff := by
      field_simp [ne_of_gt hspos]
    rw [smul_add, smul_smul, smul_smul, haid, hbid]
    module

end PolygonalRawConvexity
end SdpBounds
