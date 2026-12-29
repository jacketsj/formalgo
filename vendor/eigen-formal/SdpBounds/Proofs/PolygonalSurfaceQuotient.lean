import SdpBounds.Proofs.RibbonBoundarySegments
import Mathlib.Topology.Constructions

/-!
# The finite quotient underlying the capped ribbon surface

All polygonal cells are placed in one finite disjoint union.  The setoid is
the equivalence closure of the four literal boundary identifications:

* vertex square to band short side;
* band long side to a marked cap-triangle base interval;
* straight vertex-square boundary side to the matching marked base
  interval;
* consecutive equal-radius cap-triangle legs.

An isolated vertex receives a second unit square whose four sides are
identified in reverse order with the four sides of the vertex square,
giving the standard two-disk cell structure on a sphere.
-/

namespace SdpBounds
namespace PolygonalSurfaceQuotient

open Multigraph
open RibbonCellComplex
open RibbonBoundarySegments

variable {G : Multigraph}

abbrev SquareCells (B : RibbonBlueprint G) :=
  Σ _v : G.Vertex, RibbonBandGluing.UnitSquareCell

abbrev BandCells (B : RibbonBlueprint G) :=
  Σ e : G.Edge, RibbonBandGluing.BandRectangleCell B e

abbrev CapTriangleCells (B : RibbonBlueprint G) :=
  Σ f : B.rotationSystem.Face,
    Σ d : FaceDart B.rotationSystem f,
      CapMetricGluing.FaceTriangle B f d

abbrev IsolatedCapCells (B : RibbonBlueprint G) :=
  Σ _v : IsolatedVertex G, RibbonBandGluing.UnitSquareCell

/-- Finite disjoint union of every closed polygonal cell. -/
abbrev RawCell (B : RibbonBlueprint G) :=
  SquareCells B ⊕
    (BandCells B ⊕
      (CapTriangleCells B ⊕ IsolatedCapCells B))

def rawSquare
    (B : RibbonBlueprint G) (v : G.Vertex)
    (p : RibbonBandGluing.UnitSquareCell) : RawCell B :=
  Sum.inl ⟨v, p⟩

def rawBand
    (B : RibbonBlueprint G) (e : G.Edge)
    (p : RibbonBandGluing.BandRectangleCell B e) : RawCell B :=
  Sum.inr (Sum.inl ⟨e, p⟩)

def rawCapTriangle
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (p : CapMetricGluing.FaceTriangle B f d) : RawCell B :=
  Sum.inr (Sum.inr (Sum.inl ⟨f, d, p⟩))

def rawIsolatedCap
    (B : RibbonBlueprint G) (v : IsolatedVertex G)
    (p : RibbonBandGluing.UnitSquareCell) : RawCell B :=
  Sum.inr (Sum.inr (Sum.inr ⟨v, p⟩))

/-- Four sides of a unit square, parameterized counterclockwise. -/
noncomputable def squareSidePoint
    (i : Fin 4) (t : Set.Icc (0 : ℝ) 1) : ℝ × ℝ :=
  if i = 0 then
    ((t : ℝ), 0)
  else if i = 1 then
    (1, (t : ℝ))
  else if i = 2 then
    (1 - (t : ℝ), 1)
  else
    (0, 1 - (t : ℝ))

theorem squareSidePoint_mem
    (i : Fin 4) (t : Set.Icc (0 : ℝ) 1) :
    RibbonBandGluing.InUnitSquare (squareSidePoint i t) := by
  have ht0 := t.property.1
  have ht1 := t.property.2
  fin_cases i <;>
    simp [squareSidePoint, Fin.ext_iff,
      RibbonBandGluing.InUnitSquare] <;>
    exact ⟨by linarith, by linarith⟩

noncomputable def squareSide
    (i : Fin 4) :
    Set.Icc (0 : ℝ) 1 → RibbonBandGluing.UnitSquareCell :=
  fun t => ⟨squareSidePoint i t, squareSidePoint_mem i t⟩

/-- Matching side on the second square, with the orientation of the entire
boundary circle reversed.  Reversing each side while leaving its side label
fixed would be discontinuous at the four corners (and would collapse
distinct corners in the quotient), so the side order is reversed as well:
`0,1,2,3` is sent to `3,2,1,0`. -/
noncomputable def oppositeSquareSide
    (i : Fin 4) :
    Set.Icc (0 : ℝ) 1 → RibbonBandGluing.UnitSquareCell :=
  fun t =>
    let t' : Set.Icc (0 : ℝ) 1 :=
      ⟨1 - (t : ℝ), by
        exact ⟨by linarith [t.property.2],
          by linarith [t.property.1]⟩⟩
    if i = 0 then squareSide 3 t'
    else if i = 1 then squareSide 2 t'
    else if i = 2 then squareSide 1 t'
    else squareSide 0 t'

/-- Generating boundary identifications of the polygonal quotient. -/
inductive ElementaryGlue (B : RibbonBlueprint G) :
    RawCell B → RawCell B → Prop
  | square_band
      (d : G.Dart) (t : RibbonBandGluing.AttachmentParam B d) :
      ElementaryGlue B
        (rawSquare B (G.dartVertex d)
          (RibbonBandGluing.squareAttach B d t))
        (rawBand B d.1
          (RibbonBandGluing.bandAttach B d t))
  | band_cap
      (f : B.rotationSystem.Face)
      (d : FaceDart B.rotationSystem f)
      (t : SegmentParam B d 0) :
      ElementaryGlue B
        (rawBand B (d : G.Dart).1 (bandLongBoundary B d t))
        (rawCapTriangle B f d (capBaseSegment B f d 0 t))
  | square_cap
      (f : B.rotationSystem.Face)
      (d : FaceDart B.rotationSystem f)
      (i : Fin 6) (hi : i ≠ 0)
      (hpos : 0 < segmentLength B d i)
      (t : SegmentParam B d i) :
      ElementaryGlue B
        (rawSquare B
          (G.dartVertex
            (FaceCycles.facePerm B.rotationSystem d))
          (squareBoundary B d i t))
        (rawCapTriangle B f d
          (capBaseSegment B f d i t))
  | cap_seam
      (f : B.rotationSystem.Face)
      (d : FaceDart B.rotationSystem f)
      (t : CapMetricGluing.LegParam
        (RibbonBoundaryGeometry.capRadius B f)) :
      ElementaryGlue B
        (rawCapTriangle B f d
          (CapMetricGluing.faceRightLeg B f d t))
        (rawCapTriangle B f
          (CapCombinatorics.successor B.rotationSystem f d)
          (CapMetricGluing.faceLeftLeg B f
            (CapCombinatorics.successor
              B.rotationSystem f d) t))
  | isolated_cap
      (v : IsolatedVertex G) (i : Fin 4)
      (t : Set.Icc (0 : ℝ) 1) :
      ElementaryGlue B
        (rawSquare B v (squareSide i t))
        (rawIsolatedCap B v (oppositeSquareSide i t))

/-- Equivalence relation generated by all literal boundary gluings. -/
abbrev SurfaceSetoid (B : RibbonBlueprint G) : Setoid (RawCell B) :=
  Relation.EqvGen.setoid (ElementaryGlue B)

/-- The underlying finite polygonal quotient. -/
abbrev PolygonalSurface (B : RibbonBlueprint G) :=
  Quotient (SurfaceSetoid B)

/-- Canonical quotient map from the cell disjoint union. -/
def quotientMap (B : RibbonBlueprint G) :
    RawCell B → PolygonalSurface B :=
  @Quotient.mk' _ (SurfaceSetoid B)

theorem quotientMap_surjective (B : RibbonBlueprint G) :
    Function.Surjective (quotientMap B) :=
  @Quotient.mk'_surjective _ (SurfaceSetoid B)

/-- The finite polygonal quotient is compact, directly from compactness of
all of its finitely many closed cells. -/
instance polygonalSurfaceCompactSpace
    (B : RibbonBlueprint G) :
    CompactSpace (PolygonalSurface B) :=
  Quotient.compactSpace

private theorem quotient_eq_of_elementary
    (B : RibbonBlueprint G) {x y : RawCell B}
    (h : ElementaryGlue B x y) :
    quotientMap B x = quotientMap B y :=
  @Quotient.sound _ (SurfaceSetoid B) x y
    (Relation.EqvGen.rel x y h)

theorem square_band_eq
    (B : RibbonBlueprint G) (d : G.Dart)
    (t : RibbonBandGluing.AttachmentParam B d) :
    quotientMap B
        (rawSquare B (G.dartVertex d)
          (RibbonBandGluing.squareAttach B d t)) =
      quotientMap B
        (rawBand B d.1
          (RibbonBandGluing.bandAttach B d t)) :=
  quotient_eq_of_elementary B
    (ElementaryGlue.square_band d t)

theorem band_cap_eq
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (t : SegmentParam B d 0) :
    quotientMap B
        (rawBand B (d : G.Dart).1 (bandLongBoundary B d t)) =
      quotientMap B
        (rawCapTriangle B f d (capBaseSegment B f d 0 t)) :=
  quotient_eq_of_elementary B
    (ElementaryGlue.band_cap f d t)

theorem square_cap_eq
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : Fin 6) (hi : i ≠ 0)
    (hpos : 0 < segmentLength B d i)
    (t : SegmentParam B d i) :
    quotientMap B
        (rawSquare B
          (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
          (squareBoundary B d i t)) =
      quotientMap B
        (rawCapTriangle B f d (capBaseSegment B f d i t)) :=
  quotient_eq_of_elementary B
    (ElementaryGlue.square_cap f d i hi hpos t)

theorem cap_seam_eq
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (t : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f)) :
    quotientMap B
        (rawCapTriangle B f d
          (CapMetricGluing.faceRightLeg B f d t)) =
      quotientMap B
        (rawCapTriangle B f
          (CapCombinatorics.successor B.rotationSystem f d)
          (CapMetricGluing.faceLeftLeg B f
            (CapCombinatorics.successor B.rotationSystem f d) t)) :=
  quotient_eq_of_elementary B
    (ElementaryGlue.cap_seam f d t)

theorem isolated_cap_eq
    (B : RibbonBlueprint G) (v : IsolatedVertex G)
    (i : Fin 4) (t : Set.Icc (0 : ℝ) 1) :
    quotientMap B (rawSquare B v (squareSide i t)) =
      quotientMap B
        (rawIsolatedCap B v (oppositeSquareSide i t)) :=
  quotient_eq_of_elementary B
    (ElementaryGlue.isolated_cap v i t)

/-- Canonical inclusion of a closed vertex square in the quotient. -/
def squareMap
    (B : RibbonBlueprint G) (v : G.Vertex) :
    RibbonBandGluing.UnitSquareCell → PolygonalSurface B :=
  fun p => quotientMap B (rawSquare B v p)

/-- Canonical inclusion of a closed edge band in the quotient. -/
def bandMap
    (B : RibbonBlueprint G) (e : G.Edge) :
    RibbonBandGluing.BandRectangleCell B e → PolygonalSurface B :=
  fun p => quotientMap B (rawBand B e p)

/-- Canonical inclusion of one closed triangle of a face cap. -/
def capTriangleMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    CapMetricGluing.FaceTriangle B f d → PolygonalSurface B :=
  fun p => quotientMap B (rawCapTriangle B f d p)

/-- Canonical inclusion of the second square capping an isolated vertex. -/
def isolatedCapMap
    (B : RibbonBlueprint G) (v : IsolatedVertex G) :
    RibbonBandGluing.UnitSquareCell → PolygonalSurface B :=
  fun p => quotientMap B (rawIsolatedCap B v p)

theorem continuous_squareMap
    (B : RibbonBlueprint G) (v : G.Vertex) :
    Continuous (squareMap B v) := by
  exact continuous_quotient_mk'.comp
    (continuous_inl.comp continuous_sigmaMk)

theorem continuous_bandMap
    (B : RibbonBlueprint G) (e : G.Edge) :
    Continuous (bandMap B e) := by
  exact continuous_quotient_mk'.comp
    (continuous_inr.comp
      (continuous_inl.comp continuous_sigmaMk))

theorem continuous_capTriangleMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Continuous (capTriangleMap B f d) := by
  exact continuous_quotient_mk'.comp
    (continuous_inr.comp
      (continuous_inr.comp
        (continuous_inl.comp
          (continuous_sigmaMk.comp continuous_sigmaMk))))

theorem continuous_isolatedCapMap
    (B : RibbonBlueprint G) (v : IsolatedVertex G) :
    Continuous (isolatedCapMap B v) := by
  exact continuous_quotient_mk'.comp
    (continuous_inr.comp
      (continuous_inr.comp
        (continuous_inr.comp continuous_sigmaMk)))

/-- Every point of the quotient belongs to the image of one of its literal
closed polygonal cells.  This is the finite closed-cell covering used by
later local chart and integration arguments. -/
theorem exists_cell_preimage
    (B : RibbonBlueprint G) (x : PolygonalSurface B) :
    (∃ (v : G.Vertex)
        (p : RibbonBandGluing.UnitSquareCell),
        squareMap B v p = x) ∨
    (∃ (e : G.Edge)
        (p : RibbonBandGluing.BandRectangleCell B e),
        bandMap B e p = x) ∨
    (∃ (f : B.rotationSystem.Face)
        (d : FaceDart B.rotationSystem f)
        (p : CapMetricGluing.FaceTriangle B f d),
        capTriangleMap B f d p = x) ∨
    (∃ (v : IsolatedVertex G)
        (p : RibbonBandGluing.UnitSquareCell),
        isolatedCapMap B v p = x) := by
  obtain ⟨r, rfl⟩ := quotientMap_surjective B x
  rcases r with s | s
  · exact Or.inl ⟨s.1, s.2, rfl⟩
  · rcases s with s | s
    · exact Or.inr (Or.inl ⟨s.1, s.2, rfl⟩)
    · rcases s with s | s
      · exact Or.inr (Or.inr (Or.inl
          ⟨s.1, s.2.1, s.2.2, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr
          ⟨s.1, s.2, rfl⟩))

theorem isCompact_range_squareMap
    (B : RibbonBlueprint G) (v : G.Vertex) :
    IsCompact (Set.range (squareMap B v)) :=
  isCompact_range (continuous_squareMap B v)

theorem isCompact_range_bandMap
    (B : RibbonBlueprint G) (e : G.Edge) :
    IsCompact (Set.range (bandMap B e)) :=
  isCompact_range (continuous_bandMap B e)

theorem isCompact_range_capTriangleMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    IsCompact (Set.range (capTriangleMap B f d)) :=
  isCompact_range (continuous_capTriangleMap B f d)

theorem isCompact_range_isolatedCapMap
    (B : RibbonBlueprint G) (v : IsolatedVertex G) :
    IsCompact (Set.range (isolatedCapMap B v)) :=
  isCompact_range (continuous_isolatedCapMap B v)

end PolygonalSurfaceQuotient
end SdpBounds
