import SdpBounds.Proofs.PolygonalSurfaceQuotient

/-!
# Open polygonal cells are unchanged by the boundary quotient

The generating relation for the polygonal surface only mentions boundary
points.  This file proves that statement literally for vertex squares and
then propagates it through the reflexive, symmetric, transitive closure.
Consequently the quotient map is injective on the open part of every
vertex square.  This is the local separation fact needed to prove that
closed-square fibres are null, even though their boundary points are glued
to adjacent cells.
-/

namespace SdpBounds
namespace PolygonalSurfaceInteriors

open Multigraph
open PolygonalSurfaceQuotient

variable {G : Multigraph}

/-- Strict interior of the closed unit-square cell. -/
def InOpenUnitSquare
    (p : RibbonBandGluing.UnitSquareCell) : Prop :=
  0 < p.1.1 ∧ p.1.1 < 1 ∧ 0 < p.1.2 ∧ p.1.2 < 1

private theorem not_open_squareAttach
    (B : RibbonBlueprint G) (d : G.Dart)
    (t : RibbonBandGluing.AttachmentParam B d) :
    ¬ InOpenUnitSquare
      (RibbonBandGluing.squareAttach B d t) := by
  intro h
  exact (lt_irrefl (0 : ℝ)) (by
    simpa [InOpenUnitSquare, RibbonBandGluing.squareAttach,
      RibbonBandGluing.squarePoint] using h.2.2.1)

private theorem not_open_squareBoundary
    (B : RibbonBlueprint G) (d : G.Dart)
    (i : Fin 6) (t : RibbonBoundarySegments.SegmentParam B d i) :
    ¬ InOpenUnitSquare
      (RibbonBoundarySegments.squareBoundary B d i t) := by
  intro h
  fin_cases i <;>
    simp [InOpenUnitSquare,
      RibbonBoundarySegments.squareBoundary,
      RibbonBoundarySegments.squareBoundaryPoint,
      Fin.ext_iff] at h

private theorem not_open_squareSide
    (i : Fin 4) (t : Set.Icc (0 : ℝ) 1) :
    ¬ InOpenUnitSquare (squareSide i t) := by
  intro h
  fin_cases i <;>
    simp [InOpenUnitSquare, squareSide, squareSidePoint,
      Fin.ext_iff] at h

/-- Neither endpoint of a generating gluing can be a fixed strict-interior
point of a vertex square. -/
theorem elementary_not_incident_openSquare
    (B : RibbonBlueprint G) (v : G.Vertex)
    (p : RibbonBandGluing.UnitSquareCell)
    (hp : InOpenUnitSquare p)
    {x y : RawCell B}
    (h : ElementaryGlue B x y) :
    x ≠ rawSquare B v p ∧ y ≠ rawSquare B v p := by
  cases h with
  | square_band d t =>
      constructor
      · intro heq
        have hs := Sum.inl.inj heq
        cases hs
        exact not_open_squareAttach B d t hp
      · simp [rawSquare, rawBand]
  | band_cap f d t =>
      constructor <;>
        simp [rawSquare, rawBand, rawCapTriangle]
  | square_cap f d i hi hpos t =>
      constructor
      · intro heq
        have hs := Sum.inl.inj heq
        cases hs
        exact not_open_squareBoundary B d i t hp
      · simp [rawSquare, rawCapTriangle]
  | cap_seam f d t =>
      constructor <;>
        simp [rawSquare, rawCapTriangle]
  | isolated_cap w i t =>
      constructor
      · intro heq
        have hs := Sum.inl.inj heq
        cases hs
        exact not_open_squareSide i t hp
      · simp [rawSquare, rawIsolatedCap]

/-- A point which is not incident with the generating relation remains a
singleton class in its equivalence closure. -/
theorem eqvGen_eq_iff_of_not_incident
    {α : Type*} {r : α → α → Prop} (x : α)
    (hx : ∀ ⦃a b⦄, r a b → a ≠ x ∧ b ≠ x) :
    ∀ ⦃a b⦄, Relation.EqvGen r a b →
      (a = x ↔ b = x) := by
  intro a b h
  induction h with
  | rel a b hab =>
      have hn := hx hab
      constructor
      · intro ha
        exact False.elim (hn.1 ha)
      · intro hb
        exact False.elim (hn.2 hb)
  | refl =>
      exact Iff.rfl
  | symm a b hab ih =>
      exact ih.symm
  | trans a b c hab hbc ihab ihbc =>
      exact ihab.trans ihbc

/-- A strict-interior square point is equivalent only to itself. -/
theorem eq_of_eqvGen_openSquare
    (B : RibbonBlueprint G) (v : G.Vertex)
    (p : RibbonBandGluing.UnitSquareCell)
    (hp : InOpenUnitSquare p)
    {y : RawCell B}
    (h : Relation.EqvGen (ElementaryGlue B)
      (rawSquare B v p) y) :
    y = rawSquare B v p := by
  exact
    (eqvGen_eq_iff_of_not_incident
      (rawSquare B v p)
      (fun {_ _} hxy =>
        elementary_not_incident_openSquare B v p hp hxy)
      h).mp rfl

/-- Equality in the quotient cannot identify two distinct points if the
first lies in the strict interior of a vertex square. -/
theorem rawSquare_eq_of_quotient_eq
    (B : RibbonBlueprint G) (v w : G.Vertex)
    (p q : RibbonBandGluing.UnitSquareCell)
    (hp : InOpenUnitSquare p)
    (h :
      quotientMap B (rawSquare B v p) =
        quotientMap B (rawSquare B w q)) :
    rawSquare B v p = rawSquare B w q := by
  have heqv :
      Relation.EqvGen (ElementaryGlue B)
        (rawSquare B v p) (rawSquare B w q) :=
    Quotient.exact h
  exact (eq_of_eqvGen_openSquare B v p hp heqv).symm

/-- Each canonical vertex-square map is injective on its strict interior. -/
theorem squareMap_injective_on_open
    (B : RibbonBlueprint G) (v : G.Vertex)
    {p q : RibbonBandGluing.UnitSquareCell}
    (hp : InOpenUnitSquare p) (hq : InOpenUnitSquare q)
    (h : squareMap B v p = squareMap B v q) :
    p = q := by
  have hraw :=
    rawSquare_eq_of_quotient_eq B v v p q hp h
  have hs := Sum.inl.inj hraw
  cases hs
  rfl

/-- Strict interior of a closed edge-band cell. -/
def InOpenBandRectangle
    (B : RibbonBlueprint G) (e : G.Edge)
    (p : RibbonBandGluing.BandRectangleCell B e) : Prop :=
  0 < p.1.1 ∧ p.1.1 < 1 ∧
    0 < p.1.2 ∧ p.1.2 < B.width e

private theorem not_open_bandAttach
    (B : RibbonBlueprint G) (d : G.Dart)
    (t : RibbonBandGluing.AttachmentParam B d) :
    ¬ InOpenBandRectangle B d.1
      (RibbonBandGluing.bandAttach B d t) := by
  intro h
  unfold RibbonBandGluing.bandAttach
    RibbonBandGluing.bandPoint at h
  split at h
  · exact (lt_irrefl (0 : ℝ)) h.1
  · exact (lt_irrefl (1 : ℝ)) h.2.1

private theorem not_open_bandLongBoundary
    (B : RibbonBlueprint G) (d : G.Dart)
    (t : RibbonBoundarySegments.SegmentParam B d 0) :
    ¬ InOpenBandRectangle B d.1
      (RibbonBoundarySegments.bandLongBoundary B d t) := by
  intro h
  unfold RibbonBoundarySegments.bandLongBoundary
    RibbonBoundarySegments.bandLongBoundaryPoint at h
  split at h
  · exact (lt_irrefl (B.width d.1)) h.2.2.2
  · exact (lt_irrefl (0 : ℝ)) h.2.2.1

/-- Neither endpoint of a generating gluing can be a fixed strict-interior
point of an edge band. -/
theorem elementary_not_incident_openBand
    (B : RibbonBlueprint G) (e : G.Edge)
    (p : RibbonBandGluing.BandRectangleCell B e)
    (hp : InOpenBandRectangle B e p)
    {x y : RawCell B}
    (h : ElementaryGlue B x y) :
    x ≠ rawBand B e p ∧ y ≠ rawBand B e p := by
  cases h with
  | square_band d t =>
      constructor
      · simp [rawSquare, rawBand]
      · intro heq
        have hs := Sum.inl.inj (Sum.inr.inj heq)
        cases hs
        exact not_open_bandAttach B d t hp
  | band_cap f d t =>
      constructor
      · intro heq
        have hs := Sum.inl.inj (Sum.inr.inj heq)
        cases hs
        exact not_open_bandLongBoundary B d t hp
      · simp [rawBand, rawCapTriangle]
  | square_cap f d i hi hpos t =>
      constructor <;>
        simp [rawSquare, rawBand, rawCapTriangle]
  | cap_seam f d t =>
      constructor <;>
        simp [rawBand, rawCapTriangle]
  | isolated_cap v i t =>
      constructor <;>
        simp [rawSquare, rawBand, rawIsolatedCap]

/-- A strict-interior band point is equivalent only to itself. -/
theorem eq_of_eqvGen_openBand
    (B : RibbonBlueprint G) (e : G.Edge)
    (p : RibbonBandGluing.BandRectangleCell B e)
    (hp : InOpenBandRectangle B e p)
    {y : RawCell B}
    (h : Relation.EqvGen (ElementaryGlue B)
      (rawBand B e p) y) :
    y = rawBand B e p := by
  exact
    (eqvGen_eq_iff_of_not_incident
      (rawBand B e p)
      (fun {_ _} hxy =>
        elementary_not_incident_openBand B e p hp hxy)
      h).mp rfl

/-- Each canonical edge-band map is injective on its strict interior. -/
theorem bandMap_injective_on_open
    (B : RibbonBlueprint G) (e : G.Edge)
    {p q : RibbonBandGluing.BandRectangleCell B e}
    (hp : InOpenBandRectangle B e p)
    (h : bandMap B e p = bandMap B e q) :
    p = q := by
  have heqv :
      Relation.EqvGen (ElementaryGlue B)
        (rawBand B e p) (rawBand B e q) :=
    Quotient.exact h
  have hraw := (eq_of_eqvGen_openBand B e p hp heqv).symm
  have hs := Sum.inl.inj (Sum.inr.inj hraw)
  cases hs
  rfl

/-- A strict barycentric-coordinate description of the interior of one
isosceles cap triangle.  The three inequalities correspond to its base,
left leg, and right leg. -/
noncomputable def InOpenFaceTriangle
    (B : RibbonBlueprint G) (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : CapMetricGluing.FaceTriangle B f d) : Prop :=
  let s := RibbonBoundaryGeometry.faceStepLength B d
  let H := IsoscelesCapTriangle.height
    (RibbonBoundaryGeometry.capRadius B f) s
  0 < p.1 1 ∧
    0 < H * (p.1 0 + s / 2) - (s / 2) * p.1 1 ∧
    0 < H * (s / 2 - p.1 0) - (s / 2) * p.1 1

private theorem not_open_capBaseSegment
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : Fin 6)
    (t : RibbonBoundarySegments.SegmentParam B d i) :
    ¬ InOpenFaceTriangle B f d
      (RibbonBoundarySegments.capBaseSegment B f d i t) := by
  intro h
  have hy := h.1
  simp [InOpenFaceTriangle,
    RibbonBoundarySegments.capBaseSegment,
    AffineMap.lineMap_apply_module',
    IsoscelesCapTriangle.toEuclidean,
    IsoscelesCapTriangle.leftBase,
    IsoscelesCapTriangle.rightBase] at hy

private theorem not_open_faceRightLeg
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (t : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f)) :
    ¬ InOpenFaceTriangle B f d
      (CapMetricGluing.faceRightLeg B f d t) := by
  intro h
  have hr := h.2.2
  have hRne :
      RibbonBoundaryGeometry.capRadius B f ≠ 0 :=
    ne_of_gt (RibbonBoundaryGeometry.capRadius_pos B f)
  simp only [InOpenFaceTriangle,
    CapMetricGluing.faceRightLeg, CapMetricGluing.rightLeg,
    AffineMap.lineMap_apply_module',
    IsoscelesCapTriangle.toEuclidean_apply_zero,
    IsoscelesCapTriangle.toEuclidean_apply_one,
    IsoscelesCapTriangle.apex,
    IsoscelesCapTriangle.rightBase,
    PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    PiLp.zero_apply, Fin.isValue, smul_eq_mul] at hr
  field_simp [hRne] at hr
  ring_nf at hr
  exact (lt_irrefl (0 : ℝ)) hr

private theorem not_open_faceLeftLeg
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (t : CapMetricGluing.LegParam
      (RibbonBoundaryGeometry.capRadius B f)) :
    ¬ InOpenFaceTriangle B f d
      (CapMetricGluing.faceLeftLeg B f d t) := by
  intro h
  have hl := h.2.1
  have hRne :
      RibbonBoundaryGeometry.capRadius B f ≠ 0 :=
    ne_of_gt (RibbonBoundaryGeometry.capRadius_pos B f)
  simp only [InOpenFaceTriangle,
    CapMetricGluing.faceLeftLeg, CapMetricGluing.leftLeg,
    AffineMap.lineMap_apply_module',
    IsoscelesCapTriangle.toEuclidean_apply_zero,
    IsoscelesCapTriangle.toEuclidean_apply_one,
    IsoscelesCapTriangle.apex,
    IsoscelesCapTriangle.leftBase,
    PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    PiLp.zero_apply, Fin.isValue, smul_eq_mul] at hl
  field_simp [hRne] at hl
  ring_nf at hl
  exact (lt_irrefl (0 : ℝ)) hl

/-- Neither endpoint of a generating gluing can be a fixed strict-interior
point of a cap triangle. -/
theorem elementary_not_incident_openCapTriangle
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : CapMetricGluing.FaceTriangle B f d)
    (hp : InOpenFaceTriangle B f d p)
    {x y : RawCell B}
    (h : ElementaryGlue B x y) :
    x ≠ rawCapTriangle B f d p ∧
      y ≠ rawCapTriangle B f d p := by
  cases h with
  | square_band d' t =>
      constructor <;>
        simp [rawSquare, rawBand, rawCapTriangle]
  | band_cap f' d' t =>
      constructor
      · simp [rawBand, rawCapTriangle]
      · intro heq
        have hs :=
          Sum.inl.inj (Sum.inr.inj (Sum.inr.inj heq))
        cases hs
        exact not_open_capBaseSegment B f d 0 t hp
  | square_cap f' d' i hi hpos t =>
      constructor
      · simp [rawSquare, rawCapTriangle]
      · intro heq
        have hs :=
          Sum.inl.inj (Sum.inr.inj (Sum.inr.inj heq))
        cases hs
        exact not_open_capBaseSegment B f d i t hp
  | cap_seam f' d' t =>
      constructor
      · intro heq
        have hs :=
          Sum.inl.inj (Sum.inr.inj (Sum.inr.inj heq))
        cases hs
        exact not_open_faceRightLeg B f d t hp
      · intro heq
        have hs :=
          Sum.inl.inj (Sum.inr.inj (Sum.inr.inj heq))
        cases hs
        exact not_open_faceLeftLeg B f
          (CapCombinatorics.successor
            B.rotationSystem f d') t hp
  | isolated_cap v i t =>
      constructor <;>
        simp [rawSquare, rawCapTriangle, rawIsolatedCap]

/-- A strict-interior cap-triangle point is equivalent only to itself. -/
theorem eq_of_eqvGen_openCapTriangle
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : CapMetricGluing.FaceTriangle B f d)
    (hp : InOpenFaceTriangle B f d p)
    {y : RawCell B}
    (h : Relation.EqvGen (ElementaryGlue B)
      (rawCapTriangle B f d p) y) :
    y = rawCapTriangle B f d p := by
  exact
    (eqvGen_eq_iff_of_not_incident
      (rawCapTriangle B f d p)
      (fun {_ _} hxy =>
        elementary_not_incident_openCapTriangle
          B f d p hp hxy)
      h).mp rfl

/-- Each canonical cap-triangle map is injective on the displayed strict
interior. -/
theorem capTriangleMap_injective_on_open
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    {p q : CapMetricGluing.FaceTriangle B f d}
    (hp : InOpenFaceTriangle B f d p)
    (h : capTriangleMap B f d p =
      capTriangleMap B f d q) :
    p = q := by
  have heqv :
      Relation.EqvGen (ElementaryGlue B)
        (rawCapTriangle B f d p)
        (rawCapTriangle B f d q) :=
    Quotient.exact h
  have hraw :=
    (eq_of_eqvGen_openCapTriangle B f d p hp heqv).symm
  have hs :=
    Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hraw))
  cases hs
  rfl

private theorem not_open_oppositeSquareSide
    (i : Fin 4) (t : Set.Icc (0 : ℝ) 1) :
    ¬ InOpenUnitSquare (oppositeSquareSide i t) := by
  unfold oppositeSquareSide
  dsimp only
  split_ifs
  · exact not_open_squareSide 3 _
  · exact not_open_squareSide 2 _
  · exact not_open_squareSide 1 _
  · exact not_open_squareSide 0 _

/-- Neither endpoint of a generating gluing can be a fixed strict-interior
point of an isolated-vertex cap square. -/
theorem elementary_not_incident_openIsolatedCap
    (B : RibbonBlueprint G)
    (v : RibbonCellComplex.IsolatedVertex G)
    (p : RibbonBandGluing.UnitSquareCell)
    (hp : InOpenUnitSquare p)
    {x y : RawCell B}
    (h : ElementaryGlue B x y) :
    x ≠ rawIsolatedCap B v p ∧
      y ≠ rawIsolatedCap B v p := by
  cases h with
  | square_band d t =>
      constructor <;>
        simp [rawSquare, rawBand, rawIsolatedCap]
  | band_cap f d t =>
      constructor <;>
        simp [rawBand, rawCapTriangle, rawIsolatedCap]
  | square_cap f d i hi hpos t =>
      constructor <;>
        simp [rawSquare, rawCapTriangle, rawIsolatedCap]
  | cap_seam f d t =>
      constructor <;>
        simp [rawCapTriangle, rawIsolatedCap]
  | isolated_cap w i t =>
      constructor
      · simp [rawSquare, rawIsolatedCap]
      · intro heq
        have hs :=
          Sum.inr.inj (Sum.inr.inj (Sum.inr.inj heq))
        cases hs
        exact not_open_oppositeSquareSide i t hp

/-- A strict-interior isolated-cap point is equivalent only to itself. -/
theorem eq_of_eqvGen_openIsolatedCap
    (B : RibbonBlueprint G)
    (v : RibbonCellComplex.IsolatedVertex G)
    (p : RibbonBandGluing.UnitSquareCell)
    (hp : InOpenUnitSquare p)
    {y : RawCell B}
    (h : Relation.EqvGen (ElementaryGlue B)
      (rawIsolatedCap B v p) y) :
    y = rawIsolatedCap B v p := by
  exact
    (eqvGen_eq_iff_of_not_incident
      (rawIsolatedCap B v p)
      (fun {_ _} hxy =>
        elementary_not_incident_openIsolatedCap
          B v p hp hxy)
      h).mp rfl

/-- Each isolated-cap square is injective on its strict interior. -/
theorem isolatedCapMap_injective_on_open
    (B : RibbonBlueprint G)
    (v : RibbonCellComplex.IsolatedVertex G)
    {p q : RibbonBandGluing.UnitSquareCell}
    (hp : InOpenUnitSquare p)
    (h : isolatedCapMap B v p =
      isolatedCapMap B v q) :
    p = q := by
  have heqv :
      Relation.EqvGen (ElementaryGlue B)
        (rawIsolatedCap B v p)
        (rawIsolatedCap B v q) :=
    Quotient.exact h
  have hraw :=
    (eq_of_eqvGen_openIsolatedCap B v p hp heqv).symm
  have hs :=
    Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hraw))
  cases hs
  rfl

end PolygonalSurfaceInteriors
end SdpBounds
