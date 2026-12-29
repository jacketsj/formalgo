import SdpBounds.Proofs.PolygonalEnergyCells
import SdpBounds.Proofs.PolygonalStrictCharts

/-!
# A prescribed pole away from every energy cell

Riemann's inequality permits prescribing the single possible pole.  For
each component of the polygonal quotient we choose that point in the strict
interior of a cap cell.  If the component contains an edge, a face-cap
triangle is used; otherwise the component is one isolated vertex and the
interior of its second square is used.

The quotient-incidence theorems prove that this point is unequal to every
strict vertex-square and strict edge-band point.  Consequently it is also
away from all three strict pieces of every physical edge strip.
-/

namespace SdpBounds
namespace PolygonalCapPole

open Multigraph
open PolygonalEnergyCells
open PolygonalInteriorCharts
open PolygonalSurfaceComponents
open PolygonalSurfaceInteriors
open PolygonalSurfaceQuotient
open RibbonCellComplex

variable {G : Multigraph}

/-- Every polygonal component contains a strict cap-interior point disjoint
from all strict square and band interiors. -/
theorem exists_point
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    ∃ P : ComponentSurface B c,
      (∀ (v : G.Vertex) (p : OpenUnitSquareCell),
        P.1 ≠ openSquareMap B v p) ∧
      (∀ (e : G.Edge) (p : OpenBandRectangleCell B e),
        P.1 ≠ openBandMap B e p) := by
  classical
  by_cases hedge : Nonempty (ComponentEdge B c)
  · let e : ComponentEdge B c := Classical.choice hedge
    let d : G.Dart := (e.1, false)
    let f : B.rotationSystem.Face :=
      B.rotationSystem.faceOf d
    let fd : FaceDart B.rotationSystem f :=
      ⟨d, rfl⟩
    let p : OpenFaceTriangle B f fd :=
      Classical.choice
        (PolygonalStrictCharts.openFaceTriangleNonempty B f fd)
    let P : ComponentSurface B c :=
      ⟨openCapTriangleMap B f fd p, by
        change
          B.rotationSystem.componentOf
              (G.dartVertex (fd : G.Dart)) = c
        exact e.property⟩
    refine ⟨P, ?_, ?_⟩
    · intro v q heq
      have hq :
          quotientMap B (rawCapTriangle B f fd p.1) =
            quotientMap B (rawSquare B v q.1) := heq
      have heqv :
          Relation.EqvGen (ElementaryGlue B)
            (rawCapTriangle B f fd p.1)
            (rawSquare B v q.1) :=
        Quotient.exact hq
      have hraw :=
        eq_of_eqvGen_openCapTriangle
          B f fd p.1 p.2 heqv
      simp [rawCapTriangle, rawSquare] at hraw
    · intro k q heq
      have hq :
          quotientMap B (rawCapTriangle B f fd p.1) =
            quotientMap B (rawBand B k q.1) := heq
      have heqv :
          Relation.EqvGen (ElementaryGlue B)
            (rawCapTriangle B f fd p.1)
            (rawBand B k q.1) :=
        Quotient.exact hq
      have hraw :=
        eq_of_eqvGen_openCapTriangle
          B f fd p.1 p.2 heqv
      simp [rawCapTriangle, rawBand] at hraw
  · obtain ⟨v, hv⟩ :=
      B.rotationSystem.component_surjective c
    have hvisolated : G.IsIsolated v := by
      intro d hdv
      apply hedge
      refine ⟨⟨d.1, ?_⟩⟩
      calc
        B.rotationSystem.componentOf (G.source d.1) =
            B.rotationSystem.componentOf (G.dartVertex d) :=
          (componentOf_dartVertex_eq_source
            B.rotationSystem d).symm
        _ = B.rotationSystem.componentOf v := by rw [hdv]
        _ = c := hv
    let iv : IsolatedVertex G := ⟨v, hvisolated⟩
    let p : OpenUnitSquareCell :=
      Classical.choice
        PolygonalStrictCharts.openUnitSquareCellNonempty
    let P : ComponentSurface B c :=
      ⟨openIsolatedCapMap B iv p, by
        change B.rotationSystem.componentOf iv.1 = c
        exact hv⟩
    refine ⟨P, ?_, ?_⟩
    · intro w q heq
      have hq :
          quotientMap B (rawIsolatedCap B iv p.1) =
            quotientMap B (rawSquare B w q.1) := heq
      have heqv :
          Relation.EqvGen (ElementaryGlue B)
            (rawIsolatedCap B iv p.1)
            (rawSquare B w q.1) :=
        Quotient.exact hq
      have hraw :=
        eq_of_eqvGen_openIsolatedCap
          B iv p.1 p.2 heqv
      simp [rawIsolatedCap, rawSquare] at hraw
    · intro e q heq
      have hq :
          quotientMap B (rawIsolatedCap B iv p.1) =
            quotientMap B (rawBand B e q.1) := heq
      have heqv :
          Relation.EqvGen (ElementaryGlue B)
            (rawIsolatedCap B iv p.1)
            (rawBand B e q.1) :=
        Quotient.exact hq
      have hraw :=
        eq_of_eqvGen_openIsolatedCap
          B iv p.1 p.2 heqv
      simp [rawIsolatedCap, rawBand] at hraw

end PolygonalCapPole
end SdpBounds
