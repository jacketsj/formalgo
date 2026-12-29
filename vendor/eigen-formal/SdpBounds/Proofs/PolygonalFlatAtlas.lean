import SdpBounds.Proofs.PolygonalComponentFlatCover
import SdpBounds.Proofs.PolygonalFlatCompatibility

/-!
# A single finite index for all non-cone polygonal charts

The previously constructed interior and seam charts are collected into one
finite family on a fixed rotation-system component.  This file is purely
organizational: it makes the later charted-space construction and its
finite compatibility proof quantify over one explicit finite type.
-/

namespace SdpBounds
namespace PolygonalFlatAtlas

open Multigraph
open PolygonalEnergyCells
open PolygonalSurfaceComponents

variable {G : Multigraph}

/-- The eight kinds of flat charts on one component. -/
abbrev FlatChartIndex
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :=
  ComponentVertex B c ⊕
    (ComponentEdge B c ⊕
      ((Σ f : B.rotationSystem.Face,
          RibbonCellComplex.FaceDart B.rotationSystem f) ⊕
        (RibbonCellComplex.IsolatedVertex G ⊕
          (G.Dart ⊕
            ((Σ f : B.rotationSystem.Face,
                RibbonCellComplex.FaceDart B.rotationSystem f) ⊕
              ((Σ f : B.rotationSystem.Face,
                  Σ d : RibbonCellComplex.FaceDart B.rotationSystem f,
                    PolygonalGlueClosed.PositiveSquareSegment B f d) ⊕
                (Σ f : B.rotationSystem.Face,
                  RibbonCellComplex.FaceDart
                    B.rotationSystem f)))))))

noncomputable instance flatChartIndexFintype
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    Fintype (FlatChartIndex B c) :=
  Fintype.ofFinite _

/-- The chart represented by a flat-chart index. -/
noncomputable def flatChart
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    FlatChartIndex B c →
      OpenPartialHomeomorph (ComponentSurface B c) ℂ
  | Sum.inl v =>
      PolygonalComponentStrictCharts.squareChart B c v
  | Sum.inr (Sum.inl e) =>
      PolygonalComponentStrictCharts.bandChart B c e
  | Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩)) =>
      PolygonalComponentStrictCharts.capTriangleChart B c f d
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl v))) =>
      PolygonalComponentStrictCharts.isolatedCapChart B c v
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl d)))) =>
      PolygonalComponentStrictCharts.squareBandSeamChart B c d
  | Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩))))) =>
      PolygonalComponentStrictCharts.bandCapSeamChart B c f d
  | Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩)))))) =>
      PolygonalComponentStrictCharts.squareCapSeamChart B c f d i
  | Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨f, d⟩)))))) =>
      PolygonalComponentStrictCharts.capSeamChart B c f d

@[simp] theorem flatChart_square
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (v : ComponentVertex B c) :
    flatChart B c (Sum.inl v) =
      PolygonalComponentStrictCharts.squareChart B c v :=
  rfl

@[simp] theorem flatChart_band
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : ComponentEdge B c) :
    flatChart B c (Sum.inr (Sum.inl e)) =
      PolygonalComponentStrictCharts.bandChart B c e :=
  rfl

/-- The disjunctive flat-cover predicate is exactly membership in the
source of one chart of the finite family. -/
theorem exists_flatChart_of_componentFlatChartCover
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (z : ComponentSurface B c)
    (hz : PolygonalComponentFlatCover.ComponentFlatChartCover B c z) :
    ∃ i : FlatChartIndex B c, z ∈ (flatChart B c i).source := by
  rcases hz with h | h | h | h | h | h | h | h
  · obtain ⟨v, hv⟩ := h
    exact ⟨Sum.inl v, hv⟩
  · obtain ⟨e, he⟩ := h
    exact ⟨Sum.inr (Sum.inl e), he⟩
  · obtain ⟨f, d, hfd⟩ := h
    exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩)), hfd⟩
  · obtain ⟨v, hv⟩ := h
    exact
      ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl v))), hv⟩
  · obtain ⟨d, hd⟩ := h
    exact
      ⟨Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inl d)))), hd⟩
  · obtain ⟨f, d, hfd⟩ := h
    exact
      ⟨Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩))))), hfd⟩
  · obtain ⟨f, d, i, hfdi⟩ := h
    exact
      ⟨Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (Sum.inr
          (Sum.inl ⟨f, d, i⟩)))))), hfdi⟩
  · obtain ⟨f, d, hfd⟩ := h
    exact
      ⟨Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr ⟨f, d⟩)))))), hfd⟩

/-- On a dominant component, the finite flat family covers every point
outside the finite endpoint set. -/
theorem exists_flatChart_of_dominant_of_not_exceptional
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (hn : 2 ≤ Fintype.card G.Vertex)
    (hdominant :
      Fintype.card G.Vertex <
        2 * ComponentSphereCentering.componentSize
          B.rotationSystem c)
    (z : ComponentSurface B c)
    (hz :
      z.1 ∉
        PolygonalComponentFlatCover.exceptionalQuotientSet B) :
    ∃ i : FlatChartIndex B c, z ∈ (flatChart B c i).source :=
  exists_flatChart_of_componentFlatChartCover B c z
    (PolygonalComponentFlatCover.componentFlatChartCover_of_dominant_of_not_exceptional
        B c hn hdominant z hz)

end PolygonalFlatAtlas
end SdpBounds
