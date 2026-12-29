import SdpBounds.Proofs.AtlasLocalMediation
import SdpBounds.Proofs.PolygonalBasicTransitions

/-!
# Cell and seam chart types for the polygonal flat atlas

This repackages the eight flat chart kinds as four cell kinds and four seam
kinds, and records the analytic transition from every seam to each of its
two adjacent cells.
-/

open scoped ContDiff Manifold

namespace SdpBounds
namespace PolygonalFlatChartTypes

open PolygonalBasicTransitions
open PolygonalStrictCharts

variable {G : Multigraph}

abbrev CapIndex (B : RibbonBlueprint G) :=
  Σ f : B.rotationSystem.Face,
    RibbonCellComplex.FaceDart B.rotationSystem f

abbrev SquareCapIndex (B : RibbonBlueprint G) :=
  Σ f : B.rotationSystem.Face,
    Σ d : RibbonCellComplex.FaceDart B.rotationSystem f,
      PolygonalGlueClosed.PositiveSquareSegment B f d

/-- The four strict polygon-cell chart kinds. -/
abbrev CellIndex (B : RibbonBlueprint G) :=
  G.Vertex ⊕
    (G.Edge ⊕
      (CapIndex B ⊕ RibbonCellComplex.IsolatedVertex G))

/-- The four non-endpoint seam chart kinds. -/
abbrev SeamIndex (B : RibbonBlueprint G) :=
  G.Dart ⊕
    (CapIndex B ⊕
      (SquareCapIndex B ⊕ CapIndex B))

noncomputable def cellChart
    (B : RibbonBlueprint G) :
    CellIndex B →
      OpenPartialHomeomorph
        (PolygonalSurfaceQuotient.PolygonalSurface B) ℂ
  | Sum.inl v => squareChart B v
  | Sum.inr (Sum.inl e) => bandChart B e
  | Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩)) =>
      capTriangleChart B f d
  | Sum.inr (Sum.inr (Sum.inr v)) =>
      isolatedCapChart B v

noncomputable def seamChart
    (B : RibbonBlueprint G) :
    SeamIndex B →
      OpenPartialHomeomorph
        (PolygonalSurfaceQuotient.PolygonalSurface B) ℂ
  | Sum.inl d => squareBandSeamChart B d
  | Sum.inr (Sum.inl ⟨f, d⟩) =>
      bandCapSeamChart B f d
  | Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩)) =>
      squareCapSeamChart B f d i
  | Sum.inr (Sum.inr (Sum.inr ⟨f, d⟩)) =>
      capSeamChart B f d

/-- Parameter type of a non-endpoint seam chart. -/
abbrev SeamDomain
    (B : RibbonBlueprint G) :
    SeamIndex B → Type
  | Sum.inl d =>
      PolygonalSquareBandSeam.OffExceptionalDomain B d
  | Sum.inr (Sum.inl ⟨f, d⟩) =>
      PolygonalBandCapSeam.OffExceptionalDomain B f d
  | Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩)) =>
      PolygonalSquareCapSeam.OffExceptionalDomain B f d i
  | Sum.inr (Sum.inr (Sum.inr ⟨f, d⟩)) =>
      PolygonalCapSeam.OffExceptionalDomain B f d

/-- Canonical quotient parameterization of a non-endpoint seam. -/
noncomputable def seamMap
    (B : RibbonBlueprint G) :
    (s : SeamIndex B) → SeamDomain B s →
      PolygonalSurfaceQuotient.PolygonalSurface B
  | Sum.inl d, p =>
      PolygonalSquareBandSeam.offExceptionalMap B d p
  | Sum.inr (Sum.inl ⟨f, d⟩), p =>
      PolygonalBandCapSeam.offExceptionalMap B f d p
  | Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩)), p =>
      PolygonalSquareCapSeam.offExceptionalMap B f d i p
  | Sum.inr (Sum.inr (Sum.inr ⟨f, d⟩)), p =>
      PolygonalCapSeam.offExceptionalMap B f d p

/-- Signed transverse depth of a seam parameter. -/
def seamDepth
    (B : RibbonBlueprint G) :
    (s : SeamIndex B) → SeamDomain B s → ℝ
  | Sum.inl _, p => p.1.1.2
  | Sum.inr (Sum.inl _), p => p.1.1.2
  | Sum.inr (Sum.inr (Sum.inl _)), p => p.1.1.2
  | Sum.inr (Sum.inr (Sum.inr _)), p => p.1.1.2

/-- Raw representative selected by a seam parameter on its nonnegative
side. -/
noncomputable def seamPositiveRaw
    (B : RibbonBlueprint G) :
    (s : SeamIndex B) → SeamDomain B s →
      PolygonalSurfaceQuotient.RawCell B
  | Sum.inl d, p =>
      PolygonalSurfaceQuotient.rawSquare B (G.dartVertex d)
        (PolygonalSquareBandSeam.squareNear B d p.1)
  | Sum.inr (Sum.inl ⟨f, d⟩), p =>
      PolygonalSurfaceQuotient.rawCapTriangle B f d
        (PolygonalBandCapSeam.capNear B f d p.1)
  | Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩)), p =>
      PolygonalSurfaceQuotient.rawCapTriangle B f d
        (PolygonalSquareCapSeam.capNear B f d i p.1)
  | Sum.inr (Sum.inr (Sum.inr ⟨f, d⟩)), p =>
      PolygonalSurfaceQuotient.rawCapTriangle B f d
        (PolygonalCapSeam.rightNear B f d p.1)

/-- Raw representative selected by a seam parameter on its negative
side. -/
noncomputable def seamNegativeRaw
    (B : RibbonBlueprint G) :
    (s : SeamIndex B) → SeamDomain B s →
      PolygonalSurfaceQuotient.RawCell B
  | Sum.inl d, p =>
      PolygonalSurfaceQuotient.rawBand B d.1
        (PolygonalSquareBandSeam.bandNear B d p.1)
  | Sum.inr (Sum.inl ⟨f, d⟩), p =>
      PolygonalSurfaceQuotient.rawBand B (d : G.Dart).1
        (PolygonalBandCapSeam.bandNear B f d p.1)
  | Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩)), p =>
      PolygonalSurfaceQuotient.rawSquare B
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
        (PolygonalSquareCapSeam.squareNear B f d i p.1)
  | Sum.inr (Sum.inr (Sum.inr ⟨f, d⟩)), p =>
      PolygonalSurfaceQuotient.rawCapTriangle B f
        (PolygonalCapSeam.NextDart B f d)
        (PolygonalCapSeam.leftNear B f d p.1)

theorem seamChart_source
    (B : RibbonBlueprint G) (s : SeamIndex B) :
    (seamChart B s).source = Set.range (seamMap B s) := by
  rcases s with d | s
  · exact squareBandSeamChart_source B d
  · rcases s with fd | s
    · exact bandCapSeamChart_source B fd.1 fd.2
    · rcases s with fdi | fd
      · exact squareCapSeamChart_source B
          fdi.1 fdi.2.1 fdi.2.2
      · exact capSeamChart_source B fd.1 fd.2

theorem seamMap_eq_positive
    (B : RibbonBlueprint G) (s : SeamIndex B)
    (p : SeamDomain B s)
    (hp : 0 ≤ seamDepth B s p) :
    seamMap B s p =
      PolygonalSurfaceQuotient.quotientMap B
        (seamPositiveRaw B s p) := by
  rcases s with d | s
  · change 0 ≤ p.1.1.2 at hp
    simp [seamMap, seamPositiveRaw,
      PolygonalSquareBandSeam.offExceptionalMap,
      PolygonalSquareBandSeam.seamMap, hp,
      PolygonalSurfaceQuotient.squareMap]
  · rcases s with fd | s
    · change 0 ≤ p.1.1.2 at hp
      simp [seamMap, seamPositiveRaw,
        PolygonalBandCapSeam.offExceptionalMap,
        PolygonalBandCapSeam.seamMap, hp,
        PolygonalSurfaceQuotient.capTriangleMap]
    · rcases s with fdi | fd
      · change 0 ≤ p.1.1.2 at hp
        simp [seamMap, seamPositiveRaw,
          PolygonalSquareCapSeam.offExceptionalMap,
          PolygonalSquareCapSeam.seamMap, hp,
          PolygonalSurfaceQuotient.capTriangleMap]
      · change 0 ≤ p.1.1.2 at hp
        simp [seamMap, seamPositiveRaw,
          PolygonalCapSeam.offExceptionalMap,
          PolygonalCapSeam.seamMap, hp,
          PolygonalSurfaceQuotient.capTriangleMap]

theorem seamMap_eq_negative
    (B : RibbonBlueprint G) (s : SeamIndex B)
    (p : SeamDomain B s)
    (hp : ¬ 0 ≤ seamDepth B s p) :
    seamMap B s p =
      PolygonalSurfaceQuotient.quotientMap B
        (seamNegativeRaw B s p) := by
  rcases s with d | s
  · change ¬ 0 ≤ p.1.1.2 at hp
    simp [seamMap, seamNegativeRaw,
      PolygonalSquareBandSeam.offExceptionalMap,
      PolygonalSquareBandSeam.seamMap, hp,
      PolygonalSurfaceQuotient.bandMap]
  · rcases s with fd | s
    · change ¬ 0 ≤ p.1.1.2 at hp
      simp [seamMap, seamNegativeRaw,
        PolygonalBandCapSeam.offExceptionalMap,
        PolygonalBandCapSeam.seamMap, hp,
        PolygonalSurfaceQuotient.bandMap]
    · rcases s with fdi | fd
      · change ¬ 0 ≤ p.1.1.2 at hp
        simp [seamMap, seamNegativeRaw,
          PolygonalSquareCapSeam.offExceptionalMap,
          PolygonalSquareCapSeam.seamMap, hp,
          PolygonalSurfaceQuotient.squareMap]
      · change ¬ 0 ≤ p.1.1.2 at hp
        simp [seamMap, seamNegativeRaw,
          PolygonalCapSeam.offExceptionalMap,
          PolygonalCapSeam.seamMap, hp,
          PolygonalSurfaceQuotient.capTriangleMap]

/-- The positive signed-depth cell adjacent to a seam. -/
def positiveCell
    (B : RibbonBlueprint G) :
    SeamIndex B → CellIndex B
  | Sum.inl d => Sum.inl (G.dartVertex d)
  | Sum.inr (Sum.inl ⟨f, d⟩) =>
      Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩))
  | Sum.inr (Sum.inr (Sum.inl ⟨f, d, _i⟩)) =>
      Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩))
  | Sum.inr (Sum.inr (Sum.inr ⟨f, d⟩)) =>
      Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩))

/-- The negative signed-depth cell adjacent to a seam. -/
def negativeCell
    (B : RibbonBlueprint G) :
    SeamIndex B → CellIndex B
  | Sum.inl d => Sum.inr (Sum.inl d.1)
  | Sum.inr (Sum.inl ⟨_f, d⟩) =>
      Sum.inr (Sum.inl (d : G.Dart).1)
  | Sum.inr (Sum.inr (Sum.inl ⟨f, d, _i⟩)) =>
      Sum.inl
        (G.dartVertex
          (FaceCycles.facePerm B.rotationSystem d))
  | Sum.inr (Sum.inr (Sum.inr ⟨f, d⟩)) =>
      Sum.inr (Sum.inr
        (Sum.inl
          ⟨f, PolygonalCapSeam.NextDart B f d⟩))

/-- Every seam-to-positive-cell transition is analytic. -/
theorem seam_to_positive_mem
    (B : RibbonBlueprint G) (s : SeamIndex B) :
    (seamChart B s).symm.trans
        (cellChart B (positiveCell B s)) ∈
      contDiffGroupoid ω 𝓘(ℂ) := by
  rcases s with d | s
  · exact squareBand_to_square_mem B d
  · rcases s with fd | s
    · exact bandCap_to_cap_mem B fd.1 fd.2
    · rcases s with fdi | fd
      · exact squareCap_to_cap_mem B
          fdi.1 fdi.2.1 fdi.2.2
      · exact capSeam_to_current_mem B fd.1 fd.2

/-- Every seam-to-negative-cell transition is analytic. -/
theorem seam_to_negative_mem
    (B : RibbonBlueprint G) (s : SeamIndex B) :
    (seamChart B s).symm.trans
        (cellChart B (negativeCell B s)) ∈
      contDiffGroupoid ω 𝓘(ℂ) := by
  rcases s with d | s
  · exact squareBand_to_band_mem B d
  · rcases s with fd | s
    · exact bandCap_to_band_mem B fd.1 fd.2
    · rcases s with fdi | fd
      · exact squareCap_to_square_mem B
          fdi.1 fdi.2.1 fdi.2.2
      · exact capSeam_to_next_mem B fd.1 fd.2

end PolygonalFlatChartTypes
end SdpBounds
