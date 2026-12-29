import SdpBounds.Proofs.PolygonalCellSeamOverlap

/-!
# Strict halves of non-endpoint seam charts
-/

namespace SdpBounds
namespace PolygonalSeamCellMembership

open PolygonalCellOverlap
open PolygonalFlatChartTypes

variable {G : Multigraph}

/-- A seam point of positive signed depth belongs to its positive strict
cell chart. -/
theorem mem_positiveCell_of_pos
    (B : RibbonBlueprint G)
    (s : SeamIndex B) (p : SeamDomain B s)
    (hp : 0 < seamDepth B s p) :
    seamMap B s p ∈
      (cellChart B (positiveCell B s)).source := by
  rw [cellChart_source]
  rcases s with d | s
  · change 0 < p.1.1.2 at hp
    refine
      ⟨⟨PolygonalSquareBandSeam.squareNear B d p.1,
          PolygonalSquareBandSeam.squareNear_open_of_pos
            B d p.1 hp⟩, ?_⟩
    simp [seamMap, cellMap, positiveCell,
      PolygonalInteriorCharts.openSquareMap,
      PolygonalSquareBandSeam.offExceptionalMap,
      PolygonalSquareBandSeam.seamMap, hp.le]
  · rcases s with fd | s
    · change 0 < p.1.1.2 at hp
      refine
        ⟨⟨PolygonalBandCapSeam.capNear B fd.1 fd.2 p.1,
            PolygonalBandCapSeam.capNear_open_of_pos
              B fd.1 fd.2 p.1 hp⟩, ?_⟩
      simp [seamMap, cellMap, positiveCell,
        PolygonalInteriorCharts.openCapTriangleMap,
        PolygonalBandCapSeam.offExceptionalMap,
        PolygonalBandCapSeam.seamMap, hp.le]
    · rcases s with fdi | fd
      · change 0 < p.1.1.2 at hp
        refine
          ⟨⟨PolygonalSquareCapSeam.capNear
                B fdi.1 fdi.2.1 fdi.2.2 p.1,
              PolygonalSquareCapSeam.capNear_open_of_pos
                B fdi.1 fdi.2.1 fdi.2.2 p.1 hp⟩, ?_⟩
        simp [seamMap, cellMap, positiveCell,
          PolygonalInteriorCharts.openCapTriangleMap,
          PolygonalSquareCapSeam.offExceptionalMap,
          PolygonalSquareCapSeam.seamMap, hp.le]
      · change 0 < p.1.1.2 at hp
        refine
          ⟨⟨PolygonalCapSeam.rightNear B fd.1 fd.2 p.1,
              PolygonalCapSeam.rightNear_open_of_pos
                B fd.1 fd.2 p.1 hp⟩, ?_⟩
        simp [seamMap, cellMap, positiveCell,
          PolygonalInteriorCharts.openCapTriangleMap,
          PolygonalCapSeam.offExceptionalMap,
          PolygonalCapSeam.seamMap, hp.le]

/-- A seam point of negative signed depth belongs to its negative strict
cell chart. -/
theorem mem_negativeCell_of_neg
    (B : RibbonBlueprint G)
    (s : SeamIndex B) (p : SeamDomain B s)
    (hp : seamDepth B s p < 0) :
    seamMap B s p ∈
      (cellChart B (negativeCell B s)).source := by
  rw [cellChart_source]
  rcases s with d | s
  · change p.1.1.2 < 0 at hp
    refine
      ⟨⟨PolygonalSquareBandSeam.bandNear B d p.1,
          PolygonalSquareBandSeam.bandNear_open_of_neg
            B d p.1 (not_le.mpr hp)⟩, ?_⟩
    simp [seamMap, cellMap, negativeCell,
      PolygonalInteriorCharts.openBandMap,
      PolygonalSquareBandSeam.offExceptionalMap,
      PolygonalSquareBandSeam.seamMap, not_le.mpr hp]
  · rcases s with fd | s
    · change p.1.1.2 < 0 at hp
      refine
        ⟨⟨PolygonalBandCapSeam.bandNear B fd.1 fd.2 p.1,
            PolygonalBandCapSeam.bandNear_open_of_neg
              B fd.1 fd.2 p.1 hp⟩, ?_⟩
      simp [seamMap, cellMap, negativeCell,
        PolygonalInteriorCharts.openBandMap,
        PolygonalBandCapSeam.offExceptionalMap,
        PolygonalBandCapSeam.seamMap, not_le.mpr hp]
    · rcases s with fdi | fd
      · change p.1.1.2 < 0 at hp
        refine
          ⟨⟨PolygonalSquareCapSeam.squareNear
                B fdi.1 fdi.2.1 fdi.2.2 p.1,
              PolygonalSquareCapSeam.squareNear_open_of_neg
                B fdi.1 fdi.2.1 fdi.2.2 p.1 hp⟩, ?_⟩
        simp [seamMap, cellMap, negativeCell,
          PolygonalInteriorCharts.openSquareMap,
          PolygonalSquareCapSeam.offExceptionalMap,
          PolygonalSquareCapSeam.seamMap, not_le.mpr hp]
      · change p.1.1.2 < 0 at hp
        refine
          ⟨⟨PolygonalCapSeam.leftNear B fd.1 fd.2 p.1,
              PolygonalCapSeam.leftNear_open_of_neg
                B fd.1 fd.2 p.1 hp⟩, ?_⟩
        simp [seamMap, cellMap, negativeCell,
          PolygonalInteriorCharts.openCapTriangleMap,
          PolygonalCapSeam.offExceptionalMap,
          PolygonalCapSeam.seamMap, not_le.mpr hp]

end PolygonalSeamCellMembership
end SdpBounds
