import SdpBounds.Proofs.PolygonalPlanarCoordinates
import SdpBounds.Proofs.PolygonalBandCapSeam
import SdpBounds.Proofs.PolygonalSquareCapSeam
import SdpBounds.Proofs.PolygonalSquareBandSeam
import SdpBounds.Proofs.PolygonalCapSeam
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Complex partial charts on strict polygon interiors

The open embeddings previously proved for strict cell interiors are turned
here into genuine `OpenPartialHomeomorph`s from the polygonal quotient to
the complex plane.  These are literal atlas members, not merely coordinate
functions on parameter spaces.
-/

namespace SdpBounds
namespace PolygonalStrictCharts

open PolygonalInteriorCharts
open PolygonalPlanarCoordinates

variable {G : Multigraph}

noncomputable instance openUnitSquareCellNonempty :
    Nonempty OpenUnitSquareCell := by
  exact ⟨⟨⟨((1 / 2 : ℝ), (1 / 2 : ℝ)), by
    norm_num [RibbonBandGluing.InUnitSquare]⟩, by
      norm_num [PolygonalSurfaceInteriors.InOpenUnitSquare]⟩⟩

noncomputable instance openBandRectangleCellNonempty
    (B : RibbonBlueprint G) (e : G.Edge) :
    Nonempty (OpenBandRectangleCell B e) := by
  have hw := B.width_pos e
  exact ⟨⟨⟨((1 / 2 : ℝ), B.width e / 2), by
    constructor
    · norm_num
    constructor
    · norm_num
    constructor
    · positivity
    · linarith⟩, by
      exact ⟨by norm_num, by norm_num, by positivity, by linarith⟩⟩⟩

private theorem openFacePlane_nonempty
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    Nonempty (OpenFacePlane B f d) := by
  let s := RibbonBoundaryGeometry.faceStepLength B d
  let H := IsoscelesCapTriangle.height
    (RibbonBoundaryGeometry.capRadius B f) s
  have hs : 0 < s :=
    RibbonBoundaryGeometry.faceStepLength_pos B d
  have hR : 0 < RibbonBoundaryGeometry.capRadius B f :=
    RibbonBoundaryGeometry.capRadius_pos B f
  have htri :
      s < 2 * RibbonBoundaryGeometry.capRadius B f :=
    RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius B f d
  have hH : 0 < H :=
    IsoscelesCapTriangle.height_pos hR hs.le htri
  let p : IsoscelesCapTriangle.EuclideanPlane :=
    !₂[(0 : ℝ), H / 3]
  refine ⟨⟨p, ?_⟩⟩
  change
    0 < p 1 ∧
      0 < H * (p 0 + s / 2) - (s / 2) * p 1 ∧
      0 < H * (s / 2 - p 0) - (s / 2) * p 1
  change
    0 < H / 3 ∧
      0 < H * (0 + s / 2) - (s / 2) * (H / 3) ∧
      0 < H * (s / 2 - 0) - (s / 2) * (H / 3)
  constructor
  · positivity
  constructor <;> nlinarith

noncomputable instance openFaceTriangleNonempty
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    Nonempty (OpenFaceTriangle B f d) := by
  let p : OpenFacePlane B f d :=
    Classical.choice (openFacePlane_nonempty B f d)
  exact ⟨(openFaceHomeomorph B f d).symm p⟩

/-- Complex chart on a strict vertex-square interior. -/
noncomputable def squareChart
    (B : RibbonBlueprint G) (v : G.Vertex) :
    OpenPartialHomeomorph
      (PolygonalSurfaceQuotient.PolygonalSurface B) ℂ :=
  (openSquareMap_isOpenEmbedding B v
      |>.toOpenPartialHomeomorph (openSquareMap B v)).symm.trans
    (openUnitSquareCoord_isOpenEmbedding
      |>.toOpenPartialHomeomorph openUnitSquareCoord)

/-- Complex chart on a strict edge-band interior. -/
noncomputable def bandChart
    (B : RibbonBlueprint G) (e : G.Edge) :
    OpenPartialHomeomorph
      (PolygonalSurfaceQuotient.PolygonalSurface B) ℂ :=
  (openBandMap_isOpenEmbedding B e
      |>.toOpenPartialHomeomorph (openBandMap B e)).symm.trans
    (openBandCoord_isOpenEmbedding B e
      |>.toOpenPartialHomeomorph (openBandCoord B e))

/-- Complex chart on a strict cap-triangle interior. -/
noncomputable def capTriangleChart
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    OpenPartialHomeomorph
      (PolygonalSurfaceQuotient.PolygonalSurface B) ℂ :=
  (openCapTriangleMap_isOpenEmbedding B f d
      |>.toOpenPartialHomeomorph
        (openCapTriangleMap B f d)).symm.trans
    (openFaceCoord_isOpenEmbedding B f d
      |>.toOpenPartialHomeomorph (openFaceCoord B f d))

/-- Complex chart on the strict interior of an isolated square cap. -/
noncomputable def isolatedCapChart
    (B : RibbonBlueprint G)
    (v : RibbonCellComplex.IsolatedVertex G) :
    OpenPartialHomeomorph
      (PolygonalSurfaceQuotient.PolygonalSurface B) ℂ :=
  (openIsolatedCapMap_isOpenEmbedding B v
      |>.toOpenPartialHomeomorph
        (openIsolatedCapMap B v)).symm.trans
    (openUnitSquareCoord_isOpenEmbedding
      |>.toOpenPartialHomeomorph openUnitSquareCoord)

/-- Complex chart across a non-cone square--band seam.  The coordinate is
arclength plus `i` times signed depth. -/
noncomputable def squareBandSeamChart
    (B : RibbonBlueprint G) (d : G.Dart) :
    OpenPartialHomeomorph
      (PolygonalSurfaceQuotient.PolygonalSurface B) ℂ :=
  (PolygonalSquareBandSeam.offExceptionalMap_isOpenEmbedding B d
      |>.toOpenPartialHomeomorph
        (PolygonalSquareBandSeam.offExceptionalMap B d)).symm.trans
    (PolygonalSquareBandSeam.offExceptionalCoord_isOpenEmbedding B d
      |>.toOpenPartialHomeomorph
        (PolygonalSquareBandSeam.offExceptionalCoord B d))

/-- Complex chart across a non-cone band--cap seam, using arclength and
signed Euclidean normal depth. -/
noncomputable def bandCapSeamChart
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    OpenPartialHomeomorph
      (PolygonalSurfaceQuotient.PolygonalSurface B) ℂ :=
  (PolygonalBandCapSeam.offExceptionalMap_isOpenEmbedding B f d
      |>.toOpenPartialHomeomorph
        (PolygonalBandCapSeam.offExceptionalMap B f d)).symm.trans
    (PolygonalBandCapSeam.offExceptionalCoord_isOpenEmbedding B f d
      |>.toOpenPartialHomeomorph
        (PolygonalBandCapSeam.offExceptionalCoord B f d))

/-- Complex chart across a non-cone square--cap seam. -/
noncomputable def squareCapSeamChart
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : PolygonalGlueClosed.PositiveSquareSegment B f d) :
    OpenPartialHomeomorph
      (PolygonalSurfaceQuotient.PolygonalSurface B) ℂ :=
  (PolygonalSquareCapSeam.offExceptionalMap_isOpenEmbedding B f d i
      |>.toOpenPartialHomeomorph
        (PolygonalSquareCapSeam.offExceptionalMap B f d i)).symm.trans
    (PolygonalSquareCapSeam.offExceptionalCoord_isOpenEmbedding B f d i
      |>.toOpenPartialHomeomorph
        (PolygonalSquareCapSeam.offExceptionalCoord B f d i))

/-- Complex chart across a non-cone seam between consecutive cap
triangles. -/
noncomputable def capSeamChart
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    OpenPartialHomeomorph
      (PolygonalSurfaceQuotient.PolygonalSurface B) ℂ :=
  (PolygonalCapSeam.offExceptionalMap_isOpenEmbedding B f d
      |>.toOpenPartialHomeomorph
        (PolygonalCapSeam.offExceptionalMap B f d)).symm.trans
    (PolygonalCapSeam.offExceptionalConjCoord_isOpenEmbedding B f d
      |>.toOpenPartialHomeomorph
        (PolygonalCapSeam.offExceptionalConjCoord B f d))

theorem squareChart_source
    (B : RibbonBlueprint G) (v : G.Vertex) :
    (squareChart B v).source =
      Set.range (openSquareMap B v) := by
  simp [squareChart]

theorem bandChart_source
    (B : RibbonBlueprint G) (e : G.Edge) :
    (bandChart B e).source =
      Set.range (openBandMap B e) := by
  simp [bandChart]

theorem capTriangleChart_source
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    (capTriangleChart B f d).source =
      Set.range (openCapTriangleMap B f d) := by
  simp [capTriangleChart]

theorem isolatedCapChart_source
    (B : RibbonBlueprint G)
    (v : RibbonCellComplex.IsolatedVertex G) :
    (isolatedCapChart B v).source =
      Set.range (openIsolatedCapMap B v) := by
  simp [isolatedCapChart]

theorem squareBandSeamChart_source
    (B : RibbonBlueprint G) (d : G.Dart) :
    (squareBandSeamChart B d).source =
      Set.range
        (PolygonalSquareBandSeam.offExceptionalMap B d) := by
  simp [squareBandSeamChart]

theorem squareCapSeamChart_source
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : PolygonalGlueClosed.PositiveSquareSegment B f d) :
    (squareCapSeamChart B f d i).source =
      Set.range
        (PolygonalSquareCapSeam.offExceptionalMap B f d i) := by
  simp [squareCapSeamChart]

theorem bandCapSeamChart_source
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    (bandCapSeamChart B f d).source =
      Set.range
        (PolygonalBandCapSeam.offExceptionalMap B f d) := by
  simp [bandCapSeamChart]

theorem capSeamChart_source
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    (capSeamChart B f d).source =
      Set.range
        (PolygonalCapSeam.offExceptionalMap B f d) := by
  simp [capSeamChart]

theorem squareChart_apply_openSquareMap
    (B : RibbonBlueprint G) (v : G.Vertex)
    (p : OpenUnitSquareCell) :
    squareChart B v (openSquareMap B v p) =
      openUnitSquareCoord p := by
  let E :=
    (openSquareMap_isOpenEmbedding B v).toOpenPartialHomeomorph
      (openSquareMap B v)
  have hinv : E.symm (E p) = p :=
    E.left_inv (by simp [E])
  simpa [squareChart, E] using
    congrArg openUnitSquareCoord hinv

theorem squareChart_symm_openUnitSquareCoord
    (B : RibbonBlueprint G) (v : G.Vertex)
    (p : OpenUnitSquareCell) :
    (squareChart B v).symm (openUnitSquareCoord p) =
      openSquareMap B v p := by
  rw [← squareChart_apply_openSquareMap B v p]
  apply OpenPartialHomeomorph.left_inv
  rw [squareChart_source]
  exact ⟨p, rfl⟩

theorem squareChart_target
    (B : RibbonBlueprint G) (v : G.Vertex) :
    (squareChart B v).target =
      Set.range openUnitSquareCoord := by
  simp [squareChart]

theorem bandChart_apply_openBandMap
    (B : RibbonBlueprint G) (e : G.Edge)
    (p : OpenBandRectangleCell B e) :
    bandChart B e (openBandMap B e p) =
      openBandCoord B e p := by
  let E :=
    (openBandMap_isOpenEmbedding B e).toOpenPartialHomeomorph
      (openBandMap B e)
  have hinv : E.symm (E p) = p :=
    E.left_inv (by simp [E])
  simpa [bandChart, E] using
    congrArg (openBandCoord B e) hinv

theorem bandChart_symm_openBandCoord
    (B : RibbonBlueprint G) (e : G.Edge)
    (p : OpenBandRectangleCell B e) :
    (bandChart B e).symm (openBandCoord B e p) =
      openBandMap B e p := by
  rw [← bandChart_apply_openBandMap B e p]
  apply OpenPartialHomeomorph.left_inv
  rw [bandChart_source]
  exact ⟨p, rfl⟩

theorem bandChart_target
    (B : RibbonBlueprint G) (e : G.Edge) :
    (bandChart B e).target =
      Set.range (openBandCoord B e) := by
  simp [bandChart]

/-- The strict cap chart reads the literal Euclidean triangle coordinate. -/
theorem capTriangleChart_apply_openCapTriangleMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : OpenFaceTriangle B f d) :
    capTriangleChart B f d (openCapTriangleMap B f d p) =
      openFaceCoord B f d p := by
  let E :=
    (openCapTriangleMap_isOpenEmbedding B f d).toOpenPartialHomeomorph
      (openCapTriangleMap B f d)
  have hinv : E.symm (E p) = p :=
    E.left_inv (by simp [E])
  simpa [capTriangleChart, E] using
    congrArg (openFaceCoord B f d) hinv

/-- The strict isolated-cap chart reads the literal Euclidean square
coordinate. -/
theorem isolatedCapChart_apply_openIsolatedCapMap
    (B : RibbonBlueprint G)
    (v : RibbonCellComplex.IsolatedVertex G)
    (p : OpenUnitSquareCell) :
    isolatedCapChart B v (openIsolatedCapMap B v p) =
      openUnitSquareCoord p := by
  let E :=
    (openIsolatedCapMap_isOpenEmbedding B v).toOpenPartialHomeomorph
      (openIsolatedCapMap B v)
  have hinv : E.symm (E p) = p :=
    E.left_inv (by simp [E])
  simpa [isolatedCapChart, E] using
    congrArg openUnitSquareCoord hinv

/-- The square--band seam chart reads its literal signed coordinate. -/
theorem squareBandSeamChart_apply_offExceptionalMap
    (B : RibbonBlueprint G) (d : G.Dart)
    (p : PolygonalSquareBandSeam.OffExceptionalDomain B d) :
    squareBandSeamChart B d
        (PolygonalSquareBandSeam.offExceptionalMap B d p) =
      PolygonalSquareBandSeam.offExceptionalCoord B d p := by
  let E :=
    (PolygonalSquareBandSeam.offExceptionalMap_isOpenEmbedding B d)
      |>.toOpenPartialHomeomorph
        (PolygonalSquareBandSeam.offExceptionalMap B d)
  have hinv : E.symm (E p) = p :=
    E.left_inv (by simp [E])
  simpa [squareBandSeamChart, E] using
    congrArg
      (PolygonalSquareBandSeam.offExceptionalCoord B d) hinv

theorem squareBandSeamChart_target
    (B : RibbonBlueprint G) (d : G.Dart) :
    (squareBandSeamChart B d).target =
      Set.range
        (PolygonalSquareBandSeam.offExceptionalCoord B d) := by
  simp [squareBandSeamChart]

theorem squareBandSeamChart_symm_offExceptionalCoord
    (B : RibbonBlueprint G) (d : G.Dart)
    (p : PolygonalSquareBandSeam.OffExceptionalDomain B d) :
    (squareBandSeamChart B d).symm
        (PolygonalSquareBandSeam.offExceptionalCoord B d p) =
      PolygonalSquareBandSeam.offExceptionalMap B d p := by
  rw [← squareBandSeamChart_apply_offExceptionalMap B d p]
  apply OpenPartialHomeomorph.left_inv
  rw [squareBandSeamChart_source]
  exact ⟨p, rfl⟩

/-- The band--cap seam chart reads its literal signed coordinate. -/
theorem bandCapSeamChart_apply_offExceptionalMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : PolygonalBandCapSeam.OffExceptionalDomain B f d) :
    bandCapSeamChart B f d
        (PolygonalBandCapSeam.offExceptionalMap B f d p) =
      PolygonalBandCapSeam.offExceptionalCoord B f d p := by
  let E :=
    (PolygonalBandCapSeam.offExceptionalMap_isOpenEmbedding B f d)
      |>.toOpenPartialHomeomorph
        (PolygonalBandCapSeam.offExceptionalMap B f d)
  have hinv : E.symm (E p) = p :=
    E.left_inv (by simp [E])
  simpa [bandCapSeamChart, E] using
    congrArg
      (PolygonalBandCapSeam.offExceptionalCoord B f d) hinv

theorem bandCapSeamChart_target
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    (bandCapSeamChart B f d).target =
      Set.range
        (PolygonalBandCapSeam.offExceptionalCoord B f d) := by
  simp [bandCapSeamChart]

theorem bandCapSeamChart_symm_offExceptionalCoord
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : PolygonalBandCapSeam.OffExceptionalDomain B f d) :
    (bandCapSeamChart B f d).symm
        (PolygonalBandCapSeam.offExceptionalCoord B f d p) =
      PolygonalBandCapSeam.offExceptionalMap B f d p := by
  rw [← bandCapSeamChart_apply_offExceptionalMap B f d p]
  apply OpenPartialHomeomorph.left_inv
  rw [bandCapSeamChart_source]
  exact ⟨p, rfl⟩

/-- The square--cap seam chart reads its literal signed coordinate. -/
theorem squareCapSeamChart_apply_offExceptionalMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : PolygonalGlueClosed.PositiveSquareSegment B f d)
    (p : PolygonalSquareCapSeam.OffExceptionalDomain B f d i) :
    squareCapSeamChart B f d i
        (PolygonalSquareCapSeam.offExceptionalMap B f d i p) =
      PolygonalSquareCapSeam.offExceptionalCoord B f d i p := by
  let E :=
    (PolygonalSquareCapSeam.offExceptionalMap_isOpenEmbedding B f d i)
      |>.toOpenPartialHomeomorph
        (PolygonalSquareCapSeam.offExceptionalMap B f d i)
  have hinv : E.symm (E p) = p :=
    E.left_inv (by simp [E])
  simpa [squareCapSeamChart, E] using
    congrArg
      (PolygonalSquareCapSeam.offExceptionalCoord B f d i) hinv

theorem squareCapSeamChart_target
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : PolygonalGlueClosed.PositiveSquareSegment B f d) :
    (squareCapSeamChart B f d i).target =
      Set.range
        (PolygonalSquareCapSeam.offExceptionalCoord B f d i) := by
  simp [squareCapSeamChart]

theorem squareCapSeamChart_symm_offExceptionalCoord
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : PolygonalGlueClosed.PositiveSquareSegment B f d)
    (p : PolygonalSquareCapSeam.OffExceptionalDomain B f d i) :
    (squareCapSeamChart B f d i).symm
        (PolygonalSquareCapSeam.offExceptionalCoord B f d i p) =
      PolygonalSquareCapSeam.offExceptionalMap B f d i p := by
  rw [← squareCapSeamChart_apply_offExceptionalMap B f d i p]
  apply OpenPartialHomeomorph.left_inv
  rw [squareCapSeamChart_source]
  exact ⟨p, rfl⟩

/-- The cap--cap seam chart reads its orientation-corrected coordinate. -/
theorem capSeamChart_apply_offExceptionalMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : PolygonalCapSeam.OffExceptionalDomain B f d) :
    capSeamChart B f d
        (PolygonalCapSeam.offExceptionalMap B f d p) =
      PolygonalCapSeam.offExceptionalConjCoord B f d p := by
  let E :=
    (PolygonalCapSeam.offExceptionalMap_isOpenEmbedding B f d)
      |>.toOpenPartialHomeomorph
        (PolygonalCapSeam.offExceptionalMap B f d)
  have hinv : E.symm (E p) = p :=
    E.left_inv (by simp [E])
  simpa [capSeamChart, E] using
    congrArg
      (PolygonalCapSeam.offExceptionalConjCoord B f d) hinv

theorem capSeamChart_target
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    (capSeamChart B f d).target =
      Set.range
        (PolygonalCapSeam.offExceptionalConjCoord B f d) := by
  simp [capSeamChart]

theorem capSeamChart_symm_offExceptionalConjCoord
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : PolygonalCapSeam.OffExceptionalDomain B f d) :
    (capSeamChart B f d).symm
        (PolygonalCapSeam.offExceptionalConjCoord B f d p) =
      PolygonalCapSeam.offExceptionalMap B f d p := by
  rw [← capSeamChart_apply_offExceptionalMap B f d p]
  apply OpenPartialHomeomorph.left_inv
  rw [capSeamChart_source]
  exact ⟨p, rfl⟩

end PolygonalStrictCharts
end SdpBounds
