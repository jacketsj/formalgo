import SdpBounds.Proofs.ContinuousCellAssembly
import SdpBounds.Proofs.RibbonAnalyticAssembly

/-!
# Ribbon assembly from ordinary smooth cell coordinates

This is the concrete realization-facing version of
`RibbonAnalyticAssembly.Data`.  Its square and rectangle maps are defined on
ambient real coordinate planes, their displayed partial derivatives are
continuous and pointwise correct, and all Bochner integrability and
fundamental-theorem-of-calculus fields are derived by
`ContinuousCellAssembly`.
-/

open scoped BigOperators RealInnerProductSpace

namespace SdpBounds
namespace ContinuousRibbonAssembly

open Multigraph

abbrev SphereTarget := GeometricAssembly.SphereTarget

/-- Smooth coordinate data remaining after all local measure theory and FTC
bookkeeping have been discharged. -/
structure Data (G : Multigraph) (g : ℕ) (B : RibbonBlueprint G) where
  squares :
    ContinuousCellAssembly.AmbientSquareData G SphereTarget
  bands :
    ContinuousCellAssembly.AmbientRectangleData G SphereTarget B
  collar_compatibility :
    ∀ d : G.Dart,
      VertexSquareAssembly.Data.collarAverage B
          squares.toVertexSquareData d =
        AveragedBandAssembly.ScaledData.collarAverage
          bands.toRectangleBandData.toScaledData d
  center :
    ∑ v,
      VertexSquareAssembly.Data.average
        squares.toVertexSquareData v = 0
  squareEnergy_bound :
    (∑ v,
      VertexSquareAssembly.Data.squareEnergy
        squares.toVertexSquareData v) ≤
        8 * Real.pi * (g + 1)
  bandEnergy_bound :
    (∑ e, bands.toRectangleBandData.bandEnergy e) ≤
      8 * Real.pi * (g + 1)

namespace Data

/-- Forget the ambient smooth-coordinate presentation after deriving all
local analytic fields. -/
noncomputable def toRibbonAnalyticData
    {G : Multigraph} {g : ℕ} {B : RibbonBlueprint G}
    (D : Data G g B) :
    RibbonAnalyticAssembly.Data G g B where
  squares := D.squares.toVertexSquareData
  bands := D.bands.toRectangleBandData
  collar_compatibility := D.collar_compatibility
  center := D.center
  squareEnergy_bound := D.squareEnergy_bound
  bandEnergy_bound := D.bandEnergy_bound

/-- Smooth coordinate data directly produce the finite geometric
certificate used by the SDP proof. -/
noncomputable def certificate
    {G : Multigraph} {g : ℕ}
    (a : G.EdgeWeight) (ha : G.IsFractionalMatching a)
    (B : RibbonBlueprint G)
    (haw : ∀ e, a e ≤ 2 * B.width e)
    (D : Data G g B) :
    GeometricCertificate G g a :=
  D.toRibbonAnalyticData.certificate a ha B haw

end Data
end ContinuousRibbonAssembly
end SdpBounds
