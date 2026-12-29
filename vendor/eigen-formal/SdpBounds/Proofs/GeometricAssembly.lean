import SdpBounds.Proofs.GeometricCertificate
import SdpBounds.Proofs.SquareBandSummation

/-!
# Assembly of the geometric certificate from local analytic estimates

This file contains no existence assumption used by a headline theorem.  It
records the exact, auditable interface between:

* the polygonal/conformal construction, which supplies a centered
  sphere-valued map of energy at most `8π(g+1)`;
* the local square and collar--band--collar estimates; and
* the finite `GeometricCertificate` consumed by the SDP argument.

The theorem at the end proves all numerical constants rather than storing
them in the interface.
-/

open scoped BigOperators RealInnerProductSpace

namespace SdpBounds
namespace GeometricAssembly

open Multigraph
open SquareBandSummation

abbrev SphereTarget := EuclideanSpace ℝ (Fin 3)

/-- The exact output of averaging a centered unit-sphere map over the vertex
squares, before the universal constants are combined.

`q d` is the average on the width-by-`1/4` collar belonging to dart `d`.
The two displayed inequalities are respectively equations (7) and (8),
already summed over all edge ends/edges. -/
structure LocalAnalyticData (G : Multigraph) (g : ℕ)
    (B : RibbonBlueprint G) where
  average : G.Vertex → SphereTarget
  collarAverage : G.Dart → SphereTarget
  center : ∑ v, average v = 0
  normSq_le_one : ∀ v, normSq (average v) ≤ 1
  surfaceEnergy : ℝ
  surfaceEnergy_nonneg : 0 ≤ surfaceEnergy
  surfaceEnergy_bound :
    surfaceEnergy ≤ 8 * Real.pi * (g + 1)
  deficit_square :
    ∑ v, (1 - normSq (average v)) ≤
      2 * surfaceEnergy
  square_collar :
    (∑ e, B.width e *
      (normSq (average (G.source e) - collarAverage (e, false)) +
       normSq (collarAverage (e, true) - average (G.target e)))) ≤
      8 * surfaceEnergy
  band_middle :
    (∑ e, B.width e *
      normSq (collarAverage (e, false) -
        collarAverage (e, true))) ≤
      (3 / 2 : ℝ) * surfaceEnergy

/-- Local square/band estimates plus the `8π(g+1)` conformal-energy bound
produce exactly the finite certificate used by both SDP reductions. -/
noncomputable def certificateOfLocalAnalyticData
    {G : Multigraph} {g : ℕ}
    (a : G.EdgeWeight) (ha : G.IsFractionalMatching a)
    (B : RibbonBlueprint G)
    (haw : ∀ e, a e ≤ 2 * B.width e)
    (D : LocalAnalyticData G g B) :
    GeometricCertificate G g a := by
  have hw (e : G.Edge) : 0 ≤ B.width e :=
    (B.width_pos e).le
  have hweighted :
      G.weightedEnergy a D.average ≤
        57 * D.surfaceEnergy :=
    weightedEnergy_original_le_of_local
      a B.width ha.1 haw hw D.average D.collarAverage
      D.surfaceEnergy D.surfaceEnergy_nonneg
      D.square_collar D.band_middle
  refine
    { average := D.average
      center := D.center
      normSq_le_one := D.normSq_le_one
      deficit_bound := ?_
      energy_bound := ?_ }
  · calc
      ∑ v, (1 - normSq (D.average v))
          ≤ 2 * D.surfaceEnergy := D.deficit_square
      _ ≤ 2 * (8 * Real.pi * (g + 1)) :=
        mul_le_mul_of_nonneg_left D.surfaceEnergy_bound (by norm_num)
      _ = 16 * Real.pi * (g + 1) := by ring
  · calc
      G.weightedEnergy a D.average
          ≤ 57 * D.surfaceEnergy := hweighted
      _ ≤ 57 * (8 * Real.pi * (g + 1)) :=
        mul_le_mul_of_nonneg_left D.surfaceEnergy_bound (by norm_num)
      _ = 456 * Real.pi * (g + 1) := by ring

end GeometricAssembly
end SdpBounds
