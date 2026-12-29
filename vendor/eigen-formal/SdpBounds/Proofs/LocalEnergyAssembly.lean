import SdpBounds.Proofs.CollarSummation
import SdpBounds.Proofs.GeometricAssembly

/-!
# Assembly from individual squares, collars, and bands

`GeometricAssembly.LocalAnalyticData` is the concise interface consumed by
the finite SDP proof.  This file proves that interface from quantities
attached to each individual cell of the ribbon surface.  In particular, no
already-summed version of equations (5), (7), or (8) is assumed here.

The fields of `CellEnergyData` have direct geometric meanings:

* `squareVariance v` and `squareEnergy v` belong to the unit square at `v`;
* `collarVariance d` belongs to the collar at the dart `d`;
* `bandEnergy e` belongs to the full collar--band--collar rectangle at `e`.

The only overlap is deliberate: square energy controls the square-side
collar estimate, while band energy controls the long-direction estimate.
Both families are separately bounded by the energy of the whole surface, as
in the paper.
-/

open scoped BigOperators RealInnerProductSpace

namespace SdpBounds
namespace LocalEnergyAssembly

open Multigraph
open GeometricAssembly

/-- Cell-by-cell analytic output of the polygonal ribbon construction. -/
structure CellEnergyData (G : Multigraph) (g : ℕ)
    (B : RibbonBlueprint G) where
  average : G.Vertex → SphereTarget
  collarAverage : G.Dart → SphereTarget
  center : ∑ v, average v = 0
  normSq_le_one : ∀ v, normSq (average v) ≤ 1

  surfaceEnergy : ℝ
  surfaceEnergy_nonneg : 0 ≤ surfaceEnergy
  surfaceEnergy_bound :
    surfaceEnergy ≤ 8 * Real.pi * (g + 1)

  squareVariance : G.Vertex → ℝ
  squareEnergy : G.Vertex → ℝ
  collarVariance : G.Dart → ℝ
  bandEnergy : G.Edge → ℝ

  deficit_local :
    ∀ v, 1 - normSq (average v) ≤ squareVariance v
  square_poincare :
    ∀ v, squareVariance v ≤ 2 * squareEnergy v
  square_energy_sum :
    (∑ v, squareEnergy v) ≤ surfaceEnergy

  collar_local :
    ∀ d, B.width d.1 *
      normSq (average (G.dartVertex d) - collarAverage d) ≤
        4 * collarVariance d
  collars_disjoint :
    ∀ v,
      (∑ d : {d : G.Dart // G.dartVertex d = v},
        collarVariance d) ≤ squareVariance v

  band_local :
    ∀ e, B.width e *
      normSq (collarAverage (e, false) -
        collarAverage (e, true)) ≤
      (3 / 2 : ℝ) * bandEnergy e
  band_energy_sum :
    (∑ e, bandEnergy e) ≤ surfaceEnergy

/-- The deficit bound obtained by summing the individual unit-square
Poincaré estimates. -/
theorem deficit_square
    {G : Multigraph} {g : ℕ} {B : RibbonBlueprint G}
    (D : CellEnergyData G g B) :
    ∑ v, (1 - normSq (D.average v)) ≤
      2 * D.surfaceEnergy := by
  calc
    (∑ v, (1 - normSq (D.average v)))
        ≤ ∑ v, D.squareVariance v :=
      Finset.sum_le_sum fun v _ => D.deficit_local v
    _ ≤ ∑ v, 2 * D.squareEnergy v :=
      Finset.sum_le_sum fun v _ => D.square_poincare v
    _ = 2 * ∑ v, D.squareEnergy v := by
      rw [← Finset.mul_sum]
    _ ≤ 2 * D.surfaceEnergy :=
      mul_le_mul_of_nonneg_left D.square_energy_sum (by norm_num)

/-- Equation (7), derived from the individual dart collars and regrouped by
their incident squares. -/
theorem square_collar
    {G : Multigraph} {g : ℕ} {B : RibbonBlueprint G}
    (D : CellEnergyData G g B) :
    (∑ e, B.width e *
      (normSq (D.average (G.source e) -
          D.collarAverage (e, false)) +
       normSq (D.collarAverage (e, true) -
          D.average (G.target e)))) ≤
      8 * D.surfaceEnergy := by
  exact CollarSummation.squareCollar_le_eight
    B.width D.average D.collarAverage
    D.collarVariance D.squareVariance D.squareEnergy
    D.surfaceEnergy D.collar_local D.collars_disjoint
    D.square_poincare D.square_energy_sum

/-- Equation (8), obtained by summing the individual edge-band estimates. -/
theorem band_middle
    {G : Multigraph} {g : ℕ} {B : RibbonBlueprint G}
    (D : CellEnergyData G g B) :
    (∑ e, B.width e *
      normSq (D.collarAverage (e, false) -
        D.collarAverage (e, true))) ≤
      (3 / 2 : ℝ) * D.surfaceEnergy := by
  calc
    (∑ e, B.width e *
      normSq (D.collarAverage (e, false) -
        D.collarAverage (e, true)))
        ≤ ∑ e, (3 / 2 : ℝ) * D.bandEnergy e :=
      Finset.sum_le_sum fun e _ => D.band_local e
    _ = (3 / 2 : ℝ) * ∑ e, D.bandEnergy e := by
      rw [← Finset.mul_sum]
    _ ≤ (3 / 2 : ℝ) * D.surfaceEnergy :=
      mul_le_mul_of_nonneg_left D.band_energy_sum (by norm_num)

/-- Forget the cell decomposition after all three global estimates have been
proved from it. -/
noncomputable def toLocalAnalyticData
    {G : Multigraph} {g : ℕ} {B : RibbonBlueprint G}
    (D : CellEnergyData G g B) :
    LocalAnalyticData G g B where
  average := D.average
  collarAverage := D.collarAverage
  center := D.center
  normSq_le_one := D.normSq_le_one
  surfaceEnergy := D.surfaceEnergy
  surfaceEnergy_nonneg := D.surfaceEnergy_nonneg
  surfaceEnergy_bound := D.surfaceEnergy_bound
  deficit_square := deficit_square D
  square_collar := square_collar D
  band_middle := band_middle D

/-- Cell-by-cell data directly produce the finite geometric certificate used
by the graph proof. -/
noncomputable def certificateOfCellEnergyData
    {G : Multigraph} {g : ℕ}
    (a : G.EdgeWeight) (ha : G.IsFractionalMatching a)
    (B : RibbonBlueprint G)
    (haw : ∀ e, a e ≤ 2 * B.width e)
    (D : CellEnergyData G g B) :
    GeometricCertificate G g a :=
  certificateOfLocalAnalyticData a ha B haw (toLocalAnalyticData D)

end LocalEnergyAssembly
end SdpBounds
