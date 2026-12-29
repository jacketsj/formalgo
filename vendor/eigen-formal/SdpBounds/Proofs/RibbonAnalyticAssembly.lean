import SdpBounds.Proofs.LocalEnergyAssembly
import SdpBounds.Proofs.RectangleBandAssembly
import SdpBounds.Proofs.VertexSquareAssembly

/-!
# Joining the vertex-square and edge-band analytic packages

This is the last bookkeeping layer before the global surface construction.
The only compatibility field says that the two descriptions of a glued
collar have the same average.  Every local and summed inequality in
`CellEnergyData` is then supplied by a theorem already proved in the square
or band modules.
-/

open scoped BigOperators RealInnerProductSpace

namespace SdpBounds
namespace RibbonAnalyticAssembly

open Multigraph MeasureTheory

abbrev SphereTarget := GeometricAssembly.SphereTarget

/-- Analytic data on all polygonal cells, plus the global surface-energy
facts supplied by the closed conformal surface. -/
structure Data (G : Multigraph) (g : ℕ) (B : RibbonBlueprint G) where
  squares : VertexSquareAssembly.Data G SphereTarget
  bands : RectangleBandAssembly.Data G SphereTarget B
  collar_compatibility :
    ∀ d : G.Dart,
      VertexSquareAssembly.Data.collarAverage B squares d =
        AveragedBandAssembly.ScaledData.collarAverage
          bands.toScaledData d
  center :
    ∑ v, VertexSquareAssembly.Data.average squares v = 0
  squareEnergy_bound :
    (∑ v, VertexSquareAssembly.Data.squareEnergy squares v) ≤
      8 * Real.pi * (g + 1)
  bandEnergy_bound :
    (∑ e, bands.bandEnergy e) ≤
      8 * Real.pi * (g + 1)

namespace Data

/-- One common energy budget for the two (overlapping) cell families.
Vertex squares and long edge strips are each bounded by the whole-surface
Dirichlet energy; because their collar regions overlap, their energies must
not be added. -/
noncomputable def cellEnergy
    {G : Multigraph} {g : ℕ} {B : RibbonBlueprint G}
    (R : Data G g B) : ℝ :=
  max
    (∑ v, VertexSquareAssembly.Data.squareEnergy R.squares v)
    (∑ e, R.bands.bandEnergy e)

theorem squareEnergy_nonneg
    {G : Multigraph} {g : ℕ} {B : RibbonBlueprint G}
    (R : Data G g B) (v : G.Vertex) :
    0 ≤ VertexSquareAssembly.Data.squareEnergy R.squares v := by
  unfold VertexSquareAssembly.Data.squareEnergy
  exact add_nonneg
    (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)

theorem bandEnergy_nonneg
    {G : Multigraph} {g : ℕ} {B : RibbonBlueprint G}
    (R : Data G g B) (e : G.Edge) :
    0 ≤ R.bands.bandEnergy e := by
  unfold RectangleBandAssembly.Data.bandEnergy
  exact mul_nonneg
    (mul_nonneg (by norm_num) (B.width_pos e).le)
    (integral_nonneg fun _ => sq_nonneg _)

theorem cellEnergy_nonneg
    {G : Multigraph} {g : ℕ} {B : RibbonBlueprint G}
    (R : Data G g B) :
  0 ≤ R.cellEnergy := by
  unfold cellEnergy
  exact le_trans
    (Finset.sum_nonneg fun v _ => R.squareEnergy_nonneg v)
    (le_max_left _ _)

theorem squareEnergy_sum_le_cellEnergy
    {G : Multigraph} {g : ℕ} {B : RibbonBlueprint G}
    (R : Data G g B) :
    (∑ v, VertexSquareAssembly.Data.squareEnergy R.squares v) ≤
      R.cellEnergy := by
  unfold cellEnergy
  exact le_max_left _ _

theorem bandEnergy_sum_le_cellEnergy
    {G : Multigraph} {g : ℕ} {B : RibbonBlueprint G}
    (R : Data G g B) :
    (∑ e, R.bands.bandEnergy e) ≤ R.cellEnergy := by
  unfold cellEnergy
  exact le_max_right _ _

theorem cellEnergy_bound
    {G : Multigraph} {g : ℕ} {B : RibbonBlueprint G}
    (R : Data G g B) :
    R.cellEnergy ≤ 8 * Real.pi * (g + 1) := by
  unfold cellEnergy
  exact max_le R.squareEnergy_bound R.bandEnergy_bound

/-- All concrete cell data assemble into the detailed local-energy
interface, with no inequality reproved or assumed at this stage. -/
noncomputable def toCellEnergyData
    {G : Multigraph} {g : ℕ} {B : RibbonBlueprint G}
    (R : Data G g B) :
    LocalEnergyAssembly.CellEnergyData G g B := by
  let S := R.squares
  let T := R.bands.toScaledData
  refine
    { average := S.average
      collarAverage :=
        VertexSquareAssembly.Data.collarAverage B S
      center := R.center
      normSq_le_one := S.normSq_average_le_one
      surfaceEnergy := R.cellEnergy
      surfaceEnergy_nonneg := R.cellEnergy_nonneg
      surfaceEnergy_bound := R.cellEnergy_bound
      squareVariance := S.squareVariance
      squareEnergy := S.squareEnergy
      collarVariance :=
        VertexSquareAssembly.Data.collarVariance B S
      bandEnergy := R.bands.bandEnergy
      deficit_local := ?_
      square_poincare := S.squareVariance_le_two_squareEnergy
      square_energy_sum := R.squareEnergy_sum_le_cellEnergy
      collar_local := VertexSquareAssembly.Data.collar_local B S
      collars_disjoint :=
        VertexSquareAssembly.Data.collars_disjoint B S
      band_local := ?_
      band_energy_sum := R.bandEnergy_sum_le_cellEnergy }
  · intro v
    exact (S.deficit_eq_squareVariance v).le
  · intro e
    have h := T.band_local e
    rw [R.collar_compatibility (e, false),
      R.collar_compatibility (e, true)]
    exact h

/-- The joined analytic package directly gives the finite geometric
certificate. -/
noncomputable def certificate
    {G : Multigraph} {g : ℕ}
    (a : G.EdgeWeight) (ha : G.IsFractionalMatching a)
    (B : RibbonBlueprint G)
    (haw : ∀ e, a e ≤ 2 * B.width e)
    (R : Data G g B) :
    GeometricCertificate G g a :=
  LocalEnergyAssembly.certificateOfCellEnergyData
    a ha B haw R.toCellEnergyData

end Data
end RibbonAnalyticAssembly
end SdpBounds
