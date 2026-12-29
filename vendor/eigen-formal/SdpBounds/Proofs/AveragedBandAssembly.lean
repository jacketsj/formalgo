import SdpBounds.Proofs.BandEndMeasures
import SdpBounds.Proofs.BandEstimate
import SdpBounds.Proofs.RibbonBlueprint

/-!
# Assembly of the long-direction band estimate

For each edge rectangle, `H` is the average across its width and `D` is the
derivative of that average in the rescaled long coordinate.  The left and
right collar averages use the explicit probability measures from
`BandEndMeasures`.  The one-dimensional FTC estimate and the physical
rescaling then give equation (8) edge by edge.
-/

open scoped unitInterval

namespace SdpBounds
namespace AveragedBandAssembly

open Multigraph MeasureTheory
open BandEndMeasures
open LineEstimate

variable {G : Multigraph}
variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Long-coordinate data together with the exact physical scaling for a
fixed ribbon blueprint. -/
structure ScaledData (G : Multigraph) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (B : RibbonBlueprint G) where
  H : G.Edge → unitInterval → E
  D : G.Edge → unitInterval → E
  H_left_integrable :
    ∀ e : G.Edge, Integrable (H e) leftEndMeasure
  H_right_integrable :
    ∀ e : G.Edge, Integrable (H e) rightEndMeasure
  pairSq_integrable :
    ∀ e : G.Edge,
      Integrable
        (fun p : unitInterval × unitInterval =>
          normSq (H e p.1 - H e p.2))
        (leftEndMeasure.prod rightEndMeasure)
  D_integrable :
    ∀ e : G.Edge, Integrable (D e)
  DSq_integrable :
    ∀ e : G.Edge, Integrable (fun r => normSq (D e r))
  FTC :
    ∀ (e : G.Edge) (s t : unitInterval),
      H e t - H e s =
        ∫ r, orientedRestriction (D e) s t r
  bandEnergy : G.Edge → ℝ
  physical_scaling :
    ∀ e : G.Edge,
      B.width e * (∫ r, normSq (D e r)) ≤
        (3 / 2 : ℝ) * bandEnergy e

namespace ScaledData

/-- Average on the first physical quarter of an edge rectangle. -/
noncomputable def leftAverage
    {B : RibbonBlueprint G} (D : ScaledData G E B)
    (e : G.Edge) : E :=
  ∫ r, D.H e r ∂leftEndMeasure

/-- Average on the last physical quarter of an edge rectangle. -/
noncomputable def rightAverage
    {B : RibbonBlueprint G} (D : ScaledData G E B)
    (e : G.Edge) : E :=
  ∫ r, D.H e r ∂rightEndMeasure

/-- Package both edge-end averages as a dart-indexed function. -/
noncomputable def collarAverage
    {B : RibbonBlueprint G} (D : ScaledData G E B) :
    G.Dart → E
  | (e, false) => D.leftAverage e
  | (e, true) => D.rightAverage e

/-- The exact edgewise middle-band estimate. -/
theorem band_local
    {B : RibbonBlueprint G} (D : ScaledData G E B)
    (e : G.Edge) :
    B.width e *
      normSq (D.collarAverage (e, false) -
        D.collarAverage (e, true)) ≤
      (3 / 2 : ℝ) * D.bandEnergy e := by
  have hav :=
    BandEstimate.normSq_average_sub_average_le_derivativeEnergy
      leftEndMeasure rightEndMeasure
      (D.H e) (D.D e)
      (D.H_left_integrable e) (D.H_right_integrable e)
      (D.pairSq_integrable e)
      (D.D_integrable e) (D.DSq_integrable e)
      (D.FTC e)
  apply BandEstimate.width_mul_normSq_le_three_halves
    (B.width_pos e).le hav (D.physical_scaling e)

end ScaledData
end AveragedBandAssembly
end SdpBounds
