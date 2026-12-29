import SdpBounds.Proofs.AveragedBandAssembly
import SdpBounds.Proofs.CrossSectionAveraging

/-!
# Constructing the averaged band data from rectangles

This file removes the one-dimensional analytic fields from
`AveragedBandAssembly.ScaledData`.  The input here is a map and its
long-coordinate derivative on each normalized rectangle.  Cross-section
averaging, Jensen, and Fubini construct every one-dimensional field used by
the band estimate.
-/

open scoped unitInterval RealInnerProductSpace

namespace SdpBounds
namespace RectangleBandAssembly

open Multigraph MeasureTheory
open BandEndMeasures CrossSectionAveraging

variable {G : Multigraph}
variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem integrable_leftEnd_of_integrable
    {f : unitInterval → E} (hf : Integrable f) :
    Integrable f leftEndMeasure := by
  have hr :
      Integrable f
        ((volume : Measure unitInterval).restrict
          (Set.Ico 0 oneSixth)) :=
    hf.restrict
  have hs :=
    hr.smul_measure (c := (6 : ENNReal)) (by norm_num)
  simpa only [leftEndMeasure] using hs

private theorem integrable_rightEnd_of_integrable
    {f : unitInterval → E} (hf : Integrable f) :
    Integrable f rightEndMeasure := by
  have hr :
      Integrable f
        ((volume : Measure unitInterval).restrict
          (Set.Ico fiveSixths 1)) :=
    hf.restrict
  have hs :=
    hr.smul_measure (c := (6 : ENNReal)) (by norm_num)
  simpa only [rightEndMeasure] using hs

/-- Squared pairwise differences are integrable under two finite measures
once the function and its squared norm are integrable under each measure. -/
theorem pairSq_integrable
    (μ ν : Measure unitInterval)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : unitInterval → E)
    (hHμ : Integrable H μ)
    (hHν : Integrable H ν)
    (hHsqμ : Integrable (fun r => normSq (H r)) μ)
    (hHsqν : Integrable (fun r => normSq (H r)) ν) :
    Integrable
      (fun p : unitInterval × unitInterval =>
        normSq (H p.1 - H p.2))
      (μ.prod ν) := by
  have hfirst : Integrable (fun p : unitInterval × unitInterval => H p.1)
      (μ.prod ν) :=
    hHμ.comp_fst ν
  have hsecond : Integrable (fun p : unitInterval × unitInterval => H p.2)
      (μ.prod ν) :=
    hHν.comp_snd μ
  have hfirstSq :
      Integrable (fun p : unitInterval × unitInterval => normSq (H p.1))
        (μ.prod ν) :=
    hHsqμ.comp_fst ν
  have hsecondSq :
      Integrable (fun p : unitInterval × unitInterval => normSq (H p.2))
        (μ.prod ν) :=
    hHsqν.comp_snd μ
  have hmajorant :
      Integrable
        (fun p : unitInterval × unitInterval =>
          2 * (normSq (H p.1) + normSq (H p.2)))
        (μ.prod ν) :=
    (hfirstSq.add hsecondSq).const_mul 2
  have hmeas :
      AEStronglyMeasurable
        (fun p : unitInterval × unitInterval =>
          normSq (H p.1 - H p.2))
        (μ.prod ν) :=
    (hfirst.sub hsecond).aestronglyMeasurable.norm.pow 2
  apply Integrable.mono_nonneg hmajorant hmeas
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  filter_upwards with p
  simpa only [sub_eq_add_neg, normSq, norm_neg] using
    SquareEstimate.normSq_add_le_two (H p.1) (-H p.2)

/-- Genuine two-dimensional data on every normalized edge rectangle.

`V` is the derivative with respect to the normalized long coordinate.
The physical long-direction energy is defined below from the exact
width-`B.width e`, length-`3/2` change-of-variables factor.
-/
structure Data (G : Multigraph) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (B : RibbonBlueprint G) where
  F : G.Edge → unitInterval × unitInterval → E
  V : G.Edge → unitInterval × unitInterval → E
  F_integrable :
    ∀ e, Integrable (F e) SquareEstimate.squareMeasure
  FSq_integrable :
    ∀ e, Integrable (fun p => normSq (F e p))
      SquareEstimate.squareMeasure
  F_fibre_integrable :
    ∀ e r, Integrable (fun u => F e (r, u))
  FSq_fibre_integrable :
    ∀ e r, Integrable (fun u => normSq (F e (r, u)))
  V_integrable :
    ∀ e, Integrable (V e) SquareEstimate.squareMeasure
  VSq_integrable :
    ∀ e, Integrable (fun p => normSq (V e p))
      SquareEstimate.squareMeasure
  V_fibre_integrable :
    ∀ e, ∀ᵐ r, Integrable (fun u => V e (r, u))
  VSq_fibre_integrable :
    ∀ e, ∀ᵐ r, Integrable (fun u => normSq (V e (r, u)))
  FTC :
    ∀ (e : G.Edge), ∀ᵐ u, ∀ (s t : unitInterval),
      F e (t, u) - F e (s, u) =
        ∫ r, LineEstimate.orientedRestriction
          (fun x => V e (x, u)) s t r

namespace Data

/-- The cross-section average of the map on an edge rectangle. -/
noncomputable def H
    {B : RibbonBlueprint G} (D : Data G E B)
    (e : G.Edge) : unitInterval → E :=
  crossSection (D.F e)

/-- The cross-section average of the normalized long derivative. -/
noncomputable def averagedDerivative
    {B : RibbonBlueprint G} (D : Data G E B)
    (e : G.Edge) : unitInterval → E :=
  crossSection (D.V e)

/-- Physical long-direction Dirichlet energy on the width-`B.width e`,
length-`3/2` rectangle.  Under `x = (3/2)r` and `y = width*u`,
the area factor is `(3/2)*width` and the squared long derivative contributes
`(2/3)^2`; their product is `(2/3)*width`. -/
noncomputable def bandEnergy
    {B : RibbonBlueprint G} (D : Data G E B)
    (e : G.Edge) : ℝ :=
  (2 / 3 : ℝ) * B.width e *
    (∫ p, normSq (D.V e p) ∂SquareEstimate.squareMeasure)

theorem physical_scaling
    {B : RibbonBlueprint G} (D : Data G E B)
    (e : G.Edge) :
    B.width e *
        (∫ p, normSq (D.V e p)
          ∂SquareEstimate.squareMeasure) =
      (3 / 2 : ℝ) * D.bandEnergy e := by
  unfold bandEnergy
  ring

private theorem H_integrable
    {B : RibbonBlueprint G} (D : Data G E B) (e : G.Edge) :
    Integrable (D.H e) :=
  crossSection_integrable (D.F_integrable e)

private theorem HSq_integrable
    {B : RibbonBlueprint G} (D : Data G E B) (e : G.Edge) :
    Integrable (fun r => normSq (D.H e r)) :=
  normSq_crossSection_integrable
    (D.F e) (D.F_integrable e) (D.FSq_integrable e)
    (Filter.Eventually.of_forall (D.F_fibre_integrable e))
    (Filter.Eventually.of_forall (D.FSq_fibre_integrable e))

/-- All fields of the one-dimensional band package are consequences of
the rectangle data. -/
noncomputable def toScaledData
    {B : RibbonBlueprint G} (D : Data G E B) :
    AveragedBandAssembly.ScaledData G E B := by
  refine
    { H := D.H
      D := D.averagedDerivative
      H_left_integrable := ?_
      H_right_integrable := ?_
      pairSq_integrable := ?_
      D_integrable := ?_
      DSq_integrable := ?_
      FTC := ?_
      bandEnergy := D.bandEnergy
      physical_scaling := ?_ }
  · intro e
    exact integrable_leftEnd_of_integrable (D.H_integrable e)
  · intro e
    exact integrable_rightEnd_of_integrable (D.H_integrable e)
  · intro e
    exact pairSq_integrable leftEndMeasure rightEndMeasure (D.H e)
      (integrable_leftEnd_of_integrable (D.H_integrable e))
      (integrable_rightEnd_of_integrable (D.H_integrable e))
      (integrable_leftEnd_of_integrable (D.HSq_integrable e))
      (integrable_rightEnd_of_integrable (D.HSq_integrable e))
  · intro e
    exact crossSection_integrable (D.V_integrable e)
  · intro e
    exact normSq_crossSection_integrable
      (D.V e) (D.V_integrable e) (D.VSq_integrable e)
      (D.V_fibre_integrable e) (D.VSq_fibre_integrable e)
  · intro e
    exact crossSection_FTC (D.F e) (D.V e)
      (D.F_fibre_integrable e) (D.V_integrable e) (D.FTC e)
  · intro e
    have havg :=
      integral_normSq_crossSection_le
        (D.V e) (D.V_integrable e) (D.VSq_integrable e)
        (D.V_fibre_integrable e) (D.VSq_fibre_integrable e)
    exact
      (mul_le_mul_of_nonneg_left havg (B.width_pos e).le).trans_eq
        (D.physical_scaling e)

end Data
end RectangleBandAssembly
end SdpBounds
