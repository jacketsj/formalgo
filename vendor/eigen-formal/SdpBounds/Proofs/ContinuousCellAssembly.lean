import SdpBounds.Proofs.CellFTC
import SdpBounds.Proofs.RectangleBandAssembly
import SdpBounds.Proofs.VertexSquareAssembly

/-!
# Continuous-derivative adapters for the Euclidean cells

The local estimates are stated for integrable functions because that is the
natural endpoint of the Bochner-integral argument.  A polygonal
Riemann-surface realization supplies continuous maps and continuous
coordinate derivatives on each compact cell.  This file proves once and for
all that those ordinary analytic data imply every integrability field used
by the square and rectangle packages.  Thus a later realization theorem
only has to establish the unit-sphere condition and the coordinatewise
fundamental theorem of calculus.
-/

open scoped unitInterval RealInnerProductSpace

namespace SdpBounds
namespace ContinuousCellAssembly

open Multigraph MeasureTheory

variable {G : Multigraph}
variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem continuous_integrable_unit
    (f : unitInterval → E) (hf : Continuous f) :
    Integrable f := by
  exact hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f)

private theorem continuous_integrable_square
    (f : unitInterval × unitInterval → E) (hf : Continuous f) :
    Integrable f SquareEstimate.squareMeasure := by
  exact hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f)

private theorem continuous_normSq_unit
    (f : unitInterval → E) (hf : Continuous f) :
    Continuous (fun x => normSq (f x)) := by
  unfold normSq
  fun_prop

private theorem continuous_normSq_square
    (f : unitInterval × unitInterval → E) (hf : Continuous f) :
    Continuous (fun x => normSq (f x)) := by
  unfold normSq
  fun_prop

/-- The ordinary `C¹`-level interface on the family of unit vertex squares.
The displayed derivatives are kept explicit so no choice of a Fréchet
coordinate convention is hidden in this adapter. -/
structure SquareData (G : Multigraph) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] where
  F : G.Vertex → (unitInterval × unitInterval) → E
  Dx : G.Vertex → (unitInterval × unitInterval) → E
  Dy : G.Vertex → (unitInterval × unitInterval) → E
  F_continuous : ∀ v, Continuous (F v)
  Dx_continuous : ∀ v, Continuous (Dx v)
  Dy_continuous : ∀ v, Continuous (Dy v)
  unit :
    ∀ (v : G.Vertex) (p : unitInterval × unitInterval),
      normSq (F v p) = 1
  FTC₁ :
    ∀ (v : G.Vertex) (x s y : unitInterval),
      F v (x, y) - F v (s, y) =
        ∫ r, LineEstimate.orientedRestriction
          (fun r => Dx v (r, y)) s x r
  FTC₂ :
    ∀ (v : G.Vertex) (x y t : unitInterval),
      F v (x, y) - F v (x, t) =
        ∫ r, LineEstimate.orientedRestriction
          (fun r => Dy v (x, r)) t y r

namespace SquareData

/-- Continuous cell data supply the complete measure-theoretic square
package. -/
noncomputable def toVertexSquareData
    (D : SquareData G E) :
    VertexSquareAssembly.Data G E := by
  refine
    { F := D.F
      Dx := D.Dx
      Dy := D.Dy
      F_integrable := ?_
      unit := ?_
      Dx_integrable := ?_
      DxSq_integrable := ?_
      Dy_integrable := ?_
      DySq_integrable := ?_
      Dx_row_integrable := ?_
      DxSq_row_integrable := ?_
      Dy_col_integrable := ?_
      DySq_col_integrable := ?_
      FTC₁ := ?_
      FTC₂ := ?_ }
  · intro v
    exact continuous_integrable_square (D.F v) (D.F_continuous v)
  · intro v
    exact Filter.Eventually.of_forall (D.unit v)
  · intro v
    exact continuous_integrable_square (D.Dx v) (D.Dx_continuous v)
  · intro v
    exact continuous_integrable_square _
      (continuous_normSq_square (D.Dx v) (D.Dx_continuous v))
  · intro v
    exact continuous_integrable_square (D.Dy v) (D.Dy_continuous v)
  · intro v
    exact continuous_integrable_square _
      (continuous_normSq_square (D.Dy v) (D.Dy_continuous v))
  · intro v
    filter_upwards with y
    exact continuous_integrable_unit _
      ((D.Dx_continuous v).comp
        (continuous_id.prodMk continuous_const))
  · intro v
    filter_upwards with y
    apply continuous_integrable_unit
    exact continuous_normSq_unit _
      ((D.Dx_continuous v).comp
        (continuous_id.prodMk continuous_const))
  · intro v
    filter_upwards with x
    exact continuous_integrable_unit _
      ((D.Dy_continuous v).comp
        (continuous_const.prodMk continuous_id))
  · intro v
    filter_upwards with x
    apply continuous_integrable_unit
    exact continuous_normSq_unit _
      ((D.Dy_continuous v).comp
        (continuous_const.prodMk continuous_id))
  · intro v
    filter_upwards with y
    exact fun x s => D.FTC₁ v x s y
  · intro v
    filter_upwards with x
    exact fun y t => D.FTC₂ v x y t
end SquareData

/-- Smooth ambient-coordinate data on open neighborhoods of all vertex
squares.  Unlike `SquareData`, this structure contains no integrability or
FTC equation: both are consequences of continuity and the displayed
pointwise derivative identities. -/
structure AmbientSquareData (G : Multigraph) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] where
  F : G.Vertex → (ℝ × ℝ) → E
  Dx : G.Vertex → (ℝ × ℝ) → E
  Dy : G.Vertex → (ℝ × ℝ) → E
  F_continuous : ∀ v, Continuous (F v)
  Dx_continuous : ∀ v, Continuous (Dx v)
  Dy_continuous : ∀ v, Continuous (Dy v)
  unit :
    ∀ (v : G.Vertex) (x y : ℝ),
      x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
      normSq (F v (x, y)) = 1
  hasDeriv₁ :
    ∀ (v : G.Vertex) (x y : ℝ),
      HasDerivAt (fun r => F v (r, y)) (Dx v (x, y)) x
  hasDeriv₂ :
    ∀ (v : G.Vertex) (x y : ℝ),
      HasDerivAt (fun r => F v (x, r)) (Dy v (x, y)) y

namespace AmbientSquareData

/-- Restriction of ambient smooth coordinate data to the probability unit
square.  The exact subtype FTC equations are proved by `CellFTC`. -/
noncomputable def toSquareData
    (D : AmbientSquareData G E) :
    SquareData G E := by
  refine
    { F := fun v p => D.F v (p.1, p.2)
      Dx := fun v p => D.Dx v (p.1, p.2)
      Dy := fun v p => D.Dy v (p.1, p.2)
      F_continuous := ?_
      Dx_continuous := ?_
      Dy_continuous := ?_
      unit := ?_
      FTC₁ := ?_
      FTC₂ := ?_ }
  · intro v
    exact (D.F_continuous v).comp (by fun_prop)
  · intro v
    exact (D.Dx_continuous v).comp (by fun_prop)
  · intro v
    exact (D.Dy_continuous v).comp (by fun_prop)
  · intro v p
    exact D.unit v p.1 p.2 p.1.property p.2.property
  · intro v x s y
    apply CellFTC.sub_eq_integral_orientedRestriction_of_hasDerivAt
      (fun r : ℝ => D.F v (r, y))
      (fun r : ℝ => D.Dx v (r, y)) s x
    · exact (D.Dx_continuous v).comp (by fun_prop)
    · intro r _
      exact D.hasDeriv₁ v r y
  · intro v x y t
    apply CellFTC.sub_eq_integral_orientedRestriction_of_hasDerivAt
      (fun r : ℝ => D.F v (x, r))
      (fun r : ℝ => D.Dy v (x, r)) t y
    · exact (D.Dy_continuous v).comp (by fun_prop)
    · intro r _
      exact D.hasDeriv₂ v x r

/-- Direct adapter from ordinary ambient smooth coordinate data to the full
vertex-square analytic package. -/
noncomputable def toVertexSquareData
    (D : AmbientSquareData G E) :
    VertexSquareAssembly.Data G E :=
  D.toSquareData.toVertexSquareData

end AmbientSquareData

/-- The ordinary continuous-derivative interface on the normalized edge
rectangles. -/
structure RectangleData (G : Multigraph) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (B : RibbonBlueprint G) where
  F : G.Edge → unitInterval × unitInterval → E
  V : G.Edge → unitInterval × unitInterval → E
  F_continuous : ∀ e, Continuous (F e)
  V_continuous : ∀ e, Continuous (V e)
  FTC :
    ∀ (e : G.Edge) (s t u : unitInterval),
      F e (t, u) - F e (s, u) =
        ∫ r, LineEstimate.orientedRestriction
          (fun x => V e (x, u)) s t r

namespace RectangleData

/-- Continuous rectangle data supply the complete measure-theoretic band
package. -/
noncomputable def toRectangleBandData
    {B : RibbonBlueprint G} (D : RectangleData G E B) :
    RectangleBandAssembly.Data G E B := by
  refine
    { F := D.F
      V := D.V
      F_integrable := ?_
      FSq_integrable := ?_
      F_fibre_integrable := ?_
      FSq_fibre_integrable := ?_
      V_integrable := ?_
      VSq_integrable := ?_
      V_fibre_integrable := ?_
      VSq_fibre_integrable := ?_
      FTC := ?_ }
  · intro e
    exact continuous_integrable_square (D.F e) (D.F_continuous e)
  · intro e
    exact continuous_integrable_square _
      (continuous_normSq_square (D.F e) (D.F_continuous e))
  · intro e r
    exact continuous_integrable_unit _
      ((D.F_continuous e).comp
        (continuous_const.prodMk continuous_id))
  · intro e r
    apply continuous_integrable_unit
    exact continuous_normSq_unit _
      ((D.F_continuous e).comp
        (continuous_const.prodMk continuous_id))
  · intro e
    exact continuous_integrable_square (D.V e) (D.V_continuous e)
  · intro e
    exact continuous_integrable_square _
      (continuous_normSq_square (D.V e) (D.V_continuous e))
  · intro e
    filter_upwards with r
    exact continuous_integrable_unit _
      ((D.V_continuous e).comp
        (continuous_const.prodMk continuous_id))
  · intro e
    filter_upwards with r
    apply continuous_integrable_unit
    exact continuous_normSq_unit _
      ((D.V_continuous e).comp
        (continuous_const.prodMk continuous_id))
  · intro e
    filter_upwards with u
    exact fun s t => D.FTC e s t u

end RectangleData

/-- Smooth ambient-coordinate data on open neighborhoods of the normalized
edge rectangles. -/
structure AmbientRectangleData (G : Multigraph) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (B : RibbonBlueprint G) where
  F : G.Edge → (ℝ × ℝ) → E
  V : G.Edge → (ℝ × ℝ) → E
  F_continuous : ∀ e, Continuous (F e)
  V_continuous : ∀ e, Continuous (V e)
  hasDeriv₁ :
    ∀ (e : G.Edge) (x u : ℝ),
      HasDerivAt (fun r => F e (r, u)) (V e (x, u)) x

namespace AmbientRectangleData

/-- Restriction to normalized rectangles, with the exact FTC field derived
from the standard Banach-valued fundamental theorem. -/
noncomputable def toRectangleData
    {B : RibbonBlueprint G} (D : AmbientRectangleData G E B) :
    RectangleData G E B := by
  refine
    { F := fun e p => D.F e (p.1, p.2)
      V := fun e p => D.V e (p.1, p.2)
      F_continuous := ?_
      V_continuous := ?_
      FTC := ?_ }
  · intro e
    exact (D.F_continuous e).comp (by fun_prop)
  · intro e
    exact (D.V_continuous e).comp (by fun_prop)
  · intro e s t u
    apply CellFTC.sub_eq_integral_orientedRestriction_of_hasDerivAt
      (fun r : ℝ => D.F e (r, u))
      (fun r : ℝ => D.V e (r, u)) s t
    · exact (D.V_continuous e).comp (by fun_prop)
    · intro r _
      exact D.hasDeriv₁ e r u

/-- Direct adapter from ordinary ambient smooth coordinates to the complete
rectangle-band analytic package. -/
noncomputable def toRectangleBandData
    {B : RibbonBlueprint G} (D : AmbientRectangleData G E B) :
    RectangleBandAssembly.Data G E B :=
  D.toRectangleData.toRectangleBandData

end AmbientRectangleData
end ContinuousCellAssembly
end SdpBounds
