import SdpBounds.Proofs.CellFTC
import SdpBounds.Proofs.RectangleBandAssembly
import SdpBounds.Proofs.VertexSquareAssembly

/-!
# Closed-cell continuity with integrable interior derivatives

Pullbacks of a holomorphic sphere map through a polygonal cell are
continuous on the closed cell and smooth on its strict interior.  At cone
vertices their coordinate derivatives need not extend continuously to the
corners, so the `ContinuousCellAssembly` interface is stronger than what is
available.

This file supplies the exact adapter needed by the polygonal construction.
The map itself is only required to be continuous on the closed Euclidean
square.  Its coordinate derivatives are required to be integrable (together
with their squared norms), and to be the genuine derivatives in the open
coordinate directions.  The endpoint-continuous FTC proved in `CellFTC`
then produces all a.e. line identities consumed by the square and band
estimates.
-/

open scoped unitInterval RealInnerProductSpace

namespace SdpBounds
namespace InteriorCellAssembly

open Multigraph MeasureTheory Set

variable {G : Multigraph}
variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The closed ambient unit square. -/
def closedSquare : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

private theorem continuous_restrict_square
    (F : (ℝ × ℝ) → E)
    (hF : ContinuousOn F closedSquare) :
    Continuous (fun p : unitInterval × unitInterval =>
      F (p.1, p.2)) := by
  apply hF.comp_continuous (by fun_prop)
  intro p
  exact ⟨p.1.property, p.2.property⟩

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

/-- The two endpoints of the unit interval are null. -/
private theorem ae_mem_openUnitInterval :
    ∀ᵐ x : unitInterval, (x : ℝ) ∈ Set.Ioo 0 1 := by
  rw [MeasureTheory.ae_iff]
  let s : Set unitInterval :=
    {x | ¬(x : ℝ) ∈ Set.Ioo 0 1}
  have hs : s ⊆ ({0, 1} : Set unitInterval) := by
    intro x hx
    simp only [s, Set.mem_setOf_eq] at hx
    by_cases hzero : (x : ℝ) = 0
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact Or.inl (Subtype.ext hzero)
    · have hx0 : (0 : ℝ) < x :=
        lt_of_le_of_ne x.property.1 (Ne.symm hzero)
      rcases lt_or_eq_of_le x.property.2 with hx1 | hone
      · exact (hx ⟨hx0, hx1⟩).elim
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        exact Or.inr (Subtype.ext hone)
  change volume s = 0
  have hsfinite : s.Finite :=
    ((Set.finite_singleton (1 : unitInterval)).insert 0).subset hs
  exact hsfinite.measure_zero volume

/-- Interior-Sobolev data on all vertex squares.  The a.e. fibre
integrability fields are precisely the Fubini output obtained from a finite
global Dirichlet-energy bound. -/
structure SquareData (G : Multigraph) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] where
  F : G.Vertex → (ℝ × ℝ) → E
  Dx : G.Vertex → (ℝ × ℝ) → E
  Dy : G.Vertex → (ℝ × ℝ) → E
  F_continuousOn :
    ∀ v, ContinuousOn (F v) closedSquare
  unit :
    ∀ (v : G.Vertex) (x y : ℝ),
      x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
      normSq (F v (x, y)) = 1
  Dx_integrable :
    ∀ v, Integrable
      (fun p : unitInterval × unitInterval => Dx v (p.1, p.2))
      SquareEstimate.squareMeasure
  DxSq_integrable :
    ∀ v, Integrable
      (fun p : unitInterval × unitInterval =>
        normSq (Dx v (p.1, p.2)))
      SquareEstimate.squareMeasure
  Dy_integrable :
    ∀ v, Integrable
      (fun p : unitInterval × unitInterval => Dy v (p.1, p.2))
      SquareEstimate.squareMeasure
  DySq_integrable :
    ∀ v, Integrable
      (fun p : unitInterval × unitInterval =>
        normSq (Dy v (p.1, p.2)))
      SquareEstimate.squareMeasure
  Dx_row_integrable :
    ∀ v, ∀ᵐ y : unitInterval,
      Integrable (fun x : unitInterval => Dx v (x, y))
  DxSq_row_integrable :
    ∀ v, ∀ᵐ y : unitInterval,
      Integrable (fun x : unitInterval => normSq (Dx v (x, y)))
  Dy_col_integrable :
    ∀ v, ∀ᵐ x : unitInterval,
      Integrable (fun y : unitInterval => Dy v (x, y))
  DySq_col_integrable :
    ∀ v, ∀ᵐ x : unitInterval,
      Integrable (fun y : unitInterval => normSq (Dy v (x, y)))
  hasDeriv₁ :
    ∀ (v : G.Vertex) (x y : ℝ),
      x ∈ Set.Ioo 0 1 → y ∈ Set.Ioo 0 1 →
      HasDerivAt (fun r => F v (r, y)) (Dx v (x, y)) x
  hasDeriv₂ :
    ∀ (v : G.Vertex) (x y : ℝ),
      x ∈ Set.Ioo 0 1 → y ∈ Set.Ioo 0 1 →
      HasDerivAt (fun r => F v (x, r)) (Dy v (x, y)) y

namespace SquareData

/-- Forget the ambient presentation after deriving the exact a.e.-FTC
vertex-square package. -/
noncomputable def toVertexSquareData
    (D : SquareData G E) :
    VertexSquareAssembly.Data G E := by
  refine
    { F := fun v p => D.F v (p.1, p.2)
      Dx := fun v p => D.Dx v (p.1, p.2)
      Dy := fun v p => D.Dy v (p.1, p.2)
      F_integrable := ?_
      unit := ?_
      Dx_integrable := D.Dx_integrable
      DxSq_integrable := D.DxSq_integrable
      Dy_integrable := D.Dy_integrable
      DySq_integrable := D.DySq_integrable
      Dx_row_integrable := D.Dx_row_integrable
      DxSq_row_integrable := D.DxSq_row_integrable
      Dy_col_integrable := D.Dy_col_integrable
      DySq_col_integrable := D.DySq_col_integrable
      FTC₁ := ?_
      FTC₂ := ?_ }
  · intro v
    exact continuous_integrable_square _
      (continuous_restrict_square (D.F v) (D.F_continuousOn v))
  · intro v
    filter_upwards with p
    exact D.unit v p.1 p.2 p.1.property p.2.property
  · intro v
    filter_upwards [D.Dx_row_integrable v,
      ae_mem_openUnitInterval] with y hy hyopen
    intro x s
    apply
      CellFTC.sub_eq_integral_orientedRestriction_of_interior_hasDerivAt'
        (fun r => D.F v (r, y))
        (fun r => D.Dx v (r, y)) s x
    · have hline :
          ContinuousOn
            (D.F v ∘ fun r : ℝ => (r, (y : ℝ)))
            (Set.Icc (0 : ℝ) 1) := by
        apply (D.F_continuousOn v).comp (by fun_prop)
        intro r hr
        exact ⟨hr, y.property⟩
      exact hline
    · simpa only using hy
    · intro r hr
      exact D.hasDeriv₁ v r y hr hyopen
  · intro v
    filter_upwards [D.Dy_col_integrable v,
      ae_mem_openUnitInterval] with x hx hxopen
    intro y t
    apply
      CellFTC.sub_eq_integral_orientedRestriction_of_interior_hasDerivAt'
        (fun r => D.F v (x, r))
        (fun r => D.Dy v (x, r)) t y
    · have hline :
          ContinuousOn
            (D.F v ∘ fun r : ℝ => ((x : ℝ), r))
            (Set.Icc (0 : ℝ) 1) := by
        apply (D.F_continuousOn v).comp (by fun_prop)
        intro r hr
        exact ⟨x.property, hr⟩
      exact hline
    · simpa only using hx
    · intro r hr
      exact D.hasDeriv₂ v x r hxopen hr

end SquareData

/-- Interior-Sobolev data on the normalized collar--band--collar
rectangles.  Only the long-coordinate derivative enters the band estimate. -/
structure RectangleData (G : Multigraph) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (B : RibbonBlueprint G) where
  F : G.Edge → (ℝ × ℝ) → E
  V : G.Edge → (ℝ × ℝ) → E
  F_continuousOn :
    ∀ e, ContinuousOn (F e) closedSquare
  V_integrable :
    ∀ e, Integrable
      (fun p : unitInterval × unitInterval => V e (p.1, p.2))
      SquareEstimate.squareMeasure
  VSq_integrable :
    ∀ e, Integrable
      (fun p : unitInterval × unitInterval =>
        normSq (V e (p.1, p.2)))
      SquareEstimate.squareMeasure
  V_crossSection_integrable :
    ∀ e, ∀ᵐ r : unitInterval,
      Integrable (fun u : unitInterval => V e (r, u))
  VSq_crossSection_integrable :
    ∀ e, ∀ᵐ r : unitInterval,
      Integrable (fun u : unitInterval => normSq (V e (r, u)))
  V_line_integrable :
    ∀ e, ∀ᵐ u : unitInterval,
      Integrable (fun r : unitInterval => V e (r, u))
  VSq_line_integrable :
    ∀ e, ∀ᵐ u : unitInterval,
      Integrable (fun r : unitInterval => normSq (V e (r, u)))
  hasDeriv₁ :
    ∀ (e : G.Edge) (r u : ℝ),
      r ∈ Set.Ioo 0 1 → u ∈ Set.Ioo 0 1 →
      r ≠ 1 / 6 → r ≠ 5 / 6 →
      HasDerivAt (fun x => F e (x, u)) (V e (r, u)) r

namespace RectangleData

/-- The interior derivative hypotheses supply the complete rectangle-band
package, including its exact long-coordinate FTC. -/
noncomputable def toRectangleBandData
    {B : RibbonBlueprint G} (D : RectangleData G E B) :
    RectangleBandAssembly.Data G E B := by
  refine
    { F := fun e p => D.F e (p.1, p.2)
      V := fun e p => D.V e (p.1, p.2)
      F_integrable := ?_
      FSq_integrable := ?_
      F_fibre_integrable := ?_
      FSq_fibre_integrable := ?_
      V_integrable := D.V_integrable
      VSq_integrable := D.VSq_integrable
      V_fibre_integrable := D.V_crossSection_integrable
      VSq_fibre_integrable := D.VSq_crossSection_integrable
      FTC := ?_ }
  · intro e
    exact continuous_integrable_square _
      (continuous_restrict_square (D.F e) (D.F_continuousOn e))
  · intro e
    let hF :=
      continuous_restrict_square (D.F e) (D.F_continuousOn e)
    exact continuous_integrable_square _
      (continuous_normSq_square _ hF)
  · intro e r
    let hF :=
      continuous_restrict_square (D.F e) (D.F_continuousOn e)
    exact continuous_integrable_unit _
      (hF.comp (continuous_const.prodMk continuous_id))
  · intro e r
    let hF :=
      continuous_restrict_square (D.F e) (D.F_continuousOn e)
    exact continuous_integrable_unit _
      (continuous_normSq_unit _
        (hF.comp (continuous_const.prodMk continuous_id)))
  · intro e
    filter_upwards [D.V_line_integrable e,
      ae_mem_openUnitInterval] with u hu huopen
    intro s t
    apply
      CellFTC.sub_eq_integral_orientedRestriction_of_interior_hasDerivAt_except_two
        (fun r => D.F e (r, u))
        (fun r => D.V e (r, u)) s t
        (1 / 6 : ℝ) (5 / 6 : ℝ)
        (by norm_num) (by norm_num) (by norm_num)
    · have hline :
          ContinuousOn
            (D.F e ∘ fun r : ℝ => (r, (u : ℝ)))
            (Set.Icc (0 : ℝ) 1) := by
        apply (D.F_continuousOn e).comp (by fun_prop)
        intro r hr
        exact ⟨hr, u.property⟩
      exact hline
    · simpa only using hu
    · intro r hr hr₁ hr₅
      exact D.hasDeriv₁ e r u hr huopen hr₁ hr₅

end RectangleData
end InteriorCellAssembly
end SdpBounds
