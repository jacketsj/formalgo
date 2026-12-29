import SdpBounds.Proofs.CollarEstimate
import SdpBounds.Proofs.CollarSummation
import SdpBounds.Proofs.UnitRibbonCollars

/-!
# Complete analytic package on the vertex unit squares

This file applies the proved unit-square Poincaré theorem and the concrete
collar geometry to a family of maps, one on every vertex square.  Its
hypotheses are only integrability, the two coordinatewise
fundamental-theorem-of-calculus identities, and the unit-sphere constraint.

It derives all vertex-side fields of
`LocalEnergyAssembly.CellEnergyData`: norm control of averages, the exact
norm deficit, square Poincaré, the local factor-four collar estimate, and
disjoint collar summation.
-/

open scoped BigOperators unitInterval RealInnerProductSpace

namespace SdpBounds
namespace VertexSquareAssembly

open Multigraph MeasureTheory
open UnitRibbonCollars
open LineEstimate

variable {G : Multigraph}
variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Coordinatewise analytic data for the map on every unit vertex square. -/
structure Data (G : Multigraph) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] where
  F : G.Vertex → (unitInterval × unitInterval) → E
  Dx : G.Vertex → (unitInterval × unitInterval) → E
  Dy : G.Vertex → (unitInterval × unitInterval) → E
  F_integrable :
    ∀ v : G.Vertex, Integrable (F v) SquareEstimate.squareMeasure
  unit :
    ∀ v : G.Vertex,
      ∀ᵐ p ∂SquareEstimate.squareMeasure, normSq (F v p) = 1
  Dx_integrable :
    ∀ v : G.Vertex, Integrable (Dx v) SquareEstimate.squareMeasure
  DxSq_integrable :
    ∀ v : G.Vertex, Integrable (fun p => normSq (Dx v p))
      SquareEstimate.squareMeasure
  Dy_integrable :
    ∀ v : G.Vertex, Integrable (Dy v) SquareEstimate.squareMeasure
  DySq_integrable :
    ∀ v : G.Vertex, Integrable (fun p => normSq (Dy v p))
      SquareEstimate.squareMeasure
  Dx_row_integrable :
    ∀ (v : G.Vertex), ∀ᵐ y,
      Integrable (fun r => Dx v (r, y))
  DxSq_row_integrable :
    ∀ (v : G.Vertex), ∀ᵐ y,
      Integrable (fun r => normSq (Dx v (r, y)))
  Dy_col_integrable :
    ∀ (v : G.Vertex), ∀ᵐ x,
      Integrable (fun r => Dy v (x, r))
  DySq_col_integrable :
    ∀ (v : G.Vertex), ∀ᵐ x,
      Integrable (fun r => normSq (Dy v (x, r)))
  FTC₁ :
    ∀ (v : G.Vertex), ∀ᵐ y, ∀ (x s : unitInterval),
      F v (x, y) - F v (s, y) =
        ∫ r, orientedRestriction (fun r => Dx v (r, y)) s x r
  FTC₂ :
    ∀ (v : G.Vertex), ∀ᵐ x, ∀ (y t : unitInterval),
      F v (x, y) - F v (x, t) =
        ∫ r, orientedRestriction (fun r => Dy v (x, r)) t y r

namespace Data

/-- Average on the full probability unit square. -/
noncomputable def average (D : Data G E) (v : G.Vertex) : E :=
  ∫ p, D.F v p ∂SquareEstimate.squareMeasure

/-- Squared deviation from the full-square average. -/
noncomputable def squareVariance (D : Data G E) (v : G.Vertex) : ℝ :=
  ∫ p, normSq (D.average v - D.F v p)
    ∂SquareEstimate.squareMeasure

/-- Coordinate Dirichlet energy on a vertex square. -/
noncomputable def squareEnergy (D : Data G E) (v : G.Vertex) : ℝ :=
  (∫ p, normSq (D.Dx v p) ∂SquareEstimate.squareMeasure) +
    ∫ p, normSq (D.Dy v p) ∂SquareEstimate.squareMeasure

/-- Average on an individual dart collar. -/
noncomputable def collarAverage
    (B : RibbonBlueprint G) (D : Data G E) (d : G.Dart) : E :=
  ⨍ p in unitCollarRegion B d,
    D.F (G.dartVertex d) p ∂SquareEstimate.squareMeasure

/-- Physical variance integral on an individual dart collar. -/
noncomputable def collarVariance
    (B : RibbonBlueprint G) (D : Data G E) (d : G.Dart) : ℝ :=
  ∫ p in unitCollarRegion B d,
    normSq (D.average (G.dartVertex d) -
      D.F (G.dartVertex d) p)
      ∂SquareEstimate.squareMeasure

theorem normSq_average_le_one (D : Data G E) (v : G.Vertex) :
    normSq (D.average v) ≤ 1 :=
  AverageVariance.normSq_integral_le_one
    SquareEstimate.squareMeasure (D.F v)
    (D.F_integrable v) (D.unit v)

theorem deviationSq_integrable (D : Data G E) (v : G.Vertex) :
    Integrable
      (fun p => normSq (D.average v - D.F v p))
      SquareEstimate.squareMeasure := by
  apply SquareEstimate.integrable_normSq_const_sub
    (D.F v) (D.F_integrable v)
  exact AverageVariance.normSq_integrable_of_ae_eq_one
    SquareEstimate.squareMeasure (D.F v) (D.unit v)

/-- The norm deficit is exactly the square variance (with the difference
written in the collar-compatible order). -/
theorem deficit_eq_squareVariance (D : Data G E) (v : G.Vertex) :
    1 - normSq (D.average v) = D.squareVariance v := by
  have hvar :=
    AverageVariance.variance_identity
      SquareEstimate.squareMeasure (D.F v)
      (D.F_integrable v) (D.unit v)
  unfold squareVariance average
  rw [← hvar]
  apply integral_congr_ae
  filter_upwards with p
  exact CollarSummation.normSq_sub_comm _ _

/-- The proved vector-valued unit-square estimate, in the exact form needed
by the cell-energy assembly. -/
theorem squareVariance_le_two_squareEnergy
    (D : Data G E) (v : G.Vertex) :
    D.squareVariance v ≤ 2 * D.squareEnergy v := by
  have hFsq :=
    AverageVariance.normSq_integrable_of_ae_eq_one
      SquareEstimate.squareMeasure (D.F v) (D.unit v)
  have h :=
    SquareEstimate.variance_le_two_gradientEnergy
      (D.F v) (D.Dx v) (D.Dy v)
      (D.F_integrable v) hFsq
      (D.Dx_integrable v) (D.DxSq_integrable v)
      (D.Dy_integrable v) (D.DySq_integrable v)
      (D.Dx_row_integrable v) (D.DxSq_row_integrable v)
      (D.Dy_col_integrable v) (D.DySq_col_integrable v)
      (D.FTC₁ v) (D.FTC₂ v)
  calc
    D.squareVariance v =
        ∫ p, normSq (D.F v p - D.average v)
          ∂SquareEstimate.squareMeasure := by
      unfold squareVariance
      apply integral_congr_ae
      filter_upwards with p
      exact CollarSummation.normSq_sub_comm _ _
    _ ≤ 2 * D.squareEnergy v := h

/-- Exact local factor-four estimate on each concrete collar. -/
theorem collar_local
    (B : RibbonBlueprint G) (D : Data G E) (d : G.Dart) :
    B.width d.1 *
      normSq (D.average (G.dartVertex d) -
        collarAverage B D d) ≤
      4 * collarVariance B D d := by
  have hF :
      IntegrableOn (D.F (G.dartVertex d))
        (unitCollarRegion B d) SquareEstimate.squareMeasure :=
    (D.F_integrable (G.dartVertex d)).integrableOn
  have hdev :
      IntegrableOn
        (fun p => normSq
          (D.average (G.dartVertex d) -
            D.F (G.dartVertex d) p))
        (unitCollarRegion B d) SquareEstimate.squareMeasure :=
    (D.deviationSq_integrable (G.dartVertex d)).integrableOn
  simpa only [collarAverage, collarVariance] using
    CollarEstimate.width_mul_normSq_sub_setAverage_le_four
      SquareEstimate.squareMeasure (unitCollarRegion B d)
      (D.F (G.dartVertex d)) (D.average (G.dartVertex d))
      (B.width d.1) (B.width_pos d.1)
      (squareMeasure_real_unitCollarRegion B d)
      hF hdev

/-- Concrete disjoint collars sum to at most their vertex-square
variance. -/
theorem collars_disjoint
    (B : RibbonBlueprint G) (D : Data G E) (v : G.Vertex) :
    (∑ d : {d : G.Dart // G.dartVertex d = v},
      collarVariance B D d) ≤ D.squareVariance v := by
  have h :=
    CollarEstimate.sum_setIntegral_le_integral
      SquareEstimate.squareMeasure
      (fun d : {d : G.Dart // G.dartVertex d = v} =>
        unitCollarRegion B d)
      (fun p => normSq (D.average v - D.F v p))
      (fun d => measurableSet_unitCollarRegion B d)
      (pairwise_disjoint_unitCollarRegion B v)
      (D.deviationSq_integrable v)
      (fun p => sq_nonneg ‖D.average v - D.F v p‖)
  calc
    (∑ d : {d : G.Dart // G.dartVertex d = v},
      collarVariance B D d) =
        ∑ d : {d : G.Dart // G.dartVertex d = v},
          ∫ p in unitCollarRegion B d,
            normSq (D.average v - D.F v p)
              ∂SquareEstimate.squareMeasure := by
      apply Finset.sum_congr rfl
      intro d _
      unfold collarVariance
      rw [d.property]
    _ ≤ ∫ p, normSq (D.average v - D.F v p)
          ∂SquareEstimate.squareMeasure := h
    _ = D.squareVariance v := rfl

end Data
end VertexSquareAssembly
end SdpBounds
