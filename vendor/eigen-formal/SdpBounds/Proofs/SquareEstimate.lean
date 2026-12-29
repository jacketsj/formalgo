import SdpBounds.Proofs.LineEstimate
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The unit-square Poincaré estimate

This file formalizes the smooth core of equation (5).  The hypotheses expose
only the two coordinatewise fundamental-theorem-of-calculus identities and
the corresponding integrability facts.  The proof is exactly Jensen,
horizontal-then-vertical paths, the one-dimensional estimate, and Fubini.
-/

open scoped unitInterval RealInnerProductSpace

namespace SdpBounds
namespace SquareEstimate

open Multigraph MeasureTheory
open AverageVariance LineEstimate

noncomputable abbrev squareMeasure : Measure (unitInterval × unitInterval) :=
  (volume : Measure unitInterval).prod volume

noncomputable instance : IsProbabilityMeasure squareMeasure := inferInstance

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem normSq_add_le_two (x y : E) :
    normSq (x + y) ≤ 2 * (normSq x + normSq y) := by
  have hnorm : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
  have hx : 0 ≤ ‖x‖ := norm_nonneg x
  have hy : 0 ≤ ‖y‖ := norm_nonneg y
  have hxy : 0 ≤ ‖x + y‖ := norm_nonneg _
  unfold normSq
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

theorem integrable_normSq_const_sub
    (F : (unitInterval × unitInterval) → E)
    (hF : Integrable F squareMeasure)
    (hFsq : Integrable (fun p => normSq (F p)) squareMeasure)
    (c : E) :
    Integrable (fun p => normSq (c - F p)) squareMeasure := by
  have hinner :
      Integrable (fun p => inner ℝ c (F p)) squareMeasure :=
    (innerSL ℝ c).integrable_comp hF
  have hmain :
      Integrable
        (fun p => normSq c - 2 * inner ℝ c (F p) +
          normSq (F p)) squareMeasure :=
    ((integrable_const _).sub (hinner.const_mul 2)).add hFsq
  apply hmain.congr
  filter_upwards with p
  simp only [normSq, norm_sub_sq_real]

/-- The complete vector-valued square estimate with constant `P = 2`. -/
theorem variance_le_two_gradientEnergy
    (F Dx Dy : (unitInterval × unitInterval) → E)
    (hF : Integrable F squareMeasure)
    (hFsq : Integrable (fun p => normSq (F p)) squareMeasure)
    (hDx : Integrable Dx squareMeasure)
    (hDxsq : Integrable (fun p => normSq (Dx p)) squareMeasure)
    (hDy : Integrable Dy squareMeasure)
    (hDysq : Integrable (fun p => normSq (Dy p)) squareMeasure)
    (hDx_row : ∀ᵐ y, Integrable (fun r => Dx (r, y)))
    (hDxsq_row : ∀ᵐ y, Integrable (fun r => normSq (Dx (r, y))))
    (hDy_col : ∀ᵐ x, Integrable (fun r => Dy (x, r)))
    (hDysq_col : ∀ᵐ x, Integrable (fun r => normSq (Dy (x, r))))
    (hFTC₁ : ∀ᵐ y, ∀ x s,
      F (x, y) - F (s, y) =
        ∫ r, orientedRestriction (fun r => Dx (r, y)) s x r)
    (hFTC₂ : ∀ᵐ x, ∀ y t,
      F (x, y) - F (x, t) =
        ∫ r, orientedRestriction (fun r => Dy (x, r)) t y r) :
    (∫ p, normSq (F p - ∫ q, F q ∂squareMeasure)
        ∂squareMeasure) ≤
      2 * ((∫ p, normSq (Dx p) ∂squareMeasure) +
        ∫ p, normSq (Dy p) ∂squareMeasure) := by
  let rowEnergy : unitInterval → ℝ :=
    fun y => ∫ r, normSq (Dx (r, y))
  let colEnergy : unitInterval → ℝ :=
    fun x => ∫ r, normSq (Dy (x, r))
  let mean : E := ∫ q, F q ∂squareMeasure
  have hrow : Integrable rowEnergy :=
    hDxsq.integral_prod_right
  have hcol : Integrable colEnergy :=
    hDysq.integral_prod_left
  have hdiffsq (p : unitInterval × unitInterval) :
      Integrable (fun q => normSq (F p - F q)) squareMeasure :=
    integrable_normSq_const_sub F hF hFsq (F p)
  have hvar :
      Integrable (fun p => normSq (F p - mean)) squareMeasure := by
    have hmain :=
      integrable_normSq_const_sub
        (fun p => -F p) hF.neg (by
          simpa only [normSq, norm_neg] using hFsq) (-mean)
    apply hmain.congr
    filter_upwards with p
    congr 1
    abel
  have hgoodY :
      ∀ᵐ y,
        Integrable (fun r => Dx (r, y)) ∧
        Integrable (fun r => normSq (Dx (r, y))) ∧
        ∀ x s,
          F (x, y) - F (s, y) =
            ∫ r, orientedRestriction (fun r => Dx (r, y)) s x r :=
    hDx_row.and (hDxsq_row.and hFTC₁)
  have hgoodX :
      ∀ᵐ x,
        Integrable (fun r => Dy (x, r)) ∧
        Integrable (fun r => normSq (Dy (x, r))) ∧
        ∀ y t,
          F (x, y) - F (x, t) =
            ∫ r, orientedRestriction (fun r => Dy (x, r)) t y r :=
    hDy_col.and (hDysq_col.and hFTC₂)
  have hpair (p q : unitInterval × unitInterval)
      (hp :
        Integrable (fun r => Dx (r, p.2)) ∧
        Integrable (fun r => normSq (Dx (r, p.2))) ∧
        ∀ x s,
          F (x, p.2) - F (s, p.2) =
            ∫ r, orientedRestriction (fun r => Dx (r, p.2)) s x r)
      (hq :
        Integrable (fun r => Dy (q.1, r)) ∧
        Integrable (fun r => normSq (Dy (q.1, r))) ∧
        ∀ y t,
          F (q.1, y) - F (q.1, t) =
            ∫ r, orientedRestriction (fun r => Dy (q.1, r)) t y r) :
      normSq (F p - F q) ≤
        2 * (rowEnergy p.2 + colEnergy q.1) := by
    have hdecomp :
        F p - F q =
          (F p - F (q.1, p.2)) +
          (F (q.1, p.2) - F q) := by
      abel
    rw [hdecomp]
    refine (normSq_add_le_two _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
    · exact normSq_sub_le_integral_normSq
        (fun x => F (x, p.2)) (fun r => Dx (r, p.2))
        q.1 p.1 hp.1 hp.2.1
        (hp.2.2 p.1 q.1)
    · exact normSq_sub_le_integral_normSq
        (fun y => F (q.1, y)) (fun r => Dy (q.1, r))
        q.2 p.2 hq.1 hq.2.1
        (hq.2.2 p.2 q.2)
  have hgoodYprod :
      ∀ᵐ p ∂squareMeasure,
        Integrable (fun r => Dx (r, p.2)) ∧
        Integrable (fun r => normSq (Dx (r, p.2))) ∧
        ∀ x s,
          F (x, p.2) - F (s, p.2) =
            ∫ r, orientedRestriction (fun r => Dx (r, p.2)) s x r :=
    Measure.quasiMeasurePreserving_snd.ae hgoodY
  have hgoodXprod :
      ∀ᵐ q ∂squareMeasure,
        Integrable (fun r => Dy (q.1, r)) ∧
        Integrable (fun r => normSq (Dy (q.1, r))) ∧
        ∀ y t,
          F (q.1, y) - F (q.1, t) =
            ∫ r, orientedRestriction (fun r => Dy (q.1, r)) t y r :=
    Measure.quasiMeasurePreserving_fst.ae hgoodX
  have hpoint :
      ∀ᵐ p ∂squareMeasure,
      normSq (F p - mean) ≤
        2 * (rowEnergy p.2 + ∫ x, colEnergy x) := by
    filter_upwards [hgoodYprod] with p hp
    let H : (unitInterval × unitInterval) → E := fun q => F p - F q
    have hHint : Integrable H squareMeasure :=
      (integrable_const _).sub hF
    have hHsq : Integrable (fun q => normSq (H q)) squareMeasure :=
      hdiffsq p
    have hJ :=
      normSq_integral_le_integral_normSq
        squareMeasure H hHint hHsq
    have hHmean : (∫ q, H q ∂squareMeasure) = F p - mean := by
      rw [show H = fun q => F p - F q by rfl]
      rw [integral_sub (integrable_const _) hF]
      simp only [integral_const, probReal_univ, one_smul, mean]
    rw [hHmean] at hJ
    have hrhs :
        Integrable
          (fun q : unitInterval × unitInterval =>
            2 * (rowEnergy p.2 + colEnergy q.1))
          squareMeasure := by
      exact (integrable_const _).add
        (hcol.comp_fst (volume : Measure unitInterval)) |>.const_mul 2
    have hmono :
        (∫ q, normSq (F p - F q) ∂squareMeasure) ≤
          ∫ q, 2 * (rowEnergy p.2 + colEnergy q.1)
            ∂squareMeasure :=
      integral_mono_ae (hdiffsq p) hrhs
        (hgoodXprod.mono fun q hq => hpair p q hp hq)
    refine hJ.trans (hmono.trans_eq ?_)
    rw [integral_prod _ hrhs]
    simp only [integral_const, probReal_univ, one_smul]
    rw [integral_const_mul]
    rw [integral_add (integrable_const _) hcol]
    simp only [integral_const, probReal_univ, one_smul]
  have hrhsOuter :
      Integrable
        (fun p : unitInterval × unitInterval =>
          2 * (rowEnergy p.2 + ∫ x, colEnergy x))
        squareMeasure := by
    exact ((hrow.comp_snd (volume : Measure unitInterval)).add
      (integrable_const _)).const_mul 2
  have houter :
      (∫ p, normSq (F p - mean) ∂squareMeasure) ≤
        ∫ p, 2 * (rowEnergy p.2 + ∫ x, colEnergy x)
          ∂squareMeasure :=
    integral_mono_ae hvar hrhsOuter hpoint
  change
    (∫ p, normSq (F p - mean) ∂squareMeasure) ≤ _ 
  refine houter.trans_eq ?_
  rw [integral_prod_symm _ hrhsOuter]
  simp only [integral_const, probReal_univ, one_smul]
  rw [integral_const_mul]
  rw [integral_add hrow (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  dsimp only [rowEnergy, colEnergy]
  rw [← integral_prod_symm _ hDxsq, ← integral_prod _ hDysq]

/-- For a unit-sphere-valued map, the square estimate is exactly the
pointwise norm deficit of its square average. -/
theorem one_sub_normSq_mean_le_two_gradientEnergy
    (F Dx Dy : (unitInterval × unitInterval) → E)
    (hF : Integrable F squareMeasure)
    (hFsq : Integrable (fun p => normSq (F p)) squareMeasure)
    (hunit : ∀ᵐ p ∂squareMeasure, normSq (F p) = 1)
    (hDx : Integrable Dx squareMeasure)
    (hDxsq : Integrable (fun p => normSq (Dx p)) squareMeasure)
    (hDy : Integrable Dy squareMeasure)
    (hDysq : Integrable (fun p => normSq (Dy p)) squareMeasure)
    (hDx_row : ∀ᵐ y, Integrable (fun r => Dx (r, y)))
    (hDxsq_row : ∀ᵐ y, Integrable (fun r => normSq (Dx (r, y))))
    (hDy_col : ∀ᵐ x, Integrable (fun r => Dy (x, r)))
    (hDysq_col : ∀ᵐ x, Integrable (fun r => normSq (Dy (x, r))))
    (hFTC₁ : ∀ᵐ y, ∀ x s,
      F (x, y) - F (s, y) =
        ∫ r, orientedRestriction (fun r => Dx (r, y)) s x r)
    (hFTC₂ : ∀ᵐ x, ∀ y t,
      F (x, y) - F (x, t) =
        ∫ r, orientedRestriction (fun r => Dy (x, r)) t y r) :
    1 - normSq (∫ p, F p ∂squareMeasure) ≤
      2 * ((∫ p, normSq (Dx p) ∂squareMeasure) +
        ∫ p, normSq (Dy p) ∂squareMeasure) := by
  rw [← AverageVariance.variance_identity
    squareMeasure F hF hunit]
  exact variance_le_two_gradientEnergy F Dx Dy hF hFsq
    hDx hDxsq hDy hDysq hDx_row hDxsq_row
    hDy_col hDysq_col hFTC₁ hFTC₂

end SquareEstimate
end SdpBounds
