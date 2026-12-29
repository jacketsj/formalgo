import SdpBounds.Proofs.Completion
import SdpBounds.Proofs.GramWitness
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Algebraic normalization after equal-norm completion

This is the remainder of Lemma 7.1 and Section 8 after the completion vectors
have been constructed: take the Hilbert direct sum, normalize the common norm,
and obtain an equal pointwise norm trace-one Gram matrix.
-/

open scoped BigOperators RealInnerProductSpace

namespace SdpBounds
namespace PointwiseNormAlgebra

open Multigraph
open Completion
open FiniteMinimax
open GramWitness

variable {G : Multigraph}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The pointwise Gram witness produced by the equal-norm completion. -/
theorem exists_exact_gram_of_averages
    (m : G.Vertex → E)
    (a : G.EdgeWeight)
    (ha : G.IsFractionalMatching a)
    (hn : 3 ≤ Fintype.card G.Vertex)
    (hcenter : ∑ v, m v = 0)
    (hm : ∀ v, normSq (m v) ≤ 1) :
    ∃ X ∈ GramSet G 1,
      payoff G X a ≤
        (G.weightedEnergy a m +
          3 * ∑ v, (1 - normSq (m v))) /
          Fintype.card G.Vertex := by
  classical
  obtain ⟨z, ρ, hzcenter, hρ, hcommon, hzenergy⟩ :=
    exists_equalNormCompletion m a ha hn hm
  let n : ℝ := Fintype.card G.Vertex
  have hnR : 0 < n := by
    change (0 : ℝ) < Fintype.card G.Vertex
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 3) hn)
  have hρpos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  have hnρ : 0 < n * ρ := mul_pos hnR hρpos
  let c : ℝ := 1 / √(n * ρ)
  have hc : 0 ≤ c := by
    dsimp only [c]
    positivity
  have hc_sq : c ^ 2 = 1 / (n * ρ) := by
    dsimp only [c]
    rw [div_pow, one_pow, Real.sq_sqrt hnρ.le]
  let p : G.Vertex →
      WithLp 2 (E × EuclideanSpace ℝ G.Vertex) :=
    fun v => WithLp.toLp 2 (m v, z v)
  let f : G.Vertex →
      WithLp 2 (E × EuclideanSpace ℝ G.Vertex) :=
    fun v => c • p v
  have hp_norm (v : G.Vertex) :
      normSq (p v) = ρ := by
    rw [normSq, WithLp.prod_norm_sq_eq_of_L2]
    change normSq (m v) + normSq (z v) = ρ
    exact hcommon v
  have hf_norm (v : G.Vertex) :
      normSq (f v) = 1 / n := by
    rw [normSq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc,
      mul_pow]
    change c ^ 2 * normSq (p v) = 1 / n
    rw [hp_norm, hc_sq]
    field_simp
  have hp_center : ∑ v, p v = 0 := by
    have hpair :
        (∑ v, (m v, z v)) =
          (0 : E × EuclideanSpace ℝ G.Vertex) := by
      apply Prod.ext
      · simpa only [Prod.fst_sum, Prod.fst_zero] using hcenter
      · simpa only [Prod.snd_sum, Prod.snd_zero] using hzcenter
    apply WithLp.ofLp_injective 2
    simpa only [WithLp.ofLp_sum, p, WithLp.ofLp_toLp,
      WithLp.ofLp_zero] using hpair
  have hf_center : ∑ v, f v = 0 := by
    simp only [f, ← Finset.smul_sum, hp_center, smul_zero]
  have hf_trace : ∑ v, normSq (f v) = 1 := by
    simp_rw [hf_norm]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change n * (1 / n) = 1
    field_simp
  have hf_cap (v : G.Vertex) :
      normSq (f v) ≤ 1 / Fintype.card G.Vertex := by
    rw [hf_norm]
  refine ⟨gramOf f,
    gramOf_mem_GramSet 1 f hf_center hf_trace hf_cap, ?_⟩
  rw [payoff_gramOf]
  have hp_diff_norm (e : G.Edge) :
      normSq (p (G.source e) - p (G.target e)) =
        normSq (m (G.source e) - m (G.target e)) +
          normSq (z (G.source e) - z (G.target e)) := by
    rw [normSq, WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have hf_diff_norm (e : G.Edge) :
      normSq (f (G.source e) - f (G.target e)) =
        c ^ 2 *
          normSq (p (G.source e) - p (G.target e)) := by
    have hdiff :
        f (G.source e) - f (G.target e) =
          c • (p (G.source e) - p (G.target e)) := by
      dsimp only [f]
      module
    rw [hdiff, normSq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hc, mul_pow]
    change c ^ 2 * normSq (p (G.source e) - p (G.target e)) =
      c ^ 2 * normSq (p (G.source e) - p (G.target e))
    rfl
  unfold Multigraph.weightedEnergy
  simp_rw [hf_diff_norm, hp_diff_norm]
  have hfactor :
      (∑ e, a e *
        (c ^ 2 *
          (normSq (m (G.source e) - m (G.target e)) +
            normSq (z (G.source e) - z (G.target e))))) =
        c ^ 2 * ∑ e, a e *
          (normSq (m (G.source e) - m (G.target e)) +
            normSq (z (G.source e) - z (G.target e))) := by
    calc
      (∑ e, a e *
        (c ^ 2 *
          (normSq (m (G.source e) - m (G.target e)) +
            normSq (z (G.source e) - z (G.target e))))) =
          ∑ e, c ^ 2 * (a e *
            (normSq (m (G.source e) - m (G.target e)) +
              normSq (z (G.source e) - z (G.target e)))) := by
                apply Finset.sum_congr rfl
                intro e _
                ring
      _ = c ^ 2 * ∑ e, a e *
          (normSq (m (G.source e) - m (G.target e)) +
            normSq (z (G.source e) - z (G.target e))) := by
              rw [Finset.mul_sum]
  rw [hfactor]
  have hsplit :
      (∑ e, a e *
        (normSq (m (G.source e) - m (G.target e)) +
          normSq (z (G.source e) - z (G.target e)))) =
        G.weightedEnergy a m + G.weightedEnergy a z := by
    simp only [Multigraph.weightedEnergy]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hsplit, hc_sq]
  have hnum :
      G.weightedEnergy a m + G.weightedEnergy a z ≤
        G.weightedEnergy a m +
          3 * ∑ v, (1 - normSq (m v)) :=
    add_le_add (le_refl _) hzenergy
  calc
    1 / (n * ρ) *
        (G.weightedEnergy a m + G.weightedEnergy a z)
        ≤ 1 / (n * ρ) *
          (G.weightedEnergy a m +
            3 * ∑ v, (1 - normSq (m v))) := by
              exact mul_le_mul_of_nonneg_left hnum (by positivity)
    _ ≤
        (G.weightedEnergy a m +
          3 * ∑ v, (1 - normSq (m v))) / n := by
      have henergy_nonneg : 0 ≤ G.weightedEnergy a m := by
        unfold Multigraph.weightedEnergy
        exact Finset.sum_nonneg fun e _ =>
          mul_nonneg (ha.1 e) (sq_nonneg _)
      have hdef_nonneg :
          0 ≤ ∑ v, (1 - normSq (m v)) :=
        Finset.sum_nonneg fun v _ => by linarith [hm v]
      have hnum_nonneg :
          0 ≤ G.weightedEnergy a m +
            3 * ∑ v, (1 - normSq (m v)) := by positivity
      have hnle : n ≤ n * ρ := by
        nlinarith
      have hcoef : 1 / (n * ρ) ≤ 1 / n :=
        one_div_le_one_div_of_le hnR hnle
      calc
        1 / (n * ρ) *
            (G.weightedEnergy a m +
              3 * ∑ v, (1 - normSq (m v)))
            ≤ 1 / n *
              (G.weightedEnergy a m +
                3 * ∑ v, (1 - normSq (m v))) :=
                  mul_le_mul_of_nonneg_right hcoef hnum_nonneg
        _ =
            (G.weightedEnergy a m +
              3 * ∑ v, (1 - normSq (m v))) / n := by
                ring

end PointwiseNormAlgebra
end SdpBounds
