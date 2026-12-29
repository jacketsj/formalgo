import SdpBounds.Proofs.GramWitness

/-!
# Variance normalization for the unrestricted bound

This file formalizes equations (14)--(16) through the Rayleigh normalization
step in Section 6.  If the total norm deficit is at most half the number of
vertices, the centered averages can be normalized at an energy cost of at most
`2 / |V|`.
-/

open scoped BigOperators RealInnerProductSpace

namespace SdpBounds
namespace UnrestrictedAlgebra

open Multigraph
open FiniteMinimax
open GramWitness

variable {G : Multigraph}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sum_normSq_eq_card_sub_deficit (m : G.Vertex → E) :
    (∑ v, normSq (m v)) =
      Fintype.card G.Vertex - ∑ v, (1 - normSq (m v)) := by
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

/-- Normalize centered averages when their retained variance is at least half
the total square area. -/
theorem exists_normalized_gram
    (m : G.Vertex → E)
    (a : G.EdgeWeight)
    (ha : G.IsFractionalMatching a)
    (hn : 1 ≤ Fintype.card G.Vertex)
    (hcenter : ∑ v, m v = 0)
    (hm : ∀ v, normSq (m v) ≤ 1)
    (hdeficit :
      ∑ v, (1 - normSq (m v)) ≤
        (Fintype.card G.Vertex : ℝ) / 2) :
    ∃ X ∈ GramSet G (Fintype.card G.Vertex),
      payoff G X a ≤
        2 * G.weightedEnergy a m / Fintype.card G.Vertex := by
  classical
  let n : ℝ := Fintype.card G.Vertex
  let S : ℝ := ∑ v, normSq (m v)
  have hnR : 0 < n := by
    change (0 : ℝ) < Fintype.card G.Vertex
    exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hS_formula :
      S = n - ∑ v, (1 - normSq (m v)) := by
    exact sum_normSq_eq_card_sub_deficit m
  have hS : n / 2 ≤ S := by
    rw [hS_formula]
    linarith
  have hSpos : 0 < S := lt_of_lt_of_le (half_pos hnR) hS
  let c : ℝ := 1 / √S
  have hc : 0 ≤ c := by
    dsimp only [c]
    positivity
  have hc_sq : c ^ 2 = 1 / S := by
    dsimp only [c]
    rw [div_pow, one_pow, Real.sq_sqrt hSpos.le]
  let f : G.Vertex → E := fun v => c • m v
  have hfcenter : ∑ v, f v = 0 := by
    simp only [f, ← Finset.smul_sum, hcenter, smul_zero]
  have hfnorm (v : G.Vertex) :
      normSq (f v) = c ^ 2 * normSq (m v) := by
    simp only [f, normSq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hc, mul_pow]
  have hftrace : ∑ v, normSq (f v) = 1 := by
    simp_rw [hfnorm]
    rw [← Finset.mul_sum]
    change c ^ 2 * S = 1
    rw [hc_sq]
    field_simp
  have hfcap (v : G.Vertex) :
      normSq (f v) ≤
        (Fintype.card G.Vertex : ℝ) / Fintype.card G.Vertex := by
    have hsingle : normSq (f v) ≤ 1 :=
      normSq_le_one_of_sum_eq_one f hftrace v
    have hn0 : (Fintype.card G.Vertex : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_zero_of_lt hn)
    rw [div_self hn0]
    exact hsingle
  refine ⟨gramOf f,
    gramOf_mem_GramSet (Fintype.card G.Vertex) f
      hfcenter hftrace hfcap, ?_⟩
  rw [payoff_gramOf]
  have hfdiff (e : G.Edge) :
      normSq (f (G.source e) - f (G.target e)) =
        c ^ 2 * normSq (m (G.source e) - m (G.target e)) := by
    have heq :
        f (G.source e) - f (G.target e) =
          c • (m (G.source e) - m (G.target e)) := by
      dsimp only [f]
      module
    rw [heq]
    simp only [normSq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hc, mul_pow]
  unfold Multigraph.weightedEnergy
  simp_rw [hfdiff]
  have hfactor :
      (∑ e, a e *
        (c ^ 2 * normSq (m (G.source e) - m (G.target e)))) =
        c ^ 2 * ∑ e, a e *
          normSq (m (G.source e) - m (G.target e)) := by
    calc
      _ = ∑ e, c ^ 2 *
          (a e * normSq (m (G.source e) - m (G.target e))) := by
            apply Finset.sum_congr rfl
            intro e _
            ring
      _ = _ := by rw [Finset.mul_sum]
  rw [hfactor, hc_sq]
  have hcoef : 1 / S ≤ 2 / n := by
    exact (div_le_div_iff₀ hSpos hnR).2 (by nlinarith)
  have henergy_nonneg :
      0 ≤ ∑ e, a e *
        normSq (m (G.source e) - m (G.target e)) := by
    apply Finset.sum_nonneg
    intro e _
    exact mul_nonneg (ha.1 e) (sq_nonneg _)
  calc
    1 / S * ∑ e, a e *
        normSq (m (G.source e) - m (G.target e))
        ≤ 2 / n * ∑ e, a e *
          normSq (m (G.source e) - m (G.target e)) :=
            mul_le_mul_of_nonneg_right hcoef henergy_nonneg
    _ = 2 * (∑ e, a e *
          normSq (m (G.source e) - m (G.target e))) / n := by ring

end UnrestrictedAlgebra
end SdpBounds
