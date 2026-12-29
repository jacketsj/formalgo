import SdpBounds.Proofs.PointwiseNormAlgebra

/-!
# Universal finite fallback Gram witnesses

The surface argument is only needed to improve constants.  This file supplies
the elementary witnesses used for exceptional cardinalities and for the
large-deficit branch.
-/

open scoped BigOperators RealInnerProductSpace

namespace SdpBounds
namespace FallbackGram

open Multigraph
open GramWitness
open FiniteMinimax
open PointwiseNormAlgebra

/-- On two vertices, the two opposite scalar vectors of squared norm `1 / 2`
give a trace-one, equal pointwise norm Gram matrix.  Looplessness makes every edge
join the two different vectors. -/
theorem exists_two_vertex_gram {G : Multigraph}
    (hn : Fintype.card G.Vertex = 2) :
    ∃ X ∈ GramSet G 1,
      ∀ a, G.IsFractionalMatching a → payoff G X a ≤ 2 := by
  classical
  let e : G.Vertex ≃ Fin 2 := Fintype.equivFinOfCardEq hn
  let q : ℝ := 1 / √2
  let f : G.Vertex → ℝ := fun v => if e v = 0 then q else -q
  have hq : q ^ 2 = 1 / 2 := by
    dsimp [q]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hfcenter : ∑ v, f v = 0 := by
    change ∑ v, (fun i : Fin 2 => if i = 0 then q else -q) (e v) = 0
    calc
      _ = ∑ i : Fin 2, (if i = 0 then q else -q) :=
        e.sum_comp (fun i : Fin 2 => if i = 0 then q else -q)
      _ = 0 := by simp [Fin.sum_univ_two]
  have hfnorm (v : G.Vertex) : normSq (f v) = 1 / 2 := by
    dsimp [f]
    split_ifs <;> simp only [normSq, Real.norm_eq_abs, sq_abs, neg_sq] <;>
      exact hq
  have hftrace : ∑ v, normSq (f v) = 1 := by
    simp_rw [hfnorm]
    rw [Finset.sum_const, Finset.card_univ, hn]
    norm_num
  have hfcap (v : G.Vertex) :
      normSq (f v) ≤ (1 : ℝ) / Fintype.card G.Vertex := by
    rw [hfnorm, hn]
    norm_num
  refine ⟨gramOf f, gramOf_mem_GramSet 1 f hfcenter hftrace hfcap, ?_⟩
  intro a ha
  rw [payoff_gramOf]
  have hfdiff (ed : G.Edge) :
      normSq (f (G.source ed) - f (G.target ed)) = 2 := by
    have hne : e (G.source ed) ≠ e (G.target ed) :=
      e.injective.ne (G.loopless ed)
    by_cases hs : e (G.source ed) = 0
    · have ht : e (G.target ed) ≠ 0 := by
        intro ht
        exact hne (hs.trans ht.symm)
      simp only [f, hs, ht, ↓reduceIte]
      simp only [normSq, Real.norm_eq_abs, sq_abs]
      nlinarith
    · have hs1 : e (G.source ed) = 1 :=
        Fin.eq_one_of_ne_zero _ hs
      have ht : e (G.target ed) = 0 := by
        by_contra ht
        have ht1 : e (G.target ed) = 1 :=
          Fin.eq_one_of_ne_zero _ ht
        exact hne (hs1.trans ht1.symm)
      simp only [f, hs, ht, ↓reduceIte]
      simp only [normSq, Real.norm_eq_abs, sq_abs]
      nlinarith
  unfold Multigraph.weightedEnergy
  simp_rw [hfdiff]
  calc
    ∑ ed, a ed * 2 = 2 * ∑ ed, a ed := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ed _
      ring
    _ ≤ 2 * ((Fintype.card G.Vertex : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left (G.sum_edgeWeight_le_card_div_two ha)
        (by norm_num)
    _ = 2 := by rw [hn]; norm_num

/-- For at least three vertices, apply equal-norm completion to the centered
zero family.  This gives a graph-independent pointwise fallback of value `3`.
-/
theorem exists_pointwise_gram_le_three {G : Multigraph}
    (hn : 3 ≤ Fintype.card G.Vertex)
    (a : G.EdgeWeight) (ha : G.IsFractionalMatching a) :
    ∃ X ∈ GramSet G 1, payoff G X a ≤ 3 := by
  let m : G.Vertex → ℝ := 0
  obtain ⟨X, hX, hpay⟩ :=
    exists_exact_gram_of_averages m a ha hn (by simp [m])
      (by intro v; simp [m, normSq])
  refine ⟨X, hX, hpay.trans_eq ?_⟩
  have hn0 : (Fintype.card G.Vertex : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_zero_of_lt (lt_of_lt_of_le (by omega : 0 < 3) hn))
  simp only [Multigraph.weightedEnergy, m, Pi.zero_apply, sub_self,
    normSq, norm_zero, zero_pow (by omega : 2 ≠ 0), mul_zero,
    Finset.sum_const_zero, zero_add, sub_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp

/-- Minimax turns the preceding pointwise fallback into one Gram matrix that
works for every fractional matching. -/
theorem exists_uniform_gram_le_three {G : Multigraph}
    (hn : 3 ≤ Fintype.card G.Vertex) :
    ∃ X ∈ GramSet G 1,
      ∀ a, G.IsFractionalMatching a → payoff G X a ≤ 3 :=
  exists_uniform_gram G 1 3 fun a ha =>
    exists_pointwise_gram_le_three hn a ha

end FallbackGram
end SdpBounds
