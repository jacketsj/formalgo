import SdpBounds.Proofs.WeightedGraph

/-!
# Equal-norm completion

This is the `n ≥ 3` construction in Lemma 7.1 of the PDF.  The two-vertex
case is handled directly in the final SDP proof.
-/

open scoped BigOperators RealInnerProductSpace

namespace SdpBounds
namespace Completion

open Multigraph

variable {G : Multigraph}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equal-norm completion for at least three vertices.  `ρ` is the common
completed squared norm (the paper writes it as `R²`). -/
theorem exists_equalNormCompletion
    (m : G.Vertex → E)
    (a : G.EdgeWeight)
    (ha : G.IsFractionalMatching a)
    (hn : 3 ≤ Fintype.card G.Vertex)
    (hm : ∀ v, normSq (m v) ≤ 1) :
    ∃ (z : G.Vertex → EuclideanSpace ℝ G.Vertex) (ρ : ℝ),
      (∑ v, z v) = 0 ∧
      1 ≤ ρ ∧
      (∀ v, normSq (m v) + normSq (z v) = ρ) ∧
      G.weightedEnergy a z ≤
        3 * ∑ v, (1 - normSq (m v)) := by
  classical
  let n : ℝ := Fintype.card G.Vertex
  let δ : G.Vertex → ℝ := fun v => 1 - normSq (m v)
  let D : ℝ := ∑ v, δ v
  let q : ℝ := n / (n - 2)
  let r : G.Vertex → ℝ := fun v => √(q * δ v)
  let R : EuclideanSpace ℝ G.Vertex :=
    WithLp.toLp 2 r
  let z : G.Vertex → EuclideanSpace ℝ G.Vertex :=
    fun v => EuclideanSpace.single v (r v) - (1 / n) • R
  let ρ : ℝ := 1 + D / (n * (n - 2))
  have hnR : 3 ≤ n := by
    change (3 : ℝ) ≤ Fintype.card G.Vertex
    exact_mod_cast hn
  have hnpos : 0 < n := lt_of_lt_of_le (by norm_num) hnR
  have hn2 : 0 < n - 2 := by linarith
  have hn0 : n ≠ 0 := ne_of_gt hnpos
  have hn20 : n - 2 ≠ 0 := ne_of_gt hn2
  have hδ (v : G.Vertex) : 0 ≤ δ v := by
    dsimp only [δ]
    linarith [hm v]
  have hD : 0 ≤ D := Finset.sum_nonneg fun v _ => hδ v
  have hq : 0 ≤ q := by
    dsimp only [q]
    positivity
  have hr_sq (v : G.Vertex) : (r v) ^ 2 = q * δ v := by
    dsimp only [r]
    exact Real.sq_sqrt (mul_nonneg hq (hδ v))
  have hR_apply (i : G.Vertex) : R i = r i := by
    simp only [R, PiLp.toLp_apply]
  have hz_apply (v i : G.Vertex) :
      z v i = (if i = v then r v else 0) - r i / n := by
    simp only [z, PiLp.sub_apply, PiLp.single_apply, PiLp.smul_apply,
      smul_eq_mul, hR_apply]
    ring
  have hsum_r_sq : (∑ v, (r v) ^ 2) = q * D := by
    simp_rw [hr_sq]
    rw [Finset.mul_sum]
  have hz_norm (v : G.Vertex) :
      normSq (z v) = δ v + D / (n * (n - 2)) := by
    rw [normSq, EuclideanSpace.real_norm_sq_eq]
    simp_rw [hz_apply, sub_sq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hfirst :
        (∑ i : G.Vertex, (if i = v then r v else 0) ^ 2) =
          (r v) ^ 2 := by simp
    have hcross :
        (∑ i : G.Vertex,
          2 * (if i = v then r v else 0) * (r i / n)) =
          2 * (r v) ^ 2 / n := by
      rw [Finset.sum_eq_single v]
      · simp
        ring
      · intro b _ hb
        simp [hb]
      · simp
    have hlast :
        (∑ i : G.Vertex, (r i / n) ^ 2) =
          (∑ i : G.Vertex, (r i) ^ 2) / n ^ 2 := by
      simp_rw [div_pow]
      rw [Finset.sum_div]
    rw [hfirst, hcross, hlast, hsum_r_sq, hr_sq]
    dsimp only [q]
    field_simp
  have hz_sum : (∑ v, z v) = 0 := by
    apply PiLp.ext
    intro i
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply]
    simp_rw [hz_apply]
    rw [Finset.sum_sub_distrib]
    have hite :
        (∑ v : G.Vertex, if i = v then r v else 0) = r i := by simp
    rw [hite]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change r i - n * (r i / n) = 0
    field_simp
    ring
  have hρ : 1 ≤ ρ := by
    dsimp only [ρ]
    have hden : 0 < n * (n - 2) := mul_pos hnpos hn2
    have : 0 ≤ D / (n * (n - 2)) :=
      div_nonneg hD hden.le
    linarith
  have hcommon (v : G.Vertex) :
      normSq (m v) + normSq (z v) = ρ := by
    rw [hz_norm]
    dsimp only [δ, ρ]
    ring
  refine ⟨z, ρ, hz_sum, hρ, hcommon, ?_⟩
  have hz_diff (e : G.Edge) :
      z (G.source e) - z (G.target e) =
        EuclideanSpace.single (G.source e) (r (G.source e)) -
          EuclideanSpace.single (G.target e) (r (G.target e)) := by
    dsimp only [z]
    abel
  have hz_diff_norm (e : G.Edge) :
      normSq (z (G.source e) - z (G.target e)) =
        (r (G.source e)) ^ 2 + (r (G.target e)) ^ 2 := by
    rw [hz_diff, normSq, norm_sub_sq_real]
    have hne := G.loopless e
    simp [EuclideanSpace.inner_single_left, hne, Real.norm_eq_abs]
  have hincident (e : G.Edge) :
      (Finset.univ.filter fun v => G.Incident v e) =
        {G.source e, G.target e} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    simp only [Multigraph.Incident]
    aesop
  have hdegree :
      (∑ v, G.weightedDegree a v * (r v) ^ 2) =
        ∑ e, a e *
          ((r (G.source e)) ^ 2 + (r (G.target e)) ^ 2) := by
    simp only [Multigraph.weightedDegree]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _he
    rw [← Finset.sum_filter, hincident e]
    simp [G.loopless e]
    ring
  rw [Multigraph.weightedEnergy]
  simp_rw [hz_diff_norm]
  rw [← hdegree]
  calc
    (∑ v, G.weightedDegree a v * (r v) ^ 2)
        ≤ ∑ v, 1 * (r v) ^ 2 := by
          apply Finset.sum_le_sum
          intro v _hv
          exact mul_le_mul_of_nonneg_right (ha.2 v) (sq_nonneg _)
    _ = ∑ v, (r v) ^ 2 := by simp
    _ = q * D := hsum_r_sq
    _ ≤ 3 * D := by
      apply mul_le_mul_of_nonneg_right _ hD
      dsimp only [q]
      rw [div_le_iff₀ hn2]
      linarith
    _ = 3 * ∑ v, (1 - normSq (m v)) := by rfl

end Completion
end SdpBounds
