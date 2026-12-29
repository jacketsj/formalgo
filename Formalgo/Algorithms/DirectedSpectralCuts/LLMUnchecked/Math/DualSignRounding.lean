import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.Rounding
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.DualCert
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinorSeparators
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.SpecialClasses

set_option linter.all false

/-!
# Oblivious Random-Sign Dual-Length Rounding Analysis

Pure-mathematics analysis of the oblivious random-sign rounding trial
`g_ξ(v) = ⟨ξ, f(v)⟩ + ‖f(v)‖₂² - ‖f‖_π²` followed by an optimal dual certificate at
uniform vertex capacities `vertexCapacities G π` and threshold sweep, bounded directly
through dual vertex lengths `ℓ` rather than the ball-entropy profile:

1. **`dualSignEdgeFactor` and `rademacher_all_edges_lip_prob`**:
   For a bidirected simple graph `(G, Γ)`, an embedding `f : Fin n → Fin k → ℝ` with
   `max_v ‖f(v)‖₂² ≤ κ` (`1 ≤ κ`), and nonnegative vertex lengths `ℓ` satisfying
   `‖f(u) - f(v)‖₂ ≤ (ℓ(u) + ℓ(v)) / 2` on every edge of `Γ`, the Rademacher tail bound
   and a union bound over all `m` arcs show that with probability at least `1 - 1 / 10000`
   over `ξ : Fin k → Bool`, every arc `e` satisfies
   `|g_ξ(tail e) - g_ξ(head e)| ≤ dualSignEdgeFactor m κ * (ℓ(tail e) + ℓ(head e)) / 2`.
2. **`dualCost_vertexCapacities_le_of_edge_lip` and `dualCost_uniform_le_of_edge_lip`**:
   Any 1D map `g` satisfying the averaged edge-Lipschitz bound with factor `M ≥ 0` has
   the explicit dual certificate `(yV, yE, φ) = (M ℓ, 0, (M / 2) ℓ)` for
   `vertexCapacities G π`, bounding `dualCost` by `M * ∑_v π(v) ℓ(v)` (and `M * (∑_v ℓ(v)) / n`
   under uniform `π`).
3. **`goodDualLen`, `goodDualLen_sweep_cut`, and `round_dualLen_trial_success_prob`**:
   Combining the moment lower bound for `F - Q / (64 κ)` with the edge-Lipschitz union
   bound gives probability at least `1 / 8192` that `goodDualLen` holds; for every such `ξ`
   and every `δ`-near-optimal dual certificate at `vertexCapacities G π`, the threshold
   sweep produces a cut `S` with balance `≥ 1 / (65536 κ)`,
   `directedVertexExpansion G π S ≤ 64 * (dualSignEdgeFactor m κ * L / n) + 64 * δ`, and
   `min(|∂⁺ S|, |∂⁺ Sᶜ|) ≤ 64 * dualSignEdgeFactor m κ * L + 64 * n * δ`.
4. **`round_dualLen_trial_success_of_embedCost` and
   `round_dualLen_trial_success_of_embedCost_pos`**:
   Convenience wrappers extracting dual vertex lengths from an embedding cost bound at
   arbitrary positive vertex costs `cV` via `dualVertexLengths_of_embedCost`.
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

open Formalgo.Algorithms.DirectedSpectralCuts.Word

/-! ## Section 1: Simultaneous Edge-Lipschitz Concentration for `gRad` -/

/-- Edge-Lipschitz amplification factor for the random-sign projection `gRad`:
`√(2 ln(20000 (m + 1))) + 2 √κ`. -/
noncomputable def dualSignEdgeFactor (m : ℕ) (κ : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log (20000 * ((m : ℝ) + 1))) + 2 * Real.sqrt κ

theorem dualSignEdgeFactor_nonneg (m : ℕ) (κ : ℝ) : 0 ≤ dualSignEdgeFactor m κ := by
  unfold dualSignEdgeFactor
  positivity

private theorem abs_vecNormSq_sub_le {k : ℕ} (u v : Fin k → ℝ) :
    |vecNormSq u - vecNormSq v| ≤
      Real.sqrt (vecNormSq (fun j => u j - v j)) *
        (Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v)) := by
  have hdiff : vecNormSq u - vecNormSq v = ∑ j : Fin k, (u j - v j) * (u j + v j) := by
    unfold vecNormSq
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hcs1 : (vecNormSq u - vecNormSq v) ^ 2 ≤
      vecNormSq (fun j => u j - v j) * vecNormSq (fun j => u j + v j) := by
    rw [hdiff]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => u j - v j) (fun j => u j + v j)
  have hcs2 : ∑ j : Fin k, u j * v j ≤ Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    have hrhs_nn : 0 ≤ Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := by positivity
    have hsq2 : (∑ j : Fin k, u j * v j) ^ 2 ≤
        (Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (vecNormSq_nonneg u), Real.sq_sqrt (vecNormSq_nonneg v)]
      exact hsq
    nlinarith
  have hadd_sq : vecNormSq (fun j => u j + v j) ≤
      (Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v)) ^ 2 := by
    have hexp : vecNormSq (fun j => u j + v j) =
        vecNormSq u + vecNormSq v + 2 * ∑ j : Fin k, u j * v j := by
      unfold vecNormSq
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have hsq_rhs : (Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v)) ^ 2 =
        vecNormSq u + vecNormSq v + 2 * (Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v)) := by
      have hu := Real.sq_sqrt (vecNormSq_nonneg u)
      have hv := Real.sq_sqrt (vecNormSq_nonneg v)
      nlinarith
    linarith
  have hprod : (vecNormSq u - vecNormSq v) ^ 2 ≤
      (Real.sqrt (vecNormSq (fun j => u j - v j)) *
        (Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (vecNormSq_nonneg _)]
    exact hcs1.trans (mul_le_mul_of_nonneg_left hadd_sq (vecNormSq_nonneg _))
  have hrhs_nn : 0 ≤ Real.sqrt (vecNormSq (fun j => u j - v j)) *
      (Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v)) := by positivity
  have habs_sq : |vecNormSq u - vecNormSq v| ^ 2 ≤
      (Real.sqrt (vecNormSq (fun j => u j - v j)) *
        (Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v))) ^ 2 := by
    rwa [sq_abs]
  nlinarith [abs_nonneg (vecNormSq u - vecNormSq v)]

private theorem abs_gRad_sub_le {n k : ℕ} (π : ProbMeasure n) (f : Fin n → Fin k → ℝ)
    (ξ : Fin k → Bool) {κ : ℝ} (hlen : ∀ v : Fin n, vecNormSq (f v) ≤ κ) (u v : Fin n) :
    |gRad π f ξ u - gRad π f ξ v| ≤
      |roundRadDot ξ (fun j => f u j - f v j)| + 2 * Real.sqrt κ * Real.sqrt (sqDist f u v) := by
  have hdiff : gRad π f ξ u - gRad π f ξ v =
      roundRadDot ξ (fun j => f u j - f v j) + (vecNormSq (f u) - vecNormSq (f v)) := by
    unfold gRad roundRadDot
    have hsub : (∑ j : Fin k, roundRadSign (ξ j) * f u j) -
        (∑ j : Fin k, roundRadSign (ξ j) * f v j) =
        ∑ j : Fin k, roundRadSign (ξ j) * (f u j - f v j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    linarith
  rw [hdiff]
  have htri := abs_add_le (roundRadDot ξ (fun j => f u j - f v j))
    (vecNormSq (f u) - vecNormSq (f v))
  have hnorm := abs_vecNormSq_sub_le (f u) (f v)
  have hsd : vecNormSq (fun j => f u j - f v j) = sqDist f u v := rfl
  rw [hsd] at hnorm
  have hsu : Real.sqrt (vecNormSq (f u)) ≤ Real.sqrt κ := Real.sqrt_le_sqrt (hlen u)
  have hsv : Real.sqrt (vecNormSq (f v)) ≤ Real.sqrt κ := Real.sqrt_le_sqrt (hlen v)
  have hmul : Real.sqrt (sqDist f u v) *
      (Real.sqrt (vecNormSq (f u)) + Real.sqrt (vecNormSq (f v))) ≤
      2 * Real.sqrt κ * Real.sqrt (sqDist f u v) := by
    have h1 : Real.sqrt (vecNormSq (f u)) + Real.sqrt (vecNormSq (f v)) ≤ 2 * Real.sqrt κ := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (sqDist f u v))
    linarith
  linarith

open Classical in
/-- Simultaneous edge-Lipschitz concentration for the random-sign projection `gRad`:
for a bidirected simple graph `(G, Γ)`, an embedding `f` with `max_v ‖f(v)‖₂² ≤ κ` (`1 ≤ κ`),
and nonnegative vertex lengths `ℓ` with `‖f(u) - f(v)‖₂ ≤ (ℓ(u) + ℓ(v)) / 2` along edges
of `Γ`, the fraction of signs `ξ : Fin k → Bool` for which every arc `e` satisfies
`|g_ξ(tail e) - g_ξ(head e)| ≤ dualSignEdgeFactor m κ * (ℓ(tail e) + ℓ(head e)) / 2`
is at least `1 - 1 / 10000`. -/
theorem rademacher_all_edges_lip_prob {n m k : ℕ}
    {G : Digraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (π : ProbMeasure n) {f : Fin n → Fin k → ℝ} {κ : ℝ} (_hκ : 1 ≤ κ)
    (hlen : ∀ v : Fin n, vecNormSq (f v) ≤ κ)
    {ℓ : Fin n → ℝ} (_hℓ_nn : ∀ v : Fin n, 0 ≤ ℓ v)
    (hℓ_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) :
    let GoodLip := Finset.univ.filter (fun ξ : Fin k → Bool =>
      ∀ e : Fin m,
        |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)| ≤
          dualSignEdgeFactor m κ * (ℓ (G.tail e) + ℓ (G.head e)) / 2)
    (1 - 1 / 10000 : ℝ) ≤ (GoodLip.card : ℝ) / (2 : ℝ) ^ k := by
  intro GoodLip
  let A : ℝ := 20000 * ((m : ℝ) + 1)
  have hA_gt1 : 1 < A := by
    dsimp only [A]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hlog_pos : 0 < Real.log A := Real.log_pos hA_gt1
  let t : ℝ := Real.sqrt (2 * Real.log A)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht_sq : t ^ 2 = 2 * Real.log A := Real.sq_sqrt (by linarith)
  have hexp_eq : 2 * Real.exp (-(t ^ 2) / 2) = 1 / (10000 * ((m : ℝ) + 1)) := by
    rw [ht_sq, show -(2 * Real.log A) / 2 = -Real.log A by ring,
      Real.exp_neg, Real.exp_log (by linarith : 0 < A)]
    dsimp only [A]
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    field_simp [ne_of_gt hm_pos]
    norm_num
  let indBad : Fin m → (Fin k → Bool) → ℝ := fun e ξ =>
    if t * Real.sqrt (vecNormSq (fun j => f (G.tail e) j - f (G.head e) j)) <
        |roundRadDot ξ (fun j => f (G.tail e) j - f (G.head e) j)| then 1 else 0
  have hpoint : ∀ ξ : Fin k → Bool,
      (1 : ℝ) - (if ξ ∈ GoodLip then (1 : ℝ) else 0) ≤ ∑ e : Fin m, indBad e ξ := by
    intro ξ
    by_cases hgood : ξ ∈ GoodLip
    · rw [if_pos hgood, sub_self]
      exact Finset.sum_nonneg (fun e _ => by dsimp only [indBad]; split_ifs <;> norm_num)
    · rw [if_neg hgood, sub_zero]
      have hbad : ∃ e : Fin m,
          t * Real.sqrt (vecNormSq (fun j => f (G.tail e) j - f (G.head e) j)) <
            |roundRadDot ξ (fun j => f (G.tail e) j - f (G.head e) j)| := by
        by_contra hall
        push Not at hall
        apply hgood
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, fun e => ?_⟩
        have h1 := abs_gRad_sub_le π f ξ hlen (G.tail e) (G.head e)
        have h2 := hall e
        have hsd : vecNormSq (fun j => f (G.tail e) j - f (G.head e) j) =
            sqDist f (G.tail e) (G.head e) := rfl
        rw [hsd] at h2
        have h3 : |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)| ≤
            dualSignEdgeFactor m κ * Real.sqrt (sqDist f (G.tail e) (G.head e)) := by
          unfold dualSignEdgeFactor
          dsimp only [t, A] at h2
          linarith
        have h4 := hℓ_lip (G.tail e) (G.head e) (hbi.adj_of_arc e)
        have h5 := mul_le_mul_of_nonneg_left h4 (dualSignEdgeFactor_nonneg m κ)
        linarith
      obtain ⟨e0, he0⟩ := hbad
      have h1 : (1 : ℝ) = indBad e0 ξ := by
        dsimp only [indBad]
        rw [if_pos he0]
      rw [h1]
      exact Finset.single_le_sum (f := fun e => indBad e ξ)
        (fun e _ => by dsimp only [indBad]; split_ifs <;> norm_num)
        (Finset.mem_univ e0)
  have hexp_good : roundRadExpect k (fun ξ => if ξ ∈ GoodLip then (1 : ℝ) else 0) =
      (GoodLip.card : ℝ) / (2 : ℝ) ^ k := by
    unfold roundRadExpect
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hexp_sum : roundRadExpect k (fun ξ => ∑ e : Fin m, indBad e ξ) =
      ∑ e : Fin m, roundRadExpect k (indBad e) := by
    unfold roundRadExpect
    rw [Finset.sum_comm, Finset.sum_div]
  have htail_sum : ∑ e : Fin m, roundRadExpect k (indBad e) ≤ 1 / 10000 := by
    have hle_each : ∑ e : Fin m, roundRadExpect k (indBad e) ≤
        ∑ _e : Fin m, (2 * Real.exp (-(t ^ 2) / 2)) :=
      Finset.sum_le_sum (fun e _ =>
        rademacher_tail (fun j => f (G.tail e) j - f (G.head e) j) ht_pos)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hexp_eq] at hle_each
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hfrac : (m : ℝ) * (1 / (10000 * ((m : ℝ) + 1))) ≤ 1 / 10000 := by
      rw [show (m : ℝ) * (1 / (10000 * ((m : ℝ) + 1))) =
          (m : ℝ) / (10000 * ((m : ℝ) + 1)) by ring,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact hle_each.trans hfrac
  have hmono := radExpect_mono hpoint
  rw [radExpect_sub, roundRadExpect_const, hexp_good, hexp_sum] at hmono
  linarith

/-! ## Section 2: Dual Certificate Bound from Averaged Edge-Lipschitz Lengths -/

/-- Explicit dual certificate `(yV, yE, φ) = (M ℓ, 0, (M / 2) ℓ)` for
`vertexCapacities G π` whenever `|g(tail e) - g(head e)| ≤ M (ℓ(tail e) + ℓ(head e)) / 2`. -/
theorem isDualCert_vertexCapacities_of_edge_lip {n m : ℕ} (G : Digraph n m)
    (π : ProbMeasure n) (g ℓ : Fin n → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hℓ_nn : ∀ v : Fin n, 0 ≤ ℓ v)
    (hlip : ∀ e : Fin m,
      |g (G.tail e) - g (G.head e)| ≤ M * (ℓ (G.tail e) + ℓ (G.head e)) / 2) :
    IsDualCert G (vertexCapacities G π) (fun e => |g (G.tail e) - g (G.head e)|)
      (fun v => M * ℓ v) 0 (fun v => (M / 2) * ℓ v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v; exact mul_nonneg hM (hℓ_nn v)
  · intro _; exact le_rfl
  · intro v hv; simp [vertexCapacities] at hv
  · intro _ _; rfl
  · intro e
    have hcov := hlip e
    simp only [Pi.zero_apply, add_zero]
    linarith

/-- Optimal dual certificate cost at `vertexCapacities G π` is bounded by `M * ∑ π(v) ℓ(v)`
whenever `|g(tail e) - g(head e)| ≤ M (ℓ(tail e) + ℓ(head e)) / 2`. -/
theorem dualCost_vertexCapacities_le_of_edge_lip {n m : ℕ} (G : Digraph n m)
    (π : ProbMeasure n) (g ℓ : Fin n → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hℓ_nn : ∀ v : Fin n, 0 ≤ ℓ v)
    (hlip : ∀ e : Fin m,
      |g (G.tail e) - g (G.head e)| ≤ M * (ℓ (G.tail e) + ℓ (G.head e)) / 2) :
    dualCost G (vertexCapacities G π) (fun e => |g (G.tail e) - g (G.head e)|) ≤
      M * ∑ v : Fin n, π v * ℓ v := by
  have hcert := isDualCert_vertexCapacities_of_edge_lip G π g ℓ hM hℓ_nn hlip
  have hobj : dualObj G (vertexCapacities G π) (fun v => M * ℓ v) 0 =
      M * ∑ v : Fin n, π v * ℓ v := by
    unfold dualObj vertexCapacities
    simp only [Cap.toReal_some, Cap.toReal_none, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => by ring)
  unfold dualCost
  exact (csInf_le (dualCert_set_bddBelow G (vertexCapacities G π) _)
    ⟨fun v => M * ℓ v, 0, fun v => (M / 2) * ℓ v, hcert, rfl⟩).trans_eq hobj

/-- Uniform-measure specialization of `dualCost_vertexCapacities_le_of_edge_lip`:
`dualCost G (vertexCapacities G π) |Δg| ≤ M * (∑_v ℓ(v)) / n`. -/
theorem dualCost_uniform_le_of_edge_lip {n m : ℕ} (G : Digraph n m)
    {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ))
    (g ℓ : Fin n → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hℓ_nn : ∀ v : Fin n, 0 ≤ ℓ v)
    (hlip : ∀ e : Fin m,
      |g (G.tail e) - g (G.head e)| ≤ M * (ℓ (G.tail e) + ℓ (G.head e)) / 2) :
    dualCost G (vertexCapacities G π) (fun e => |g (G.tail e) - g (G.head e)|) ≤
      M * (∑ v : Fin n, ℓ v) / (n : ℝ) := by
  have h := dualCost_vertexCapacities_le_of_edge_lip G π g ℓ hM hℓ_nn hlip
  have heq : M * ∑ v : Fin n, π v * ℓ v = M * (∑ v : Fin n, ℓ v) / (n : ℝ) := by
    have hsum : ∑ v : Fin n, π v * ℓ v = (∑ v : Fin n, ℓ v) / (n : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun v _ => by rw [hπ v]; ring)
    rw [hsum]
    ring
  exact h.trans_eq heq

/-! ## Section 3: Good Dual-Length Rounding Event and Constant Success Probability -/

/-- Good random-sign event for dual-length rounding of `f` on `G` with uniform vertex
capacities: `F(ξ) - Q(ξ) / (64 κ) > 1 / 16` and the optimal dual certificate cost of
`g_ξ` at `vertexCapacities G π` is at most `dualSignEdgeFactor m κ * L / n`. -/
def goodDualLen {n m k : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (f : Fin n → Fin k → ℝ) (κ L : ℝ) (ξ : Fin k → Bool) : Prop :=
  (1 / 16 : ℝ) <
    (∑ v : Fin n, π v * |gRad π f ξ v|) -
      (∑ v : Fin n, π v * (gRad π f ξ v) ^ 2) / (64 * κ) ∧
  dualCost G (vertexCapacities G π)
    (fun e => |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)|) ≤
    dualSignEdgeFactor m κ * L / (n : ℝ)

theorem goodDualLen_mono {n m k : ℕ} {G : Digraph n m} {π : ProbMeasure n}
    {f : Fin n → Fin k → ℝ} {κ L₁ L₂ : ℝ} {ξ : Fin k → Bool}
    (hL : L₁ ≤ L₂) (h : goodDualLen G π f κ L₁ ξ) :
    goodDualLen G π f κ L₂ ξ := by
  refine ⟨h.1, h.2.trans ?_⟩
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hL (dualSignEdgeFactor_nonneg m κ)) (Nat.cast_nonneg n)

private theorem paley_zygmund_lower {k : ℕ} (F Z : (Fin k → Bool) → ℝ)
    (hZ_le_F : ∀ ξ, Z ξ ≤ F ξ)
    (hEZ : (1 / 8 : ℝ) ≤ roundRadExpect k Z)
    (hEF2 : roundRadExpect k (fun ξ => (F ξ) ^ 2) ≤ 16) :
    let E_ev := Finset.univ.filter (fun ξ : Fin k → Bool => (1 / 16 : ℝ) < Z ξ)
    (1 / 4096 : ℝ) ≤ (E_ev.card : ℝ) / (2 : ℝ) ^ k := by
  classical
  intro E_ev
  have hZ_le_ind : ∀ ξ : Fin k → Bool, Z ξ ≤ (1 / 16 : ℝ) + if ξ ∈ E_ev then F ξ else 0 := by
    intro ξ
    by_cases hmem : ξ ∈ E_ev
    · rw [if_pos hmem]
      linarith [hZ_le_F ξ]
    · rw [if_neg hmem, add_zero]
      have hnot : ¬ ((1 / 16 : ℝ) < Z ξ) := fun hgt =>
        hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, hgt⟩)
      linarith
  have h116 : (1 / 16 : ℝ) ≤ roundRadExpect k (fun ξ => if ξ ∈ E_ev then F ξ else 0) := by
    have h1 := hEZ.trans (radExpect_mono hZ_le_ind)
    rw [roundRadExpect_add, roundRadExpect_const] at h1
    linarith
  have hcs_ev : (roundRadExpect k (fun ξ => if ξ ∈ E_ev then F ξ else 0)) ^ 2 ≤
      roundRadExpect k (fun ξ => (F ξ) ^ 2) * ((E_ev.card : ℝ) / (2 : ℝ) ^ k) := by
    unfold roundRadExpect
    rw [div_pow, div_mul_div_comm, ← pow_two]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : ∑ ξ : Fin k → Bool, (if ξ ∈ E_ev then F ξ else 0) =
        ∑ ξ : Fin k → Bool, F ξ * (if ξ ∈ E_ev then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl (fun ξ _ => by split_ifs <;> ring)
    rw [h1]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ F
      (fun ξ : Fin k → Bool => if ξ ∈ E_ev then (1 : ℝ) else 0)
    have hcard : ∑ ξ : Fin k → Bool, (if ξ ∈ E_ev then (1 : ℝ) else 0) ^ 2 = (E_ev.card : ℝ) := by
      have hsq : ∀ ξ : Fin k → Bool, (if ξ ∈ E_ev then (1 : ℝ) else 0) ^ 2 =
          if ξ ∈ E_ev then 1 else 0 := fun ξ => by split_ifs <;> ring
      simp_rw [hsq, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    rwa [hcard] at h2
  have hsq : (1 / 16 : ℝ) ^ 2 ≤ (roundRadExpect k (fun ξ => if ξ ∈ E_ev then F ξ else 0)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h116 2
  have hnn : 0 ≤ (E_ev.card : ℝ) / (2 : ℝ) ^ k :=
    div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hm := mul_le_mul_of_nonneg_right hEF2 hnn
  linarith

/-- For any sign vector `ξ` satisfying `goodDualLen G π f κ L ξ` and any dual certificate
`(yV, yE, φ)` for `gRad π f ξ` at uniform vertex capacities `vertexCapacities G π` with
`dualObj ≤ dualCost + δ`, the threshold sweep produces a prefix cut `S` of `φ ± gRad π f ξ`
with balance `≥ 1 / (65536 κ)`,
`directedVertexExpansion G π S ≤ 64 * (dualSignEdgeFactor m κ * L / n) + 64 * δ`, and
`min(|∂⁺ S|, |∂⁺ Sᶜ|) ≤ 64 * dualSignEdgeFactor m κ * L + 64 * n * δ`. -/
theorem goodDualLen_sweep_cut {n m k : ℕ} (G : Digraph n m)
    {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ))
    {f : Fin n → Fin k → ℝ} {κ L δ : ℝ} (hκ : 1 ≤ κ) (hcent : IsCentred π f)
    {ξ : Fin k → Bool} (hgood : goodDualLen G π f κ L ξ)
    {yV : Fin n → ℝ} {yE : Fin m → ℝ} {φ : Fin n → ℝ}
    (hcert : IsDualCert G (vertexCapacities G π)
      (fun e => |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)|) yV yE φ)
    (hcost : dualObj G (vertexCapacities G π) yV yE ≤
      dualCost G (vertexCapacities G π)
        (fun e => |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)|) + δ) :
    ∃ (sgn : Bool) (t : ℝ),
      let S := Finset.univ.filter
        (fun v => (if sgn then φ v + gRad π f ξ v else φ v - gRad π f ξ v) ≤ t)
      1 / (65536 * κ) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        64 * (dualSignEdgeFactor m κ * L / (n : ℝ)) + 64 * δ ∧
      min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
        64 * dualSignEdgeFactor m κ * L + 64 * (n : ℝ) * δ := by
  let F : ℝ := ∑ v : Fin n, π v * |gRad π f ξ v|
  let Q : ℝ := ∑ v : Fin n, π v * (gRad π f ξ v) ^ 2
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg (fun v _ =>
    mul_nonneg (le_of_lt (π.pos v)) (sq_nonneg _))
  have hFQ : (1 / 16 : ℝ) < F - Q / (64 * κ) := hgood.1
  have hF_gt : (1 / 16 : ℝ) < F := by
    have h1 : 0 ≤ Q / (64 * κ) := div_nonneg hQ_nn (by positivity)
    linarith
  have hF_pos : 0 < F := by linarith
  have hQ_lt : Q < 64 * κ * F := by
    have h1 : Q / (64 * κ) < F := by linarith
    have h2 := (div_lt_iff₀ (by positivity : 0 < 64 * κ)).mp h1
    linarith
  have hQ_pos : 0 < Q := by
    have hcs : F ^ 2 ≤ Q := by
      have h1 : F = ∑ v : Fin n, Real.sqrt (π v) * (Real.sqrt (π v) * |gRad π f ξ v|) :=
        Finset.sum_congr rfl (fun v _ => by
          rw [← mul_assoc, Real.mul_self_sqrt (le_of_lt (π.pos v))])
      rw [h1]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun v : Fin n => Real.sqrt (π v))
        (fun v : Fin n => Real.sqrt (π v) * |gRad π f ξ v|)
      have hL : ∑ v : Fin n, Real.sqrt (π v) ^ 2 = 1 := by
        rw [Finset.sum_congr rfl (fun v _ => Real.sq_sqrt (le_of_lt (π.pos v)))]
        exact π.sum_eq_one
      have hR : ∑ v : Fin n, (Real.sqrt (π v) * |gRad π f ξ v|) ^ 2 = Q :=
        Finset.sum_congr rfl (fun v _ => by
          rw [mul_pow, Real.sq_sqrt (le_of_lt (π.pos v)), sq_abs])
      rw [hL, one_mul, hR] at h2
      exact h2
    nlinarith
  obtain ⟨sgn, t, hbal, _, hexp⟩ :=
    threshold_cut_exists G π (vertexCapacities G π) (gRad_centred π hcent ξ) hF_pos hcert
  let S := Finset.univ.filter
    (fun v => (if sgn then φ v + gRad π f ξ v else φ v - gRad π f ξ v) ≤ t)
  change F ^ 2 / (64 * Q) ≤ min (π.measure S) (π.measure Sᶜ) at hbal
  change expansion G π (vertexCapacities G π) S ≤
    4 * dualObj G (vertexCapacities G π) yV yE / F at hexp
  rw [expansion_vertexCapacities] at hexp
  have hbal_le : 1 / (65536 * κ) ≤ min (π.measure S) (π.measure Sᶜ) := by
    have h1 : 1 / (65536 * κ) ≤ F ^ 2 / (64 * Q) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hstep1 : 64 * Q < 64 * (64 * κ * F) := by linarith
      have hstep2 : 64 * (64 * κ * F) ≤ F ^ 2 * (65536 * κ) := by nlinarith
      linarith
    exact h1.trans hbal
  have hobj_nn : 0 ≤ dualObj G (vertexCapacities G π) yV yE :=
    dualObj_nonneg G (vertexCapacities G π) hcert
  have hdiv_le : 4 * dualObj G (vertexCapacities G π) yV yE / F ≤
      64 * dualObj G (vertexCapacities G π) yV yE := by
    rw [div_le_iff₀ hF_pos]
    nlinarith
  have hobj_le : dualObj G (vertexCapacities G π) yV yE ≤
      dualSignEdgeFactor m κ * L / (n : ℝ) + δ := by
    linarith [hcost, hgood.2]
  have hexp_le : directedVertexExpansion G π S ≤
      64 * (dualSignEdgeFactor m κ * L / (n : ℝ)) + 64 * δ := by
    linarith
  have hbal_pos : 0 < min (π.measure S) (π.measure Sᶜ) :=
    lt_of_lt_of_le (by positivity) hbal_le
  have hcard_le : min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
      64 * dualSignEdgeFactor m κ * L + 64 * (n : ℝ) * δ := by
    have h1 := min_outBoundary_card_le_of_directedVertexExpansion hπ S hexp_le hbal_pos
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast π.pos_n)
    have h2 : (n : ℝ) * (64 * (dualSignEdgeFactor m κ * L / (n : ℝ)) + 64 * δ) =
        64 * dualSignEdgeFactor m κ * L + 64 * (n : ℝ) * δ := by
      field_simp [hn_ne]
    exact h1.trans_eq h2
  exact ⟨sgn, t, hbal_le, hexp_le, hcard_le⟩

open Classical in
/-- **Oblivious Random-Sign Dual-Length Trial Success Probability**:
for a bidirected simple graph `(G, Γ)`, uniform measure `π`, a centred embedding `f` with
`3/4 ≤ ‖f‖_π² ≤ 5/4` and `max_v ‖f(v)‖₂² ≤ κ` (`1 ≤ κ`), and nonnegative vertex lengths `ℓ`
with `‖f(u) - f(v)‖₂ ≤ (ℓ(u) + ℓ(v)) / 2` along edges of `Γ` and `L = ∑_v ℓ(v)`:
1. The fraction of sign vectors `ξ : Fin k → Bool` satisfying `goodDualLen G π f κ L ξ` is
   at least `1 / 8192`.
2. For every `ξ` satisfying `goodDualLen G π f κ L ξ` and every dual certificate `(yV, yE, φ)`
   at `vertexCapacities G π` with `dualObj ≤ dualCost + δ`, the threshold sweep produces a
   prefix cut `S` with balance `≥ 1 / (65536 κ)`,
   `directedVertexExpansion G π S ≤ 64 * (dualSignEdgeFactor m κ * L / n) + 64 * δ`, and
   `min(|∂⁺ S|, |∂⁺ Sᶜ|) ≤ 64 * dualSignEdgeFactor m κ * L + 64 * n * δ`. -/
theorem round_dualLen_trial_success_prob {n m k : ℕ}
    {G : Digraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ))
    {f : Fin n → Fin k → ℝ} {κ : ℝ} (hκ : 1 ≤ κ) (hcent : IsCentred π f)
    (hnorm_lo : 3 / 4 ≤ normSq π f) (hnorm_hi : normSq π f ≤ 5 / 4)
    (hlen : ∀ v : Fin n, vecNormSq (f v) ≤ κ)
    {ℓ : Fin n → ℝ} (hℓ_nn : ∀ v : Fin n, 0 ≤ ℓ v)
    (hℓ_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) :
    let L : ℝ := ∑ v : Fin n, ℓ v
    let Good := Finset.univ.filter (goodDualLen G π f κ L)
    (1 / 8192 : ℝ) ≤ (Good.card : ℝ) / (2 : ℝ) ^ k ∧
    ∀ (ξ : Fin k → Bool), goodDualLen G π f κ L ξ →
      ∀ (yV : Fin n → ℝ) (yE : Fin m → ℝ) (φ : Fin n → ℝ) (δ : ℝ),
        IsDualCert G (vertexCapacities G π)
          (fun e => |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)|) yV yE φ →
        dualObj G (vertexCapacities G π) yV yE ≤
          dualCost G (vertexCapacities G π)
            (fun e => |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)|) + δ →
        ∃ (sgn : Bool) (t : ℝ),
          let S := Finset.univ.filter
            (fun v => (if sgn then φ v + gRad π f ξ v else φ v - gRad π f ξ v) ≤ t)
          1 / (65536 * κ) ≤ min (π.measure S) (π.measure Sᶜ) ∧
          directedVertexExpansion G π S ≤
            64 * (dualSignEdgeFactor m κ * L / (n : ℝ)) + 64 * δ ∧
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
            64 * dualSignEdgeFactor m κ * L + 64 * (n : ℝ) * δ := by
  intro L Good
  refine ⟨?_, fun ξ hgood yV yE φ δ hcert hcost =>
    goodDualLen_sweep_cut G hπ hκ hcent hgood hcert hcost⟩
  let F : (Fin k → Bool) → ℝ := fun ξ => ∑ v : Fin n, π v * |gRad π f ξ v|
  let Q : (Fin k → Bool) → ℝ := fun ξ => ∑ v : Fin n, π v * (gRad π f ξ v) ^ 2
  let Z : (Fin k → Bool) → ℝ := fun ξ => F ξ - Q ξ / (64 * κ)
  obtain ⟨hEF, hEF2, hEQ⟩ := projected_moments π hκ hnorm_lo hnorm_hi hlen
  have hEZ : (1 / 8 : ℝ) ≤ roundRadExpect k Z := by
    dsimp only [Z]
    rw [radExpect_sub]
    have hQ_term : roundRadExpect k (fun ξ => Q ξ / (64 * κ)) ≤ 1 / 32 := by
      rw [show (fun ξ => Q ξ / (64 * κ)) = (fun ξ => (1 / (64 * κ)) * Q ξ) by funext ξ; ring,
        roundRadExpect_mul_const]
      have h1 : (1 / (64 * κ)) * roundRadExpect k Q ≤ (1 / (64 * κ)) * (2 * κ) :=
        mul_le_mul_of_nonneg_left hEQ (by positivity)
      have h2 : (1 / (64 * κ)) * (2 * κ) = 1 / 32 := by
        have hne : κ ≠ 0 := by linarith
        field_simp [hne]
        ring
      linarith
    linarith
  have hZ_le_F : ∀ ξ : Fin k → Bool, Z ξ ≤ F ξ := fun ξ => by
    dsimp only [Z]
    have h1 : 0 ≤ Q ξ / (64 * κ) :=
      div_nonneg (Finset.sum_nonneg (fun v _ => mul_nonneg (le_of_lt (π.pos v)) (sq_nonneg _)))
        (by positivity)
    linarith
  let E1 := Finset.univ.filter (fun ξ : Fin k → Bool => (1 / 16 : ℝ) < Z ξ)
  let E2 := Finset.univ.filter (fun ξ : Fin k → Bool =>
    ∀ e : Fin m,
      |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)| ≤
        dualSignEdgeFactor m κ * (ℓ (G.tail e) + ℓ (G.head e)) / 2)
  have hE1 : (1 / 4096 : ℝ) ≤ (E1.card : ℝ) / (2 : ℝ) ^ k :=
    paley_zygmund_lower F Z hZ_le_F hEZ hEF2
  have hE2 : (1 - 1 / 10000 : ℝ) ≤ (E2.card : ℝ) / (2 : ℝ) ^ k :=
    rademacher_all_edges_lip_prob hbi π hκ hlen hℓ_nn hℓ_lip
  have hsub : E1 ∩ E2 ⊆ Good := by
    intro ξ hξ
    rcases Finset.mem_inter.mp hξ with ⟨h1, h2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, (Finset.mem_filter.mp h1).2, ?_⟩
    exact dualCost_uniform_le_of_edge_lip G hπ (gRad π f ξ) ℓ
      (dualSignEdgeFactor_nonneg m κ) hℓ_nn (Finset.mem_filter.mp h2).2
  have hunion_le : (E1 ∪ E2).card ≤ 2 ^ k := by
    have h1 : (E1 ∪ E2).card ≤ (Finset.univ : Finset (Fin k → Bool)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    simpa [Fintype.card_pi, Fintype.card_bool] using h1
  have hinc : (E1 ∩ E2).card + (E1 ∪ E2).card = E1.card + E2.card := by
    rw [add_comm]
    exact Finset.card_union_add_card_inter E1 E2
  have hinter_card : (E1.card : ℝ) + (E2.card : ℝ) - (2 : ℝ) ^ k ≤ ((E1 ∩ E2).card : ℝ) := by
    have hunion_r : ((E1 ∪ E2).card : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hunion_le
    have hinc_r : ((E1 ∩ E2).card : ℝ) + ((E1 ∪ E2).card : ℝ) =
        (E1.card : ℝ) + (E2.card : ℝ) := by exact_mod_cast hinc
    linarith
  have hgood_card : ((E1 ∩ E2).card : ℝ) ≤ (Good.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hdiv : ((E1.card : ℝ) + (E2.card : ℝ) - (2 : ℝ) ^ k) / (2 : ℝ) ^ k ≤
      (Good.card : ℝ) / (2 : ℝ) ^ k :=
    div_le_div_of_nonneg_right (hinter_card.trans hgood_card) (by positivity)
  have hsplit : ((E1.card : ℝ) + (E2.card : ℝ) - (2 : ℝ) ^ k) / (2 : ℝ) ^ k =
      (E1.card : ℝ) / (2 : ℝ) ^ k + (E2.card : ℝ) / (2 : ℝ) ^ k - 1 := by
    have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hpow]
  linarith

/-! ## Section 4: Convenience Wrappers from Vertex-Cost Embedding Bounds -/

open Classical in
/-- Convenience wrapper connecting any vertex-cost embedding bound
`embedCost G (vertexCostCapacities G cV hcV) (normalizeEmbed π f) ≤ B` (with slack
`0 < ξ_slack`) directly to the `≥ 1 / 8192` random-sign rounding success probability and
dual-certificate sweep cut guarantees. -/
theorem round_dualLen_trial_success_of_embedCost {n m k : ℕ}
    {G : Digraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ))
    {cV : Fin n → ℝ} (hcV : ∀ v : Fin n, 0 < cV v)
    {f : Fin n → Fin k → ℝ} {κ B ξ_slack : ℝ}
    (hκ : 1 ≤ κ) (hcent : IsCentred π f) (hpos : 0 < normSq π f)
    (hlen : ∀ v : Fin n, vecNormSq (f v) / normSq π f ≤ κ)
    (hB : embedCost G (vertexCostCapacities G cV hcV) (normalizeEmbed π f) ≤ B)
    (hξ : 0 < ξ_slack) :
    let fNorm := normalizeEmbed π f
    let L_ub := Real.sqrt (2 * (B + ξ_slack)) * Real.sqrt (∑ v : Fin n, 1 / cV v)
    let Good := Finset.univ.filter (goodDualLen G π fNorm κ L_ub)
    (1 / 8192 : ℝ) ≤ (Good.card : ℝ) / (2 : ℝ) ^ k ∧
    ∀ (ξ : Fin k → Bool), goodDualLen G π fNorm κ L_ub ξ →
      ∀ (yV : Fin n → ℝ) (yE : Fin m → ℝ) (φ : Fin n → ℝ) (δ : ℝ),
        IsDualCert G (vertexCapacities G π)
          (fun e => |gRad π fNorm ξ (G.tail e) - gRad π fNorm ξ (G.head e)|) yV yE φ →
        dualObj G (vertexCapacities G π) yV yE ≤
          dualCost G (vertexCapacities G π)
            (fun e => |gRad π fNorm ξ (G.tail e) - gRad π fNorm ξ (G.head e)|) + δ →
        ∃ (sgn : Bool) (t : ℝ),
          let S := Finset.univ.filter
            (fun v => (if sgn then φ v + gRad π fNorm ξ v else φ v - gRad π fNorm ξ v) ≤ t)
          1 / (65536 * κ) ≤ min (π.measure S) (π.measure Sᶜ) ∧
          directedVertexExpansion G π S ≤
            64 * (dualSignEdgeFactor m κ * L_ub / (n : ℝ)) + 64 * δ ∧
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
            64 * dualSignEdgeFactor m κ * L_ub + 64 * (n : ℝ) * δ := by
  intro fNorm L_ub Good
  have hcentN : IsCentred π fNorm := isCentred_normalizeEmbed π hcent
  have hnormN : normSq π fNorm = 1 := normSq_normalizeEmbed π hpos
  have hlenN : ∀ v : Fin n, vecNormSq (fNorm v) ≤ κ := fun v =>
    (vecNormSq_normalizeEmbed π hpos v).symm ▸ hlen v
  obtain ⟨ℓ, hℓ_nn, hℓ_lip, _, hℓ_sum⟩ := dualVertexLengths_of_embedCost hbi hcV fNorm hB hξ
  obtain ⟨hprob, _⟩ := round_dualLen_trial_success_prob hbi hπ hκ hcentN
    (by linarith) (by linarith) hlenN hℓ_nn hℓ_lip
  refine ⟨?_, fun ξ hgood yV yE φ δ hcert hcost =>
    goodDualLen_sweep_cut G hπ hκ hcentN hgood hcert hcost⟩
  have hsub : Finset.univ.filter (goodDualLen G π fNorm κ (∑ v : Fin n, ℓ v)) ⊆ Good := by
    intro ξ hξ
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ ξ, goodDualLen_mono hℓ_sum (Finset.mem_filter.mp hξ).2⟩
  have hcard : ((Finset.univ.filter (goodDualLen G π fNorm κ (∑ v : Fin n, ℓ v))).card : ℝ) ≤
      (Good.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hprob.trans (div_le_div_of_nonneg_right hcard (by positivity))

open Classical in
/-- Positive-budget specialization of `round_dualLen_trial_success_of_embedCost` (taking slack
`B / 2`): yields the clean slack-free length bound `√(3 B · ∑_v 1 / cV(v))` with success
probability at least `1 / 8192`. -/
theorem round_dualLen_trial_success_of_embedCost_pos {n m k : ℕ}
    {G : Digraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ))
    {cV : Fin n → ℝ} (hcV : ∀ v : Fin n, 0 < cV v)
    {f : Fin n → Fin k → ℝ} {κ B : ℝ}
    (hκ : 1 ≤ κ) (hB_pos : 0 < B) (hcent : IsCentred π f) (hpos : 0 < normSq π f)
    (hlen : ∀ v : Fin n, vecNormSq (f v) / normSq π f ≤ κ)
    (hB : embedCost G (vertexCostCapacities G cV hcV) (normalizeEmbed π f) ≤ B) :
    let fNorm := normalizeEmbed π f
    let L_ub := Real.sqrt (3 * B * ∑ v : Fin n, 1 / cV v)
    let Good := Finset.univ.filter (goodDualLen G π fNorm κ L_ub)
    (1 / 8192 : ℝ) ≤ (Good.card : ℝ) / (2 : ℝ) ^ k ∧
    ∀ (ξ : Fin k → Bool), goodDualLen G π fNorm κ L_ub ξ →
      ∀ (yV : Fin n → ℝ) (yE : Fin m → ℝ) (φ : Fin n → ℝ) (δ : ℝ),
        IsDualCert G (vertexCapacities G π)
          (fun e => |gRad π fNorm ξ (G.tail e) - gRad π fNorm ξ (G.head e)|) yV yE φ →
        dualObj G (vertexCapacities G π) yV yE ≤
          dualCost G (vertexCapacities G π)
            (fun e => |gRad π fNorm ξ (G.tail e) - gRad π fNorm ξ (G.head e)|) + δ →
        ∃ (sgn : Bool) (t : ℝ),
          let S := Finset.univ.filter
            (fun v => (if sgn then φ v + gRad π fNorm ξ v else φ v - gRad π fNorm ξ v) ≤ t)
          1 / (65536 * κ) ≤ min (π.measure S) (π.measure Sᶜ) ∧
          directedVertexExpansion G π S ≤
            64 * (dualSignEdgeFactor m κ * L_ub / (n : ℝ)) + 64 * δ ∧
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
            64 * dualSignEdgeFactor m κ * L_ub + 64 * (n : ℝ) * δ := by
  intro fNorm L_ub Good
  have hbase := round_dualLen_trial_success_of_embedCost hbi hπ hcV hκ hcent hpos hlen hB
    (show 0 < B / 2 by linarith)
  have hinv_nn : 0 ≤ ∑ v : Fin n, 1 / cV v :=
    Finset.sum_nonneg (fun v _ => div_nonneg zero_le_one (le_of_lt (hcV v)))
  have hEq : Real.sqrt (2 * (B + B / 2)) * Real.sqrt (∑ v : Fin n, 1 / cV v) = L_ub := by
    dsimp only [L_ub]
    rw [show 2 * (B + B / 2) = 3 * B by ring, ← Real.sqrt_mul (by linarith)]
  simpa only [hEq] using hbase

end Formalgo.Algorithms.DirectedSpectralCuts.Math
