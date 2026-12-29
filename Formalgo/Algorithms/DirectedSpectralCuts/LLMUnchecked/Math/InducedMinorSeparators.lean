import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MetricRounding
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.LineEmbeddingTransfer
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.BallGraphs
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MixedSphereGraphs
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.SpecialClasses
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.Transfer

set_option linter.all false

/-!
# Induced-Minor-Free & General Ball-Graph Balanced Separators

Pure-mathematics bridge connecting `γ_{5/3}` bounds at inverse-degree and degree-power
vertex costs directly through dual vertex-length extraction and `MetricRounding.lean`
to balanced vertex separators with explicit constants and zero hidden parameters:

1. **Dual Vertex-Length Extraction (`dualVertexLengths_of_embedCost`)**:
   From any embedding `f` with `embedCost G (vertexCostCapacities G cV hcV) f ≤ B` and
   any `ξ > 0`, extracts nonnegative vertex lengths `ℓ` satisfying
   `‖f(u) - f(v)‖₂ ≤ (ℓ(u) + ℓ(v)) / 2` along edges of `Γ`,
   `∑_v cV(v) ℓ(v)² ≤ 2 (B + ξ)`, and
   `∑_v ℓ(v) ≤ √(2 (B + ξ)) · √(∑_v 1 / cV(v))`.
2. **Inverse-Degree Vertex Costs (`invDegCost`)**:
   `invDegCost n Γ v = n / (deg_Γ(v) + 1)` with exact positivity, degree-product, and
   reciprocal-sum identities.
3. **Hereditary Average-Distortion-`D` Line-Embeddable Classes**:
   - `gamma_balanced_invDeg_of_lineAvgDistortion`:
     `γ_{5/3}(G, π, invDegCost) ≤ 8 D² h² n / c₀²`.
   - `hereditary_lineAvgDistortion_dualLength_and_sep`:
     extracts dual vertex lengths of total weight
     `≤ √(2 (B + ξ)) · √((∑_v (deg_Γ(v) + 1)) / n)` and feeds them into
     `unified_rounding_exists`, `O(log n)` ball-growing, per-vertex degree Rademacher
     rounding, and `paddedDecomp_plus_heavyBall_sep`.
   - `invDeg_balanced_sep_exists_of_lineAvgDistortion`:
     end-to-end `(5 / 3)`-balanced existence canceling `n` to `O((D h / c₀) √(2 m + n))`.
4. **General Ball Graphs in `ℝ^d` for ALL `2 ≤ d` (ZERO `d`-dependence!)**:
   - `ballGraph_gamma_balanced_degPow_le`:
     for `w(v) = (deg_Γ(v) + 1)^{-2/d}`, `γ_{5/3}(G, π, w) ≤ 2097152 · n^{1 - 2/d}`.
   - `ballGraph_dualLength_and_unified_sep`:
     by finite Jensen/Hölder on `x ↦ x^{2/d}`, extracts `ℓ` with
     `∑_v ℓ(v) ≤ √(2 (B + ξ)) · n^{1/2 - 1/d} · (∑_v (deg_Γ(v) + 1))^{1/d}` and
     delivers unconditional unified, ball-growing, Rademacher, and padded-decomposition
     separators.
   - `ballGraph_balanced_sep_exists`:
     end-to-end existence for all `2 ≤ d`, `4 ≤ n` with
     `∑_v ℓ(v) ≤ 4096 · (∑_v (deg_Γ(v) + 1))^{1/d} · n^{1 - 2/d}` (zero `d`-dependence!).
5. **Word-RAM `TSpectralSolve` Corollaries**:
   - `accepts_invDeg_lineAvgDistortion_sep` / `tSpectralSolve_invDeg_lineAvgDistortion_sep`
   - `accepts_ballGraph_degPow_sep` / `tSpectralSolve_ballGraph_degPow_sep`
   - `accepts_ballGraph_degPow_approx_sep` / `tSpectralSolve_ballGraph_degPow_approx_sep`
6. **`L`-Nested Mixed Ball–Sphere Graphs in `ℝ^d` for ALL `2 ≤ d` (ZERO `d`-dependence!)**:
   - `mixedBallSphere_nested_balanced_sep_exists`
   - `accepts_mixedBallSphere_nested_degPow_approx_sep` /
     `tSpectralSolve_mixedBallSphere_nested_degPow_approx_sep`
   - `accepts_mixedBallSphere_nested_degPow_sep` /
     `tSpectralSolve_mixedBallSphere_nested_degPow_sep`
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

open scoped RealInnerProductSpace

/-! ## Section 1: Dual Vertex-Length Extraction & Finite Sublinear Power Sum -/

/-- **Dual Vertex-Length Extraction**:
given a bidirected simple graph `(G, Γ)`, positive vertex costs `cV`, an embedding `f`
with `embedCost G (vertexCostCapacities G cV hcV) f ≤ B`, and any slack `0 < ξ`, there
exist nonnegative vertex lengths `ℓ : Fin n → ℝ` such that:
1. `∀ u v, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2`,
2. `∑ v, cV v * (ℓ v) ^ 2 ≤ 2 * (B + ξ)`,
3. `∑ v, ℓ v ≤ Real.sqrt (2 * (B + ξ)) * Real.sqrt (∑ v, 1 / cV v)`. -/
theorem dualVertexLengths_of_embedCost {n m k : ℕ}
    {G : Digraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    {cV : Fin n → ℝ} (hcV : ∀ v : Fin n, 0 < cV v)
    (f : Fin n → Fin k → ℝ) {B ξ : ℝ}
    (hB : embedCost G (vertexCostCapacities G cV hcV) f ≤ B) (hξ : 0 < ξ) :
    ∃ ℓ : Fin n → ℝ,
      (∀ v : Fin n, 0 ≤ ℓ v) ∧
      (∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) ∧
      (∑ v : Fin n, cV v * (ℓ v) ^ 2 ≤ 2 * (B + ξ)) ∧
      (∑ v : Fin n, ℓ v ≤ Real.sqrt (2 * (B + ξ)) * Real.sqrt (∑ v : Fin n, 1 / cV v)) := by
  let S : Set ℝ := { r : ℝ | ∃ y : Fin n → ℝ,
    IsFeasibleDualPair Γ f y ∧ r = ∑ v : Fin n, cV v * y v }
  have hS_ne : S.Nonempty := by
    let M : ℝ := ∑ u : Fin n, ∑ v : Fin n, sqDist f u v
    have hM_nn : 0 ≤ M := Finset.sum_nonneg (fun u _ =>
      Finset.sum_nonneg (fun v _ => sqDist_nonneg f u v))
    refine ⟨∑ v : Fin n, cV v * M, fun _ => M, ⟨fun _ => hM_nn, fun u v _ => ?_⟩, rfl⟩
    have huv : sqDist f u v ≤ M :=
      (Finset.single_le_sum (fun v' _ => sqDist_nonneg f u v') (Finset.mem_univ v)).trans
        (Finset.single_le_sum (fun u' _ => Finset.sum_nonneg (fun v' _ => sqDist_nonneg f u' v'))
          (Finset.mem_univ u))
    linarith
  have heq : embedCost G (vertexCostCapacities G cV hcV) f = 2 * sInf S :=
    embedCost_vertexCost_eq_two_inf_dualPair hbi hcV f
  obtain ⟨r, ⟨y, hy, rfl⟩, hr_lt⟩ :=
    exists_lt_of_csInf_lt hS_ne (show sInf S < sInf S + ξ / 2 by linarith)
  have hdual_le : 2 * ∑ v : Fin n, cV v * y v ≤ B + ξ := by linarith
  let ℓ : Fin n → ℝ := fun v => 2 * Real.sqrt (y v)
  have hℓ_nn : ∀ v : Fin n, 0 ≤ ℓ v := fun v => mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hℓ_lip : ∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2 := by
    intro u v huv
    have hcov := hy.2 u v huv
    have havg : (ℓ u + ℓ v) / 2 = Real.sqrt (y u) + Real.sqrt (y v) := by
      dsimp only [ℓ]; ring
    rw [havg, Real.sqrt_le_iff]
    refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    have hsq : (Real.sqrt (y u) + Real.sqrt (y v)) ^ 2 =
        y u + y v + 2 * (Real.sqrt (y u) * Real.sqrt (y v)) := by
      have h1 := Real.sq_sqrt (hy.1 u)
      have h2 := Real.sq_sqrt (hy.1 v)
      nlinarith
    have hprod_nn : 0 ≤ Real.sqrt (y u) * Real.sqrt (y v) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith
  have hℓ_sq_sum : ∑ v : Fin n, cV v * (ℓ v) ^ 2 ≤ 2 * (B + ξ) := by
    have hrew : ∑ v : Fin n, cV v * (ℓ v) ^ 2 = 4 * ∑ v : Fin n, cV v * y v := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      dsimp only [ℓ]
      rw [mul_pow, Real.sq_sqrt (hy.1 v)]
      ring
    linarith
  have hBξ_nn : 0 ≤ 2 * (B + ξ) := by
    have h0 := embedCost_nonneg G (vertexCostCapacities G cV hcV) f
    linarith
  have hinv_nn : 0 ≤ ∑ v : Fin n, 1 / cV v :=
    Finset.sum_nonneg (fun v _ => div_nonneg zero_le_one (le_of_lt (hcV v)))
  have hℓ_sum_le :
      ∑ v : Fin n, ℓ v ≤ Real.sqrt (2 * (B + ξ)) * Real.sqrt (∑ v : Fin n, 1 / cV v) := by
    have hrew : ∑ v : Fin n, ℓ v =
        ∑ v : Fin n, (Real.sqrt (cV v) * ℓ v) * (1 / Real.sqrt (cV v)) := by
      apply Finset.sum_congr rfl
      intro v _
      have hs_ne : Real.sqrt (cV v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hcV v))
      field_simp [hs_ne]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun v => Real.sqrt (cV v) * ℓ v) (fun v => 1 / Real.sqrt (cV v))
    rw [← hrew] at hcs
    have hL : ∑ v : Fin n, (Real.sqrt (cV v) * ℓ v) ^ 2 = ∑ v : Fin n, cV v * (ℓ v) ^ 2 := by
      apply Finset.sum_congr rfl; intro v _
      rw [mul_pow, Real.sq_sqrt (le_of_lt (hcV v))]
    have hR : ∑ v : Fin n, (1 / Real.sqrt (cV v)) ^ 2 = ∑ v : Fin n, 1 / cV v := by
      apply Finset.sum_congr rfl; intro v _
      rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt (hcV v))]
    rw [hL, hR] at hcs
    have hsq_le : (∑ v : Fin n, ℓ v) ^ 2 ≤
        (Real.sqrt (2 * (B + ξ)) * Real.sqrt (∑ v : Fin n, 1 / cV v)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hBξ_nn, Real.sq_sqrt hinv_nn]
      exact hcs.trans (mul_le_mul_of_nonneg_right hℓ_sq_sum hinv_nn)
    have hsum_nn : 0 ≤ ∑ v : Fin n, ℓ v := Finset.sum_nonneg (fun v _ => hℓ_nn v)
    have hrhs_nn : 0 ≤ Real.sqrt (2 * (B + ξ)) * Real.sqrt (∑ v : Fin n, 1 / cV v) := by
      positivity
    nlinarith
  exact ⟨ℓ, hℓ_nn, hℓ_lip, hℓ_sq_sum, hℓ_sum_le⟩

/-- Elementary finite Jensen/Hölder inequality for sublinear exponents `0 ≤ p ≤ 1`:
for any nonnegative `a : Fin n → ℝ` (`1 ≤ n`),
`∑ v, (a v) ^ p ≤ n ^ (1 - p) * (∑ v, a v) ^ p`. -/
theorem sum_rpow_le_of_le_one {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {a : Fin n → ℝ} (ha : ∀ v : Fin n, 0 ≤ a v) :
    ∑ v : Fin n, (a v) ^ p ≤ (n : ℝ) ^ (1 - p) * (∑ v : Fin n, a v) ^ p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set S : ℝ := ∑ v : Fin n, a v
  have hS_nn : 0 ≤ S := Finset.sum_nonneg (fun v _ => ha v)
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have ha0 : ∀ v : Fin n, a v = 0 := fun v =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => ha u)).mp hS0.symm v (Finset.mem_univ v)
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · simp
    · have hlhs : ∑ v : Fin n, (a v) ^ p = 0 :=
        Finset.sum_eq_zero (fun v _ => by rw [ha0 v, Real.zero_rpow (ne_of_gt hp_pos)])
      rw [hlhs, ← hS0, Real.zero_rpow (ne_of_gt hp_pos), mul_zero]
  · have hden_pos : 0 < (n : ℝ) ^ (1 - p) * S ^ p := by positivity
    have hpt : ∀ v : Fin n,
        (a v) ^ p / ((n : ℝ) ^ (1 - p) * S ^ p) ≤ p * (a v / S) + (1 - p) * (1 / (n : ℝ)) := by
      intro v
      have h1 := Real.geom_mean_le_arith_mean2_weighted hp0 (by linarith : 0 ≤ 1 - p)
        (div_nonneg (ha v) (le_of_lt hS_pos)) (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)) (by ring)
      have hlhs : (a v / S) ^ p * (1 / (n : ℝ)) ^ (1 - p) =
          (a v) ^ p / ((n : ℝ) ^ (1 - p) * S ^ p) := by
        rw [Real.div_rpow (ha v) (le_of_lt hS_pos), Real.div_rpow zero_le_one (le_of_lt hn_pos),
          Real.one_rpow]
        ring
      rwa [hlhs] at h1
    have hsum_le1 : (∑ v : Fin n, (a v) ^ p) / ((n : ℝ) ^ (1 - p) * S ^ p) ≤ 1 := by
      calc
        (∑ v : Fin n, (a v) ^ p) / ((n : ℝ) ^ (1 - p) * S ^ p)
            = ∑ v : Fin n, (a v) ^ p / ((n : ℝ) ^ (1 - p) * S ^ p) := Finset.sum_div _ _ _
        _ ≤ ∑ v : Fin n, (p * (a v / S) + (1 - p) * (1 / (n : ℝ))) :=
              Finset.sum_le_sum (fun v _ => hpt v)
        _ = p * (S / S) + (1 - p) * ((n : ℝ) * (1 / (n : ℝ))) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
        _ = 1 := by
              rw [div_self (ne_of_gt hS_pos), mul_one_div_cancel (ne_of_gt hn_pos)]
              ring
    exact (div_le_one hden_pos).mp hsum_le1

/-- Helper: uniform probability measure on `Fin n` with `4 ≤ n` admits a `(5 / 3)`-balanced
embedding, so the `gammaKappa _ _ _ (5 / 3)` feasible set is nonempty. -/
private theorem exists_balanced_five_thirds_uniform {n : ℕ} (hn : 4 ≤ n)
    {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) :
    ∃ f : Fin n → Fin n → ℝ, IsBalanced π (5 / 3) f := by
  classical
  let k : ℕ := n / 2
  have hk_ge2 : 2 ≤ k := by omega
  let ι : Fin k ↪ Fin n :=
    ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by simpa [Fin.ext_iff] using h)⟩
  let S : Finset (Fin n) := Finset.univ.image ι
  have hS_card : S.card = k := by
    rw [Finset.card_image_of_injective _ ι.injective, Finset.card_fin]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  have hp_eq : π.measure S = (k : ℝ) / (n : ℝ) := by
    unfold ProbMeasure.measure
    calc
      ∑ v ∈ S, π v = ∑ _v ∈ S, (1 / (n : ℝ)) := Finset.sum_congr rfl (fun v _ => hπ v)
      _ = (S.card : ℝ) * (1 / (n : ℝ)) := by simp
      _ = (k : ℝ) / (n : ℝ) := by rw [hS_card]; ring
  have hq_eq : π.measure Sᶜ = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
    rw [π.measure_compl, hp_eq, Nat.cast_sub (by omega : k ≤ n)]
    field_simp [ne_of_gt hn_pos]
  have hp_pos : 0 < π.measure S := by rw [hp_eq]; exact div_pos hk_pos hn_pos
  have hq_pos : 0 < π.measure Sᶜ := by rw [hq_eq]; exact div_pos hnk_pos hn_pos
  refine ⟨cutIndicator π S,
    ⟨isCentred_embed1D π _ (cutIndicator1D_centred π S hp_pos hq_pos), ?_⟩, ?_⟩
  · rw [cutIndicator, normSq_embed1D]
    exact cutIndicator1D_normSq π S hp_pos hq_pos
  · intro v
    rw [cutIndicator, vecNormSq_embed1D π.pos_n]
    dsimp only [cutIndicator1D]
    split_ifs
    · rw [Real.sq_sqrt (div_nonneg (le_of_lt hq_pos) (le_of_lt hp_pos)), hp_eq, hq_eq]
      have hdiv : (((n - k : ℕ) : ℝ) / (n : ℝ)) / ((k : ℝ) / (n : ℝ)) =
          ((n - k : ℕ) : ℝ) / (k : ℝ) := by
        field_simp [ne_of_gt hn_pos, ne_of_gt hk_pos]
      rw [hdiv, div_le_iff₀ hk_pos]
      have hnat : 3 * (n - k) ≤ 5 * k := by omega
      have hreal : (3 : ℝ) * ((n - k : ℕ) : ℝ) ≤ 5 * (k : ℝ) := by exact_mod_cast hnat
      linarith
    · rw [neg_sq, Real.sq_sqrt (div_nonneg (le_of_lt hp_pos) (le_of_lt hq_pos)), hp_eq, hq_eq]
      have hdiv : ((k : ℝ) / (n : ℝ)) / (((n - k : ℕ) : ℝ) / (n : ℝ)) =
          (k : ℝ) / ((n - k : ℕ) : ℝ) := by
        field_simp [ne_of_gt hn_pos, ne_of_gt hnk_pos]
      rw [hdiv, div_le_iff₀ hnk_pos]
      have hnat : 3 * k ≤ 5 * (n - k) := by omega
      have hreal : (3 : ℝ) * (k : ℝ) ≤ 5 * ((n - k : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith

/-! ## Section 2: Inverse-Degree Vertex Costs -/

/-- Inverse-degree vertex cost `cV(v) = n / (deg_Γ(v) + 1)`. -/
noncomputable def invDegCost (n : ℕ) (Γ : SimpleGraph (Fin n)) (v : Fin n) : ℝ :=
  (n : ℝ) / ((deg Γ v : ℝ) + 1)

theorem invDegCost_pos {n : ℕ} (Γ : SimpleGraph (Fin n)) (hn : 1 ≤ n) (v : Fin n) :
    0 < invDegCost n Γ v := by
  unfold invDegCost
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact div_pos hn_pos (by positivity)

theorem invDegCost_deg_mul_le {n : ℕ} (Γ : SimpleGraph (Fin n)) (v : Fin n) :
    (deg Γ v : ℝ) * invDegCost n Γ v ≤ (n : ℝ) := by
  unfold invDegCost
  have hden : 0 < (deg Γ v : ℝ) + 1 := by positivity
  have hfrac : (deg Γ v : ℝ) / ((deg Γ v : ℝ) + 1) ≤ 1 :=
    (div_le_one hden).mpr (by linarith)
  have hrew : (deg Γ v : ℝ) * ((n : ℝ) / ((deg Γ v : ℝ) + 1)) =
      (n : ℝ) * ((deg Γ v : ℝ) / ((deg Γ v : ℝ) + 1)) := by ring
  rw [hrew]
  have h1 := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg (α := ℝ) n)
  linarith

theorem sum_inv_invDegCost {n : ℕ} (Γ : SimpleGraph (Fin n)) (hn : 1 ≤ n) :
    ∑ v : Fin n, 1 / invDegCost n Γ v =
      (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact ne_of_gt this
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v _
  unfold invDegCost
  have hden : (deg Γ v : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn_ne, hden]

/-- Induced subgraph degrees never exceed ambient degrees. -/
theorem deg_comap_le {n k : ℕ} (Γ : SimpleGraph (Fin n)) (ι : Fin k ↪ Fin n) (i : Fin k) :
    deg (Γ.comap ι) i ≤ deg Γ (ι i) := by
  classical
  unfold deg
  refine Finset.card_le_card_of_injOn ι ?_ (fun a _ b _ hab => ι.injective hab)
  intro j hj
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj

/-! ## Section 3: Hereditary Average-Distortion-`D` Line-Embeddable Classes -/

/-- **Balanced `γ_{5/3}` bound at inverse-degree costs for hereditary average-distortion-`D`
line-embeddable classes** (covering `K_h^{(1)}`-induced-minor-free graphs at `D = O(log h)`
and any future hereditary class satisfying the metric line-embedding condition):
with `cV = invDegCost n Γ`, every connected induced subgraph `Γ.comap ι` with `μ ≤ 2 π`
and `c'(i) = cV(ι i) μ(i) / π(ι i)` satisfies `deg_{Γ[U]}(i) * c'(i) ≤ 2 n`, yielding
`γ_{5/3}(G, π, invDegCost) ≤ 8 D² h² n / c₀²`. -/
theorem gamma_balanced_invDeg_of_lineAvgDistortion {n m : ℕ}
    {Γ : SimpleGraph (Fin n)} {G : Digraph n m} (hbi : IsBidirectedOf G Γ)
    (π : ProbMeasure n) (hpi : ∀ v : Fin n, π v ≤ 1 / 2)
    {c₀ h D : ℝ} (hc₀ : 0 < c₀) (hh : 0 < h) (hD : 0 < D)
    (hhered : ∀ (k : ℕ) (ι : Fin k ↪ Fin n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * π (ι i)) →
      (Γ.comap ι).Connected →
      let c' : Fin k → ℝ := fun i => invDegCost n Γ (ι i) * μ i / π (ι i)
      (∀ i : Fin k, (deg (Γ.comap ι) i : ℝ) * c' i ≤ 2 * (n : ℝ)) →
      ∃ (ℓ g : Fin k → ℝ),
        (∀ i : Fin k, 0 ≤ ℓ i) ∧
        ∑ i : Fin k, c' i * (ℓ i) ^ 2 ≤ 1 ∧
        c₀ / (h * Real.sqrt (2 * (n : ℝ))) ≤ avgVertexDist (Γ.comap ι) μ ℓ ∧
        IsEdgeVertexLip (Γ.comap ι) ℓ g ∧
        avgVertexDist (Γ.comap ι) μ ℓ / D ≤ lineSpread μ g) :
    gammaKappa G π (vertexCostCapacities G (invDegCost n Γ) (invDegCost_pos Γ π.pos_n)) (5 / 3) ≤
      8 * D ^ 2 * h ^ 2 * (n : ℝ) / c₀ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr π.pos_n
  set Δ₀ : ℝ := c₀ / (h * Real.sqrt (2 * (n : ℝ)))
  have hΔ₀ : 0 < Δ₀ := by positivity
  have hmain := gamma_balanced_le_of_lineAvgDistortion hbi π hpi
    (invDegCost_pos Γ π.pos_n) hΔ₀ hD
    (fun k ι μ hμ hconn => by
      refine hhered k ι μ hμ hconn (fun i => ?_)
      have hdeg : (deg (Γ.comap ι) i : ℝ) ≤ (deg Γ (ι i) : ℝ) := by
        exact_mod_cast deg_comap_le Γ ι i
      have hrat : μ i / π (ι i) ≤ 2 := (div_le_iff₀ (π.pos (ι i))).mpr (by linarith [hμ i])
      have hcV_pos : 0 < invDegCost n Γ (ι i) := invDegCost_pos Γ π.pos_n (ι i)
      have h1 : (deg (Γ.comap ι) i : ℝ) * (invDegCost n Γ (ι i) * μ i / π (ι i)) =
          ((deg (Γ.comap ι) i : ℝ) * invDegCost n Γ (ι i)) * (μ i / π (ι i)) := by ring
      rw [h1]
      have h2 : (deg (Γ.comap ι) i : ℝ) * invDegCost n Γ (ι i) ≤ (n : ℝ) :=
        (mul_le_mul_of_nonneg_right hdeg (le_of_lt hcV_pos)).trans
          (invDegCost_deg_mul_le Γ (ι i))
      have hnn : 0 ≤ (deg (Γ.comap ι) i : ℝ) * invDegCost n Γ (ι i) := by positivity
      have h3 := mul_le_mul h2 hrat (div_nonneg (le_of_lt (μ.pos i)) (le_of_lt (π.pos (ι i))))
        (le_of_lt hn_pos)
      linarith)
  have hrew : 4 * D ^ 2 / Δ₀ ^ 2 = 8 * D ^ 2 * h ^ 2 * (n : ℝ) / c₀ ^ 2 := by
    dsimp only [Δ₀]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * (n : ℝ))]
    have hc0_ne : c₀ ≠ 0 := ne_of_gt hc₀
    have hh_ne : h ≠ 0 := ne_of_gt hh
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp [hc0_ne, hh_ne, hn_ne]
    ring
  rwa [hrew] at hmain

/-- **Dual vertex lengths and unified/ball-growing/Rademacher/padded-decomposition separators
from any `κ`-balanced embedding at inverse-degree costs**:
given `embedCost G (vertexCostCapacities G (invDegCost n Γ) _) f ≤ B` and `0 < ξ`, yields
vertex lengths `ℓ` of total length
`L ≤ √(2 (B + ξ)) · √((∑_v (deg_Γ(v) + 1)) / n)` together with:
1. the unconditional unified separator (`unifiedRoundingParam Γ π ℓ κ`),
2. the explicit `O(log n)` ball-growing separator,
3. the explicit per-vertex degree Rademacher separator (and its `√log(2 + n)` bound), and
4. the padded-decomposition separator (`8 max 1 β · L_ub`) whenever
   `HasPaddedVertexDecomp Γ ℓ (1 / 8) β` holds. -/
theorem hereditary_lineAvgDistortion_dualLength_and_sep {n m k : ℕ}
    {Γ : SimpleGraph (Fin n)} {G : Digraph n m} (hbi : IsBidirectedOf G Γ)
    (π : ProbMeasure n) {κ : ℝ} (hκ : 1 ≤ κ)
    {f : Fin n → Fin k → ℝ} (hf : IsBalanced π κ f)
    {B ξ : ℝ}
    (hB : embedCost G (vertexCostCapacities G (invDegCost n Γ) (invDegCost_pos Γ π.pos_n)) f ≤ B)
    (hξ : 0 < ξ) :
    let L_ub : ℝ :=
      Real.sqrt (2 * (B + ξ)) * Real.sqrt ((∑ v : Fin n, ((deg Γ v : ℝ) + 1)) / (n : ℝ))
    ∃ ℓ : Fin n → ℝ,
      (∀ v : Fin n, 0 ≤ ℓ v) ∧
      (∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) ∧
      (∑ v : Fin n, ℓ v ≤ L_ub) ∧
      HasComponentSeparator Γ π (unifiedRoundingParam Γ π ℓ κ) (1 - 1 / (33554432 * κ)) ∧
      HasComponentSeparator Γ π (16 * Real.log ((n : ℝ) + 1) * L_ub) (1 - 1 / (33554432 * κ)) ∧
      HasComponentSeparator Γ π
        (196608 * ((∑ u : Fin n, ℓ u * Real.sqrt (Real.log (2 + (deg Γ u : ℝ)))) +
          Real.sqrt κ * ∑ u : Fin n, ℓ u)) (1 - 1 / (33554432 * κ)) ∧
      HasComponentSeparator Γ π
        (196608 * (Real.sqrt (Real.log (2 + (n : ℝ))) + Real.sqrt κ) * L_ub)
        (1 - 1 / (33554432 * κ)) ∧
      (∀ β : ℝ, HasPaddedVertexDecomp Γ ℓ (1 / 8) β →
        HasComponentSeparator Γ π (8 * max 1 β * L_ub) (1 - 1 / (8 * κ))) := by
  intro L_ub
  obtain ⟨ℓ, hℓ_nn, hℓ_lip, _, hℓ_sum⟩ :=
    dualVertexLengths_of_embedCost hbi (invDegCost_pos Γ π.pos_n) f hB hξ
  rw [sum_inv_invDegCost Γ π.pos_n] at hℓ_sum
  have hUnif := unified_rounding_exists hbi π hκ hf hℓ_nn hℓ_lip
  have hRad := rademacher_componentSeparator_exists hbi π hκ hf hℓ_nn hℓ_lip
  have hBG_sep : HasComponentSeparator Γ π (16 * Real.log ((n : ℝ) + 1) * L_ub)
      (1 - 1 / (33554432 * κ)) := by
    obtain ⟨Z, hZc, hZcomp⟩ := hUnif
    have h1 : unifiedRoundingParam Γ π ℓ κ ≤ 16 * Real.log ((n : ℝ) + 1) * ∑ v : Fin n, ℓ v :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast π.pos_n
      exact Real.log_nonneg (by linarith)
    have h2 : 16 * Real.log ((n : ℝ) + 1) * ∑ v : Fin n, ℓ v ≤
        16 * Real.log ((n : ℝ) + 1) * L_ub :=
      mul_le_mul_of_nonneg_left hℓ_sum (by positivity)
    exact ⟨Z, (hZc.trans h1).trans h2, hZcomp⟩
  have hRad_ub : HasComponentSeparator Γ π
      (196608 * (Real.sqrt (Real.log (2 + (n : ℝ))) + Real.sqrt κ) * L_ub)
      (1 - 1 / (33554432 * κ)) := by
    obtain ⟨Z, hZc, hZcomp⟩ := hRad
    have hdeg_le : ∀ u : Fin n, (deg Γ u : ℝ) ≤ (n : ℝ) := fun u => by
      have hcard : deg Γ u ≤ n := by
        unfold deg
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      exact_mod_cast hcard
    have hsum_rad :
        (∑ u : Fin n, ℓ u * Real.sqrt (Real.log (2 + (deg Γ u : ℝ)))) +
          Real.sqrt κ * ∑ u : Fin n, ℓ u ≤
        (Real.sqrt (Real.log (2 + (n : ℝ))) + Real.sqrt κ) * L_ub := by
      have h1 : ∑ u : Fin n, ℓ u * Real.sqrt (Real.log (2 + (deg Γ u : ℝ))) ≤
          Real.sqrt (Real.log (2 + (n : ℝ))) * ∑ u : Fin n, ℓ u := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro u _
        have hlog : Real.log (2 + (deg Γ u : ℝ)) ≤ Real.log (2 + (n : ℝ)) :=
          Real.log_le_log (by positivity) (by linarith [hdeg_le u])
        have hsq := Real.sqrt_le_sqrt hlog
        have hmul := mul_le_mul_of_nonneg_left hsq (hℓ_nn u)
        linarith [show Real.sqrt (Real.log (2 + (n : ℝ))) * ℓ u =
          ℓ u * Real.sqrt (Real.log (2 + (n : ℝ))) by ring]
      have h2 : (Real.sqrt (Real.log (2 + (n : ℝ))) + Real.sqrt κ) * ∑ u : Fin n, ℓ u ≤
          (Real.sqrt (Real.log (2 + (n : ℝ))) + Real.sqrt κ) * L_ub :=
        mul_le_mul_of_nonneg_left hℓ_sum
          (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      linarith
    have hscale :
        196608 * ((∑ u : Fin n, ℓ u * Real.sqrt (Real.log (2 + (deg Γ u : ℝ)))) +
          Real.sqrt κ * ∑ u : Fin n, ℓ u) ≤
        196608 * (Real.sqrt (Real.log (2 + (n : ℝ))) + Real.sqrt κ) * L_ub := by
      have := mul_le_mul_of_nonneg_left hsum_rad (by norm_num : (0 : ℝ) ≤ 196608)
      linarith [show 196608 * ((Real.sqrt (Real.log (2 + (n : ℝ))) + Real.sqrt κ) * L_ub) =
        196608 * (Real.sqrt (Real.log (2 + (n : ℝ))) + Real.sqrt κ) * L_ub by ring]
    exact ⟨Z, hZc.trans hscale, hZcomp⟩
  refine ⟨ℓ, hℓ_nn, hℓ_lip, hℓ_sum, hUnif, hBG_sep, hRad, hRad_ub, fun β hpad => ?_⟩
  obtain ⟨Z, hZc, hZcomp⟩ :=
    paddedDecomp_plus_heavyBall_sep Γ π hκ hf.1.1 (by linarith [hf.1.2]) hf.2 hℓ_nn hℓ_lip hpad
  have hfac_nn : 0 ≤ 8 * max 1 β := by linarith [le_max_left (1 : ℝ) β]
  exact ⟨Z, hZc.trans (mul_le_mul_of_nonneg_left hℓ_sum hfac_nn), hZcomp⟩

/-- **End-to-end separator existence for hereditary average-distortion-`D` line-embeddable
classes** under uniform measure (`4 ≤ n`):
cancels the factor `n` between `γ_{5/3} ≤ 8 D² h² n / c₀²` and
`∑ 1 / invDegCost = (∑ (deg + 1)) / n`
to obtain a `(5 / 3)`-balanced embedding `f` and dual vertex lengths `ℓ` of total weight
`∑_v ℓ(v) ≤ (8 D h / c₀) · √(∑_v (deg_Γ(v) + 1))`, directly feeding `unified_rounding_exists`
and `paddedDecomp_plus_heavyBall_sep` (yielding `O(max 1 β · (D h / c₀) · √(2 m + n))`). -/
theorem invDeg_balanced_sep_exists_of_lineAvgDistortion {n m : ℕ} (hn : 4 ≤ n)
    {Γ : SimpleGraph (Fin n)} {G : Digraph n m} (hbi : IsBidirectedOf G Γ)
    {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ))
    {c₀ h D : ℝ} (hc₀ : 0 < c₀) (hh : 0 < h) (hD : 0 < D)
    (hhered : ∀ (k : ℕ) (ι : Fin k ↪ Fin n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * π (ι i)) →
      (Γ.comap ι).Connected →
      let c' : Fin k → ℝ := fun i => invDegCost n Γ (ι i) * μ i / π (ι i)
      (∀ i : Fin k, (deg (Γ.comap ι) i : ℝ) * c' i ≤ 2 * (n : ℝ)) →
      ∃ (ℓ g : Fin k → ℝ),
        (∀ i : Fin k, 0 ≤ ℓ i) ∧
        ∑ i : Fin k, c' i * (ℓ i) ^ 2 ≤ 1 ∧
        c₀ / (h * Real.sqrt (2 * (n : ℝ))) ≤ avgVertexDist (Γ.comap ι) μ ℓ ∧
        IsEdgeVertexLip (Γ.comap ι) ℓ g ∧
        avgVertexDist (Γ.comap ι) μ ℓ / D ≤ lineSpread μ g) :
    let L_bound : ℝ := (8 * D * h / c₀) * Real.sqrt (∑ v : Fin n, ((deg Γ v : ℝ) + 1))
    ∃ (f : Fin n → Fin n → ℝ) (ℓ : Fin n → ℝ),
      IsBalanced π (5 / 3) f ∧
      (∀ v : Fin n, 0 ≤ ℓ v) ∧
      (∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) ∧
      (∑ v : Fin n, ℓ v ≤ L_bound) ∧
      HasComponentSeparator Γ π (unifiedRoundingParam Γ π ℓ (5 / 3))
        (1 - 1 / (33554432 * (5 / 3))) ∧
      (∀ β : ℝ, HasPaddedVertexDecomp Γ ℓ (1 / 8) β →
        HasComponentSeparator Γ π (8 * max 1 β * L_bound) (1 - 1 / (8 * (5 / 3)))) := by
  intro L_bound
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpi_half : ∀ v : Fin n, π v ≤ 1 / 2 := fun v => by
    rw [hπ v]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
  have hgam := gamma_balanced_invDeg_of_lineAvgDistortion hbi π hpi_half hc₀ hh hD hhered
  let c := vertexCostCapacities G (invDegCost n Γ) (invDegCost_pos Γ π.pos_n)
  set B0 : ℝ := 8 * D ^ 2 * h ^ 2 * (n : ℝ) / c₀ ^ 2
  have hB0_pos : 0 < B0 := by positivity
  obtain ⟨f0, hf0⟩ := exists_balanced_five_thirds_uniform hn hπ
  have hS_ne : { r : ℝ | ∃ f : Fin n → Fin n → ℝ,
      IsBalanced π (5 / 3) f ∧ r = embedCost G c f }.Nonempty :=
    ⟨embedCost G c f0, f0, hf0, rfl⟩
  obtain ⟨r, ⟨f, hf_bal, rfl⟩, hr_lt⟩ :=
    exists_lt_of_csInf_lt hS_ne (show gammaKappa G π c (5 / 3) < 2 * B0 by linarith)
  obtain ⟨ℓ, hℓ_nn, hℓ_lip, hℓ_sum, hUnif, _, _, _, hPad⟩ :=
    hereditary_lineAvgDistortion_dualLength_and_sep hbi π (by norm_num : (1 : ℝ) ≤ 5 / 3)
      hf_bal (le_of_lt hr_lt) (show 0 < 2 * B0 by positivity)
  have hLub_eq :
      Real.sqrt (2 * (2 * B0 + 2 * B0)) *
        Real.sqrt ((∑ v : Fin n, ((deg Γ v : ℝ) + 1)) / (n : ℝ)) = L_bound := by
    have hsum_nn : 0 ≤ ∑ v : Fin n, ((deg Γ v : ℝ) + 1) :=
      Finset.sum_nonneg (fun v _ => by positivity)
    have hprod : 2 * (2 * B0 + 2 * B0) = (8 * D * h / c₀) ^ 2 * (n : ℝ) := by
      dsimp only [B0]; ring
    rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
      Real.sqrt_div hsum_nn (n : ℝ)]
    have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
    dsimp only [L_bound]
    field_simp [hsn_ne]
  rw [hLub_eq] at hℓ_sum hPad
  exact ⟨f, ℓ, hf_bal, hℓ_nn, hℓ_lip, hℓ_sum, hUnif, hPad⟩

/-! ## Section 4: General Ball Graphs in `ℝ^d` (`2 ≤ d`, ZERO `d`-dependence!) -/

section BallGraphBalanced

/-- Inverse of `stereoProj` on `S^d \ {northPole}`. -/
private theorem stereoProj_surj_of_last_lt_one_aux {d : ℕ}
    {p : EuclideanSpace ℝ (Fin (d + 1))} (hp : ‖p‖ = 1) (hlast : p.ofLp (Fin.last d) < 1) :
    ∃ y : EuclideanSpace ℝ (Fin d), stereoProj y = p := by
  have h1m_pos : 0 < 1 - p.ofLp (Fin.last d) := by linarith
  have h1m_ne : 1 - p.ofLp (Fin.last d) ≠ 0 := ne_of_gt h1m_pos
  let y : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d => p.ofLp (Fin.castSucc i) / (1 - p.ofLp (Fin.last d)))
  have hp_sq : (∑ i : Fin d, (p.ofLp (Fin.castSucc i)) ^ 2) + (p.ofLp (Fin.last d)) ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hp
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc] at h
    have hcongr : ∑ i : Fin d, ‖p.ofLp (Fin.castSucc i)‖ ^ 2 =
        ∑ i : Fin d, (p.ofLp (Fin.castSucc i)) ^ 2 :=
      Finset.sum_congr rfl (fun i _ => by simp [Real.norm_eq_abs, sq_abs])
    rw [hcongr] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hy_sq : ‖y‖ ^ 2 = (1 + p.ofLp (Fin.last d)) / (1 - p.ofLp (Fin.last d)) := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum : ∑ i : Fin d, ‖y.ofLp i‖ ^ 2 =
        (∑ i : Fin d, (p.ofLp (Fin.castSucc i)) ^ 2) / (1 - p.ofLp (Fin.last d)) ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      simp only [y, Real.norm_eq_abs, sq_abs, div_pow]
    rw [hsum]
    have hnum : ∑ i : Fin d, (p.ofLp (Fin.castSucc i)) ^ 2 =
        (1 - p.ofLp (Fin.last d)) * (1 + p.ofLp (Fin.last d)) := by linarith
    rw [hnum]
    field_simp [h1m_ne]
  refine ⟨y, ?_⟩
  apply PiLp.ext
  intro j
  refine Fin.lastCases ?_ ?_ j
  · simp only [stereoProj, Fin.snoc_last]
    rw [hy_sq]
    field_simp [h1m_ne]
    ring
  · intro i
    simp only [stereoProj, Fin.snoc_castSucc, y]
    rw [hy_sq]
    field_simp [h1m_ne]
    ring

/-- Density of `mobiusMap x (stereoProj ·)` in `S^d` (`1 ≤ d`) for finite open-cap intersections. -/
private theorem exists_stereoProj_in_open_caps_aux {d m : ℕ} (hd : 1 ≤ d)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : ‖x‖ < 1)
    {a : Fin m → EuclideanSpace ℝ (Fin (d + 1))} {ρ : Fin m → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin (d + 1))} (hq₀ : ‖q₀‖ = 1)
    {S : Finset (Fin m)} (hS : ∀ v ∈ S, ‖q₀ - a v‖ < ρ v) :
    ∃ y : EuclideanSpace ℝ (Fin d), ∀ v ∈ S, ‖mobiusMap x (stereoProj y) - a v‖ < ρ v := by
  let p₀ := mobiusMap (-x) q₀
  have hnx : ‖-x‖ < 1 := by rwa [norm_neg]
  have hp₀_norm : ‖p₀‖ = 1 := mobiusMap_norm_eq_one hnx hq₀
  have hmob_p₀ : mobiusMap x p₀ = q₀ := by
    have h := mobiusMap_involutive hnx hq₀
    simpa [p₀] using h
  by_cases hlast : p₀.ofLp (Fin.last d) < 1
  · obtain ⟨y, hy⟩ := stereoProj_surj_of_last_lt_one_aux hp₀_norm hlast
    refine ⟨y, fun v hv => ?_⟩
    rw [hy, hmob_p₀]
    exact hS v hv
  · have hlast_eq : p₀.ofLp (Fin.last d) = 1 := by
      have hle : p₀.ofLp (Fin.last d) ≤ 1 := by
        have hsq : (p₀.ofLp (Fin.last d)) ^ 2 ≤ ‖p₀‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          have h1 := Finset.single_le_sum (f := fun j : Fin (d + 1) => ‖p₀.ofLp j‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ (Fin.last d))
          simpa [Real.norm_eq_abs, sq_abs] using h1
        rw [hp₀_norm] at hsq
        nlinarith
      linarith
    have hother_zero : ∀ i : Fin d, p₀.ofLp (Fin.castSucc i) = 0 := by
      have hsq :
          (∑ i : Fin d, (p₀.ofLp (Fin.castSucc i)) ^ 2) + (p₀.ofLp (Fin.last d)) ^ 2 = 1 := by
        have h := congrArg (· ^ 2) hp₀_norm
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc] at h
        have hcongr : ∑ i : Fin d, ‖p₀.ofLp (Fin.castSucc i)‖ ^ 2 =
            ∑ i : Fin d, (p₀.ofLp (Fin.castSucc i)) ^ 2 :=
          Finset.sum_congr rfl (fun i _ => by simp [Real.norm_eq_abs, sq_abs])
        rw [hcongr] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      rw [hlast_eq] at hsq
      have hsum0 : ∑ i : Fin d, (p₀.ofLp (Fin.castSucc i)) ^ 2 = 0 := by linarith
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum0 i
        (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    have hpx_ne : p₀ - x ≠ 0 :=
      norm_pos_iff.mp (by have h := norm_sub_norm_le p₀ x; linarith [hp₀_norm])
    have hcont : ContinuousAt (mobiusMap x) p₀ := by
      unfold mobiusMap
      refine ContinuousAt.sub ?_ continuousAt_const
      refine ContinuousAt.smul ?_ (continuousAt_id.sub continuousAt_const)
      refine continuousAt_const.div
        (((continuousAt_id.sub continuousAt_const).norm).pow 2) ?_
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hpx_ne)
    have hopen : IsOpen { q : EuclideanSpace ℝ (Fin (d + 1)) | ∀ v ∈ S, ‖q - a v‖ < ρ v } := by
      have heq : { q : EuclideanSpace ℝ (Fin (d + 1)) | ∀ v ∈ S, ‖q - a v‖ < ρ v } =
          ⋂ v ∈ S, { q | ‖q - a v‖ < ρ v } := by ext q; simp
      rw [heq]
      refine S.finite_toSet.isOpen_biInter (fun v _ => ?_)
      exact isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    have hnhds : { q | ∀ v ∈ S, ‖q - a v‖ < ρ v } ∈ nhds (mobiusMap x p₀) := by
      rw [hmob_p₀]
      exact hopen.mem_nhds hS
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds hnhds)
    let e₀ : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i : Fin d => if i.val = 0 then (1 : ℝ) else 0)
    have he₀_norm : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2]
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
        · simp [e₀]
        · intro i _ hi
          have h0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
          simp [e₀, h0]
        · intro h; exact absurd (Finset.mem_univ _) h
      nlinarith [norm_nonneg e₀]
    set R : ℝ := 2 / δ + 1
    have hR_pos : 0 < R := by positivity
    let y : EuclideanSpace ℝ (Fin d) := R • e₀
    have hy_norm : ‖y‖ = R := by
      dsimp only [y]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, he₀_norm, mul_one]
    have hdist_sq : ‖stereoProj y - p₀‖ ^ 2 = 4 / (R ^ 2 + 1) := by
      rw [norm_sub_sq_real, stereoProj_norm_sq, hp₀_norm]
      have hinner : ⟪stereoProj y, p₀⟫ = (R ^ 2 - 1) / (R ^ 2 + 1) := by
        rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
        have hzero : ∑ i : Fin d,
            inner ℝ ((stereoProj y).ofLp (Fin.castSucc i)) (p₀.ofLp (Fin.castSucc i)) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          rw [hother_zero i, inner_zero_right]
        rw [hzero, zero_add, hlast_eq]
        simp only [stereoProj, Fin.snoc_last, hy_norm, RCLike.inner_apply, conj_trivial, one_mul]
      rw [hinner]
      have hden : R ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hden]
      ring
    have hlt_δ : dist (stereoProj y) p₀ < δ := by
      rw [dist_eq_norm]
      have h1 : 4 / (R ^ 2 + 1) < δ ^ 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have hR2 : 2 / δ < R := by dsimp only [R]; linarith
        have h2 : 4 / δ ^ 2 < R ^ 2 := by
          have := mul_lt_mul'' hR2 hR2 (by positivity) (by positivity)
          linarith [show (2 / δ) * (2 / δ) = 4 / δ ^ 2 by ring, show R * R = R ^ 2 by ring]
        have h3 : 4 < δ ^ 2 * R ^ 2 := by
          have := (div_lt_iff₀ (sq_pos_of_pos hδ_pos)).mp h2
          linarith
        nlinarith [sq_pos_of_pos hδ_pos]
      rw [← hdist_sq] at h1
      nlinarith [norm_nonneg (stereoProj y - p₀)]
    exact ⟨y, hδ_ball hlt_δ⟩

/-- Push-forward Möbius centering for arbitrary centers `c` whose fiber masses are all `≤ 1 / 2`. -/
private theorem exists_mobius_approx_centered_fibers_aux {d n : ℕ}
    (c : Fin n → EuclideanSpace ℝ (Fin d)) (μ : ProbMeasure n)
    (hfiber : ∀ q₀ : EuclideanSpace ℝ (Fin d),
      (∑ v ∈ Finset.univ.filter (fun v => c v = q₀), μ v) ≤ 1 / 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : EuclideanSpace ℝ (Fin (d + 1)),
      ‖x‖ < 1 ∧ ‖∑ v : Fin n, μ v • mobiusMap x (stereoProj (c v))‖ < ε := by
  classical
  let pts : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image c
  let k : ℕ := Fintype.card pts
  let e : Fin k ≃ pts := (Fintype.equivFin pts).symm
  let fiber : Fin k → Finset (Fin n) := fun i => Finset.univ.filter (fun v => c v = (e i).1)
  have hfiber_ne : ∀ i : Fin k, (fiber i).Nonempty := by
    intro i
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (e i).2
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  have hfiber_disj : ∀ i j : Fin k, i ≠ j → Disjoint (fiber i) (fiber j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    have h1 := (Finset.mem_filter.mp hvi).2
    have h2 := (Finset.mem_filter.mp hvj).2
    exact hij (e.injective (Subtype.ext (h1.symm.trans h2)))
  have hfiber_biUnion : Finset.univ.biUnion fiber = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, fiber, Finset.mem_filter]
    have hv_mem : c v ∈ pts := Finset.mem_image_of_mem c (Finset.mem_univ v)
    exact ⟨e.symm ⟨c v, hv_mem⟩, by simp⟩
  let μ' : ProbMeasure k :=
    { weight := fun i => ∑ v ∈ fiber i, μ v
      pos := fun i => Finset.sum_pos (fun v _ => μ.pos v) (hfiber_ne i)
      sum_eq_one := by
        rw [← Finset.sum_biUnion (fun i _ j _ hij => hfiber_disj i j hij), hfiber_biUnion]
        exact μ.sum_eq_one }
  let p' : Fin k → EuclideanSpace ℝ (Fin (d + 1)) := fun i => stereoProj (e i).1
  have hp'_norm : ∀ i, ‖p' i‖ = 1 := fun i => stereoProj_norm_eq_one (e i).1
  have hp'_inj : Function.Injective p' := fun i j hij =>
    e.injective (Subtype.ext (stereoProj_injective hij))
  have hμ'_le : ∀ i : Fin k, μ' i ≤ 1 / 2 := fun i => hfiber (e i).1
  obtain ⟨x, hx, hcent⟩ := exists_mobius_approx_centered hp'_norm hp'_inj μ' hμ'_le hε
  refine ⟨x, hx, ?_⟩
  have hsum_eq : ∑ v : Fin n, μ v • mobiusMap x (stereoProj (c v)) =
      ∑ i : Fin k, μ' i • mobiusMap x (p' i) := by
    rw [← hfiber_biUnion, Finset.sum_biUnion (fun i _ j _ hij => hfiber_disj i j hij)]
    apply Finset.sum_congr rfl
    intro i _
    calc
      ∑ v ∈ fiber i, μ v • mobiusMap x (stereoProj (c v))
          = ∑ v ∈ fiber i, μ v • mobiusMap x (p' i) := by
            apply Finset.sum_congr rfl
            intro v hv
            have hcv : c v = (e i).1 := (Finset.mem_filter.mp hv).2
            rw [hcv]
      _ = (∑ v ∈ fiber i, μ v) • mobiusMap x (p' i) := (Finset.sum_smul).symm
  rwa [hsum_eq]

/-- Spherical-cap embedding lemma for ball-intersection graphs under any measure `μ` with
center-fiber masses `≤ 1 / 2`. -/
private theorem exists_spherical_cap_embedding_aux {n d : ℕ} (hd : 1 ≤ d)
    {Γ : SimpleGraph (Fin n)} (μ : ProbMeasure n)
    (c : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ)
    (hr : ∀ v, 0 < r v)
    (hadj : ∀ u v, Γ.Adj u v → dist (c u) (c v) ≤ r u + r v)
    (hfiber : ∀ q₀ : EuclideanSpace ℝ (Fin d),
      (∑ v ∈ Finset.univ.filter (fun v => c v = q₀), μ v) ≤ 1 / 2)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (a' : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (ρ' : Fin n → ℝ)
      (f : Fin n → Fin n → ℝ),
      (∀ v, ‖a' v‖ = 1) ∧ (∀ v, 0 < ρ' v ∧ ρ' v < 2) ∧
      IsUnitEmbedding μ f ∧
      (∀ (w : Fin n → ℝ) (P : ℝ), (∀ v, 0 ≤ w v) →
        (∀ y : EuclideanSpace ℝ (Fin d),
          (∑ v ∈ Finset.univ.filter (fun v => dist y (c v) < r v), w v) ≤ P) →
        ∀ q₀ : EuclideanSpace ℝ (Fin (d + 1)), ‖q₀‖ = 1 →
          (∑ v ∈ Finset.univ.filter (fun v => ‖q₀ - a' v‖ < ρ' v), w v) ≤ P) ∧
      (∀ u v, Γ.Adj u v → sqDist f u v ≤ (8 / (1 - ε ^ 2)) * ((ρ' u) ^ 2 + (ρ' v) ^ 2)) := by
  classical
  obtain ⟨x, hx, hcent⟩ := exists_mobius_approx_centered_fibers_aux c μ hfiber hε0
  have hcap_all : ∀ v : Fin n,
      ∃ (av : EuclideanSpace ℝ (Fin (d + 1))) (ρv : ℝ),
        ‖av‖ = 1 ∧ 0 < ρv ∧ ρv < 2 ∧
        (∀ y : EuclideanSpace ℝ (Fin d),
          dist y (c v) < r v ↔ ‖mobiusMap x (stereoProj y) - av‖ < ρv) ∧
        (∀ y : EuclideanSpace ℝ (Fin d),
          dist y (c v) ≤ r v ↔ ‖mobiusMap x (stereoProj y) - av‖ ≤ ρv) := by
    intro v
    obtain ⟨a0, ρ0, ha0, hρ0_pos, hρ0_lt2, hlt0, hle0, _⟩ := stereoProj_mem_ball_iff (c v) (hr v)
    obtain ⟨av, ρv, hav, hρv_pos, hρv_lt2, hlt1, hle1, _⟩ :=
      mobiusMap_cap_iff hx ha0 hρ0_pos hρ0_lt2
    exact ⟨av, ρv, hav, hρv_pos, hρv_lt2,
      fun y => (hlt0 y).trans (hlt1 (stereoProj y) (stereoProj_norm_eq_one y)),
      fun y => (hle0 y).trans (hle1 (stereoProj y) (stereoProj_norm_eq_one y))⟩
  choose a' ρ' ha'_norm hρ'_pos hρ'_lt2 hcap_lt hcap_le using hcap_all
  let q : Fin n → EuclideanSpace ℝ (Fin (d + 1)) := fun v => mobiusMap x (stereoProj (c v))
  have hq_norm : ∀ v, ‖q v‖ = 1 := fun v => mobiusMap_norm_eq_one hx (stereoProj_norm_eq_one (c v))
  let mq : EuclideanSpace ℝ (Fin (d + 1)) := ∑ v : Fin n, μ v • q v
  let q' : Fin n → EuclideanSpace ℝ (Fin (d + 1)) := fun v => q v - mq
  have hq'_cent : ∑ v : Fin n, μ v • q' v = 0 := by
    have h1 : ∑ v : Fin n, μ v • (q v - mq) =
        (∑ v : Fin n, μ v • q v) - (∑ v : Fin n, μ v) • mq := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    change ∑ v : Fin n, μ v • (q v - mq) = 0
    rw [h1, μ.sum_eq_one, one_smul, sub_self]
  set S : ℝ := ∑ v : Fin n, μ v * ‖q' v‖ ^ 2
  have hS_eq : S = 1 - ‖mq‖ ^ 2 := by
    have hterm : ∀ v : Fin n, μ v * ‖q' v‖ ^ 2 =
        μ v - 2 * ⟪μ v • q v, mq⟫ + μ v * ‖mq‖ ^ 2 := by
      intro v
      dsimp only [q']
      rw [norm_sub_sq_real, hq_norm v, real_inner_smul_left]
      ring
    dsimp only [S]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← sum_inner, μ.sum_eq_one]
    change 1 - 2 * ⟪mq, mq⟫ + 1 * ‖mq‖ ^ 2 = 1 - ‖mq‖ ^ 2
    rw [real_inner_self_eq_norm_sq]
    ring
  have hS_gt : 1 - ε ^ 2 < S := by
    rw [hS_eq]
    have hsq : ‖mq‖ ^ 2 < ε ^ 2 := by nlinarith [norm_nonneg mq]
    linarith
  have h1e_pos : 0 < 1 - ε ^ 2 := by nlinarith
  have hS_pos : 0 < S := lt_trans h1e_pos hS_gt
  let b : Fin n → Fin (d + 1) → ℝ := fun v j => (q' v).ofLp j / Real.sqrt S
  have hb_norm : ∀ v, vecNormSq (b v) = ‖q' v‖ ^ 2 / S := by
    intro v
    unfold vecNormSq b
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [div_pow, Real.sq_sqrt (le_of_lt hS_pos), Real.norm_eq_abs, sq_abs]
  have hb_dist : ∀ u v, sqDist b u v = ‖q u - q v‖ ^ 2 / S := by
    intro u v
    unfold sqDist b
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    have hsub : (q' u).ofLp j - (q' v).ofLp j = (q u - q v).ofLp j := by
      change (q u).ofLp j - mq.ofLp j - ((q v).ofLp j - mq.ofLp j) = (q u).ofLp j - (q v).ofLp j
      ring
    rw [← sub_div, hsub, div_pow, Real.sq_sqrt (le_of_lt hS_pos), Real.norm_eq_abs, sq_abs]
  have hb_cent : IsCentred μ b := by
    intro j
    dsimp only [b]
    have h1 : ∑ v : Fin n, μ v * ((q' v).ofLp j / Real.sqrt S) =
        (∑ v : Fin n, μ v * (q' v).ofLp j) / Real.sqrt S := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun v _ => by ring)
    have h2 : ∑ v : Fin n, μ v * (q' v).ofLp j = (∑ v : Fin n, μ v • q' v).ofLp j := by simp
    rw [h1, h2, hq'_cent]
    simp
  obtain ⟨f, hf_norm, hf_dist, hf_cent⟩ := compress_embedding μ b
  have hf_unit : IsUnitEmbedding μ f := by
    refine ⟨hf_cent hb_cent, ?_⟩
    unfold normSq
    have h1 : ∑ v : Fin n, μ v * vecNormSq (f v) = S / S := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro v _
      rw [hf_norm v, hb_norm v]
      ring
    rw [h1, div_self (ne_of_gt hS_pos)]
  refine ⟨a', ρ', f, ha'_norm, fun v => ⟨hρ'_pos v, hρ'_lt2 v⟩, hf_unit, ?_, ?_⟩
  · intro w P hw hply q₀ hq₀
    let S₀ : Finset (Fin n) := Finset.univ.filter (fun v => ‖q₀ - a' v‖ < ρ' v)
    obtain ⟨y, hy⟩ := exists_stereoProj_in_open_caps_aux hd hx hq₀ (S := S₀)
      (fun v hv => (Finset.mem_filter.mp hv).2)
    have hsub : S₀ ⊆ Finset.univ.filter (fun v => dist y (c v) < r v) := by
      intro v hv
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ v, (hcap_lt v y).mpr (hy v hv)⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hw v)).trans (hply y)
  · intro u v huv
    have htouch := hadj u v huv
    have hru_rv : 0 < r u + r v := add_pos (hr u) (hr v)
    let z : EuclideanSpace ℝ (Fin d) :=
      (r v / (r u + r v)) • c u + (r u / (r u + r v)) • c v
    have hzu : dist z (c u) ≤ r u := by
      rw [dist_eq_norm]
      have hsub : z - c u = (r u / (r u + r v)) • (c v - c u) := by
        dsimp only [z]
        have h1 : r v / (r u + r v) - 1 = -(r u / (r u + r v)) := by
          field_simp [ne_of_gt hru_rv]; ring
        calc
          (r v / (r u + r v)) • c u + (r u / (r u + r v)) • c v - c u
              = (r v / (r u + r v) - 1) • c u + (r u / (r u + r v)) • c v := by module
          _ = (-(r u / (r u + r v))) • c u + (r u / (r u + r v)) • c v := by rw [h1]
          _ = (r u / (r u + r v)) • (c v - c u) := by module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hr u) hru_rv),
        ← dist_eq_norm, dist_comm]
      calc
        r u / (r u + r v) * dist (c u) (c v)
            ≤ r u / (r u + r v) * (r u + r v) :=
              mul_le_mul_of_nonneg_left htouch (le_of_lt (div_pos (hr u) hru_rv))
        _ = r u := div_mul_cancel₀ _ (ne_of_gt hru_rv)
    have hzv : dist z (c v) ≤ r v := by
      rw [dist_eq_norm]
      have hsub : z - c v = (r v / (r u + r v)) • (c u - c v) := by
        dsimp only [z]
        have h1 : r u / (r u + r v) - 1 = -(r v / (r u + r v)) := by
          field_simp [ne_of_gt hru_rv]; ring
        calc
          (r v / (r u + r v)) • c u + (r u / (r u + r v)) • c v - c v
              = (r v / (r u + r v)) • c u + (r u / (r u + r v) - 1) • c v := by module
          _ = (r v / (r u + r v)) • c u + (-(r v / (r u + r v))) • c v := by rw [h1]
          _ = (r v / (r u + r v)) • (c u - c v) := by module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hr v) hru_rv), ← dist_eq_norm]
      calc
        r v / (r u + r v) * dist (c u) (c v)
            ≤ r v / (r u + r v) * (r u + r v) :=
              mul_le_mul_of_nonneg_left htouch (le_of_lt (div_pos (hr v) hru_rv))
        _ = r v := div_mul_cancel₀ _ (ne_of_gt hru_rv)
    let qz := mobiusMap x (stereoProj z)
    have hqz_u : ‖qz - a' u‖ ≤ ρ' u := (hcap_le u z).mp hzu
    have hqz_v : ‖qz - a' v‖ ≤ ρ' v := (hcap_le v z).mp hzv
    have hqu_u : ‖q u - a' u‖ < ρ' u := (hcap_lt u (c u)).mp (by simpa using hr u)
    have hqv_v : ‖q v - a' v‖ < ρ' v := (hcap_lt v (c v)).mp (by simpa using hr v)
    have hq_dist : ‖q u - q v‖ ≤ 2 * ρ' u + 2 * ρ' v := by
      have h1 : ‖q u - qz‖ ≤ 2 * ρ' u := by
        calc
          ‖q u - qz‖ = ‖(q u - a' u) - (qz - a' u)‖ := by congr 1; abel
          _ ≤ ‖q u - a' u‖ + ‖qz - a' u‖ := norm_sub_le _ _
          _ ≤ 2 * ρ' u := by linarith
      have h2 : ‖qz - q v‖ ≤ 2 * ρ' v := by
        calc
          ‖qz - q v‖ = ‖(qz - a' v) - (q v - a' v)‖ := by congr 1; abel
          _ ≤ ‖qz - a' v‖ + ‖q v - a' v‖ := norm_sub_le _ _
          _ ≤ 2 * ρ' v := by linarith
      calc
        ‖q u - q v‖ = ‖(q u - qz) + (qz - q v)‖ := by congr 1; abel
        _ ≤ ‖q u - qz‖ + ‖qz - q v‖ := norm_add_le _ _
        _ ≤ 2 * ρ' u + 2 * ρ' v := by linarith
    have hq_sq : ‖q u - q v‖ ^ 2 ≤ 8 * ((ρ' u) ^ 2 + (ρ' v) ^ 2) := by
      have h1 : ‖q u - q v‖ ^ 2 ≤ (2 * ρ' u + 2 * ρ' v) ^ 2 := by
        nlinarith [norm_nonneg (q u - q v), hρ'_pos u, hρ'_pos v]
      nlinarith [sq_nonneg (ρ' u - ρ' v)]
    rw [hf_dist u v, hb_dist u v]
    calc
      ‖q u - q v‖ ^ 2 / S ≤ (8 * ((ρ' u) ^ 2 + (ρ' v) ^ 2)) / S :=
        div_le_div_of_nonneg_right hq_sq (le_of_lt hS_pos)
      _ ≤ (8 * ((ρ' u) ^ 2 + (ρ' v) ^ 2)) / (1 - ε ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) h1e_pos (le_of_lt hS_gt)
      _ = (8 / (1 - ε ^ 2)) * ((ρ' u) ^ 2 + (ρ' v) ^ 2) := by ring

private theorem ballGraph_invDeg_ply_le_one_aux {n d : ℕ} {Γ : SimpleGraph (Fin n)}
    {c : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    (hadj : ∀ u v, Γ.Adj u v ↔ u ≠ v ∧ dist (c u) (c v) ≤ r u + r v)
    (y : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ Finset.univ.filter (fun v => dist y (c v) < r v),
      (1 : ℝ) / ((deg Γ v : ℝ) + 1)) ≤ 1 := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun v => dist y (c v) < r v)
  by_cases hS : S.Nonempty
  · have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
    have hdeg_ge : ∀ v ∈ S, (S.card : ℝ) ≤ (deg Γ v : ℝ) + 1 := by
      intro v hv
      have hsub : S.erase v ⊆ Finset.univ.filter (fun u => Γ.Adj v u) := by
        intro u hu
        rw [Finset.mem_erase] at hu
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ u, (hadj v u).mpr ⟨hu.1.symm, ?_⟩⟩
        have hv' := (Finset.mem_filter.mp hv).2
        have hu' := (Finset.mem_filter.mp hu.2).2
        have htri : dist (c v) (c u) ≤ dist (c v) y + dist y (c u) := dist_triangle _ _ _
        rw [dist_comm (c v) y] at htri
        linarith
      have hcard_le : (S.erase v).card ≤ deg Γ v := Finset.card_le_card hsub
      have herase : (S.erase v).card + 1 = S.card := Finset.card_erase_add_one hv
      exact_mod_cast (by omega : S.card ≤ deg Γ v + 1)
    calc
      ∑ v ∈ S, (1 : ℝ) / ((deg Γ v : ℝ) + 1)
          ≤ ∑ _v ∈ S, (1 : ℝ) / (S.card : ℝ) :=
            Finset.sum_le_sum (fun v hv => one_div_le_one_div_of_le hcard_pos (hdeg_ge v hv))
      _ = (S.card : ℝ) * ((1 : ℝ) / (S.card : ℝ)) := by simp
      _ = 1 := mul_one_div_cancel (ne_of_gt hcard_pos)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    change ∑ v ∈ S, (1 : ℝ) / ((deg Γ v : ℝ) + 1) ≤ 1
    rw [hS, Finset.sum_empty]
    norm_num

private theorem cap_const_rpow_le_aux {d : ℕ} (hd : 2 ≤ d) :
    (32 * (32 : ℝ) ^ d) ^ ((2 : ℝ) / d) ≤ 32768 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h2d_le1 : (2 : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd)
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  have h1 : (32 : ℝ) ^ ((2 : ℝ) / d) ≤ 32 := by
    calc
      (32 : ℝ) ^ ((2 : ℝ) / d) ≤ (32 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h2d_le1
      _ = 32 := Real.rpow_one 32
  have h2 : ((32 : ℝ) ^ d) ^ ((2 : ℝ) / d) = 1024 := by
    rw [← Real.rpow_natCast (32 : ℝ) d, ← Real.rpow_mul (by norm_num)]
    have hexp : (d : ℝ) * ((2 : ℝ) / d) = 2 := mul_div_cancel₀ 2 (ne_of_gt hd_pos)
    rw [hexp, Real.rpow_two]
    norm_num
  rw [h2]
  linarith

private theorem weighted_amgm_two_aux {d : ℕ} (hd : 2 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ ((2 : ℝ) / d) * b ^ (1 - (2 : ℝ) / d) ≤
      ((2 : ℝ) / d) * a + (1 - (2 : ℝ) / d) * b := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hw1 : 0 ≤ (2 : ℝ) / d := by positivity
  have hw2 : 0 ≤ 1 - (2 : ℝ) / d := by
    have : (2 : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd)
    linarith
  exact Real.geom_mean_le_arith_mean2_weighted hw1 hw2 ha hb (by ring)

/-- Hereditary degree-weighted `γ_∞` bound on any induced subgraph `Γ.comap ι` of a ball
graph in `ℝ^d` (`2 ≤ d`, `4 ≤ n`) for ANY reweighted measure `μ ≤ 2 π` (`π` uniform):
with `w(v) = (deg_Γ(v) + 1)^{-2/d}` and `c'(i) = w(ι i) μ(i) / π(ι i)`,
`γ_∞(Γ.comap ι, μ, c') ≤ 1048576 · n^{1 - 2/d}`. -/
private theorem ballGraph_gammaInfty_degWeighted_sub_le {n k d : ℕ}
    (hn : 4 ≤ n) (hd2 : 2 ≤ d)
    {Γ : SimpleGraph (Fin n)} (hball : IsBallGraph d Γ)
    {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ))
    (ι : Fin k ↪ Fin n) (μ : ProbMeasure k)
    (hμ : ∀ i : Fin k, μ i ≤ 2 * π (ι i)) :
    let w : Fin n → ℝ := fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d)
    let c' : Fin k → ℝ := fun i => w (ι i) * μ i / π (ι i)
    have hc' : ∀ i : Fin k, 0 < c' i := fun i =>
      div_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (μ.pos i)) (π.pos (ι i))
    gammaInfty (bidirectedDigraph (Γ.comap ι)) μ (vertexCostCapacities _ c' hc') ≤
      1048576 * (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
  classical
  intro w c' hc'
  let H := Γ.comap ι
  obtain ⟨hd1, c, r, hr, hadj⟩ := hball.comap ι
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_pos_nat : 0 < k := μ.pos_n
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos_nat
  have hk_le_n : k ≤ n := by
    have := Fintype.card_le_of_injective ι ι.injective
    simpa using this
  have h1m2d_nn : 0 ≤ 1 - (2 : ℝ) / d := by
    have : (2 : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd2)
    linarith
  have hμ_le_2n : ∀ i : Fin k, μ i ≤ 2 / (n : ℝ) := fun i => by
    have h1 := hμ i
    rw [hπ (ι i)] at h1
    linarith [show (2 : ℝ) * (1 / (n : ℝ)) = 2 / (n : ℝ) by ring]
  have hμ_le_half : ∀ i : Fin k, μ i ≤ 1 / 2 := fun i => by
    have h1 := hμ_le_2n i
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : 2 / (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
    linarith
  let wH : Fin k → ℝ := fun i => ((deg H i : ℝ) + 1) ^ (-(2 : ℝ) / d)
  have hc'_le_2wH : ∀ i : Fin k, c' i ≤ 2 * wH i := by
    intro i
    have hrat : μ i / π (ι i) ≤ 2 := (div_le_iff₀ (π.pos (ι i))).mpr (by linarith [hμ i])
    have hw_le : w (ι i) ≤ wH i := by
      dsimp only [w, wH]
      have hdeg : (deg H i : ℝ) + 1 ≤ (deg Γ (ι i) : ℝ) + 1 := by
        have h1 : deg H i ≤ deg Γ (ι i) := deg_comap_le Γ ι i
        have h2 : (deg H i : ℝ) ≤ (deg Γ (ι i) : ℝ) := by exact_mod_cast h1
        linarith
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hdeg
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hd_pos))
    have hrew : c' i = w (ι i) * (μ i / π (ι i)) := by dsimp only [c']; ring
    rw [hrew]
    have h1 := mul_le_mul hw_le hrat (div_nonneg (le_of_lt (μ.pos i)) (le_of_lt (π.pos (ι i))))
      (Real.rpow_nonneg (by positivity) _)
    linarith
  by_cases hfiber : ∀ q₀ : EuclideanSpace ℝ (Fin d),
      (∑ i ∈ Finset.univ.filter (fun i => c i = q₀), μ i) ≤ 1 / 2
  · apply le_of_forall_pos_le_add
    intro η hη
    set K : ℝ := 1048576 * (n : ℝ) ^ (1 - (2 : ℝ) / d)
    have hK_pos : 0 < K := by positivity
    set ε : ℝ := Real.sqrt (min (1 / 2) (η / (2 * K + η)))
    have hεsq_pos : 0 < min (1 / 2) (η / (2 * K + η)) :=
      lt_min (by norm_num) (div_pos hη (by linarith))
    have hε0 : 0 < ε := Real.sqrt_pos.mpr hεsq_pos
    have hεsq_eq : ε ^ 2 = min (1 / 2) (η / (2 * K + η)) := Real.sq_sqrt (le_of_lt hεsq_pos)
    have hεsq_le_half : ε ^ 2 ≤ 1 / 2 := by rw [hεsq_eq]; exact min_le_left _ _
    have hε1 : ε < 1 := by nlinarith
    obtain ⟨a', ρ', f, ha'_norm, hρ'_bds, hf_unit, hply_S, hedge⟩ :=
      exists_spherical_cap_embedding_aux hd1 μ c r hr (fun u v huv => ((hadj u v).mp huv).2)
        hfiber hε0 hε1
    let D : Fin k → ℝ := fun i => (deg H i : ℝ) + 1
    have hD_pos : ∀ i, 0 < D i := fun i => by dsimp only [D]; positivity
    set Cd : ℝ := 32 * (32 : ℝ) ^ d
    have hCd_pos : 0 < Cd := by positivity
    have hpack : ∑ i : Fin k, (1 / D i) * (ρ' i) ^ d ≤ Cd := by
      have h1 := radialCone_weighted_cap_bound_full ha'_norm
        (fun i => (hρ'_bds i).1) (fun i => le_of_lt (hρ'_bds i).2)
        (w := fun i => 1 / D i) (fun i => le_of_lt (one_div_pos.mpr (hD_pos i)))
        zero_le_one (fun q₀ hq₀ => hply_S (fun i => 1 / D i) 1
          (fun i => le_of_lt (one_div_pos.mpr (hD_pos i)))
          (fun y => ballGraph_invDeg_ply_le_one_aux hadj y) q₀ hq₀)
      simpa [Cd] using h1
    have h1e_pos : 0 < 1 - ε ^ 2 := by linarith
    let y : Fin k → ℝ := fun i => (8 / (1 - ε ^ 2)) * (ρ' i) ^ 2
    have hy_feas : IsFeasibleDualPair H f y := by
      refine ⟨fun i => mul_nonneg (by positivity) (sq_nonneg _), fun u v huv => ?_⟩
      dsimp only [y]
      linarith [hedge u v huv]
    have hcost_le : embedCost (bidirectedDigraph H) (vertexCostCapacities _ c' hc') f ≤
        (32 / (1 - ε ^ 2)) * ∑ i : Fin k, wH i * (ρ' i) ^ 2 := by
      have h1 := embedCost_le_two_dualPair
        (isBidirectedOf_bidirectedDigraph H).adj_of_arc hc' hy_feas
      have h2 : 2 * ∑ i : Fin k, c' i * y i ≤
          (32 / (1 - ε ^ 2)) * ∑ i : Fin k, wH i * (ρ' i) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        dsimp only [y]
        have hmul := mul_le_mul_of_nonneg_right (hc'_le_2wH i)
          (show 0 ≤ (8 / (1 - ε ^ 2)) * (ρ' i) ^ 2 by positivity)
        linarith [show 2 * (2 * wH i * (8 / (1 - ε ^ 2) * (ρ' i) ^ 2)) =
          (32 / (1 - ε ^ 2)) * (wH i * (ρ' i) ^ 2) by ring]
      exact h1.trans h2
    -- 2-term weighted AM-GM on `Fin k`: `∑ wH_i (ρ'_i)² ≤ Cd^{2/d} k^{1 - 2/d}`.
    have hsum_le : ∑ i : Fin k, wH i * (ρ' i) ^ 2 ≤
        Cd ^ ((2 : ℝ) / d) * (k : ℝ) ^ (1 - (2 : ℝ) / d) := by
      have hden_pos : 0 < Cd ^ ((2 : ℝ) / d) * (k : ℝ) ^ (1 - (2 : ℝ) / d) := by positivity
      have hpt : ∀ i : Fin k,
          wH i * (ρ' i) ^ 2 / (Cd ^ ((2 : ℝ) / d) * (k : ℝ) ^ (1 - (2 : ℝ) / d)) ≤
            ((2 : ℝ) / d) * ((1 / D i) * (ρ' i) ^ d / Cd) +
            (1 - (2 : ℝ) / d) * (1 / (k : ℝ)) := by
        intro i
        have ha_nn : 0 ≤ (1 / D i) * (ρ' i) ^ d / Cd :=
          div_nonneg (mul_nonneg (le_of_lt (one_div_pos.mpr (hD_pos i)))
            (pow_nonneg (le_of_lt (hρ'_bds i).1) d)) (le_of_lt hCd_pos)
        have hb_nn : 0 ≤ (1 : ℝ) / (k : ℝ) := by positivity
        have h2 := weighted_amgm_two_aux hd2 ha_nn hb_nn
        have hlhs :
            ((1 / D i) * (ρ' i) ^ d / Cd) ^ ((2 : ℝ) / d) *
              ((1 : ℝ) / (k : ℝ)) ^ (1 - (2 : ℝ) / d) =
              wH i * (ρ' i) ^ 2 / (Cd ^ ((2 : ℝ) / d) * (k : ℝ) ^ (1 - (2 : ℝ) / d)) := by
          rw [Real.div_rpow (mul_nonneg (le_of_lt (one_div_pos.mpr (hD_pos i)))
              (pow_nonneg (le_of_lt (hρ'_bds i).1) d)) (le_of_lt hCd_pos),
            Real.mul_rpow (le_of_lt (one_div_pos.mpr (hD_pos i)))
              (pow_nonneg (le_of_lt (hρ'_bds i).1) d),
            one_div, Real.inv_rpow (le_of_lt (hD_pos i)),
            ← Real.rpow_neg (le_of_lt (hD_pos i)),
            ← Real.rpow_natCast (ρ' i) d, ← Real.rpow_mul (le_of_lt (hρ'_bds i).1),
            mul_div_cancel₀ 2 (ne_of_gt hd_pos), Real.rpow_two,
            Real.div_rpow zero_le_one (le_of_lt hk_pos), Real.one_rpow]
          have hneg : -((2 : ℝ) / d) = -(2 : ℝ) / d := by ring
          rw [hneg]
          change (wH i * (ρ' i) ^ 2 / Cd ^ ((2 : ℝ) / d)) * (1 / (k : ℝ) ^ (1 - (2 : ℝ) / d)) = _
          ring
        rwa [hlhs] at h2
      have hdiv_le1 :
          (∑ i : Fin k, wH i * (ρ' i) ^ 2) /
            (Cd ^ ((2 : ℝ) / d) * (k : ℝ) ^ (1 - (2 : ℝ) / d)) ≤ 1 := by
        calc
          (∑ i : Fin k, wH i * (ρ' i) ^ 2) /
              (Cd ^ ((2 : ℝ) / d) * (k : ℝ) ^ (1 - (2 : ℝ) / d))
              = ∑ i : Fin k, wH i * (ρ' i) ^ 2 /
                  (Cd ^ ((2 : ℝ) / d) * (k : ℝ) ^ (1 - (2 : ℝ) / d)) := Finset.sum_div _ _ _
          _ ≤ ∑ i : Fin k, (((2 : ℝ) / d) * ((1 / D i) * (ρ' i) ^ d / Cd) +
                (1 - (2 : ℝ) / d) * (1 / (k : ℝ))) :=
                Finset.sum_le_sum (fun i _ => hpt i)
          _ = ((2 : ℝ) / d) * ((∑ i : Fin k, (1 / D i) * (ρ' i) ^ d) / Cd) +
                (1 - (2 : ℝ) / d) * ((k : ℝ) * (1 / (k : ℝ))) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
                  Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
          _ ≤ ((2 : ℝ) / d) * (Cd / Cd) + (1 - (2 : ℝ) / d) * 1 := by
                rw [mul_one_div_cancel (ne_of_gt hk_pos)]
                have hdiv := div_le_div_of_nonneg_right hpack (le_of_lt hCd_pos)
                have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 2 / d)
                linarith
          _ = 1 := by rw [div_self (ne_of_gt hCd_pos)]; ring
      exact (div_le_one hden_pos).mp hdiv_le1
    have hk_rpow_le : (k : ℝ) ^ (1 - (2 : ℝ) / d) ≤ (n : ℝ) ^ (1 - (2 : ℝ) / d) :=
      Real.rpow_le_rpow (le_of_lt hk_pos) (by exact_mod_cast hk_le_n) h1m2d_nn
    have hCd_le : Cd ^ ((2 : ℝ) / d) ≤ 32768 := cap_const_rpow_le_aux hd2
    have hgam := gammaInfty_le_of_unit (bidirectedDigraph H) μ
      (vertexCostCapacities _ c' hc') hf_unit
    have hstep :
        gammaInfty (bidirectedDigraph H) μ (vertexCostCapacities _ c' hc') ≤ K / (1 - ε ^ 2) := by
      have h1 : ∑ i : Fin k, wH i * (ρ' i) ^ 2 ≤ 32768 * (n : ℝ) ^ (1 - (2 : ℝ) / d) :=
        hsum_le.trans (mul_le_mul hCd_le hk_rpow_le (Real.rpow_nonneg (le_of_lt hk_pos) _)
          (by norm_num))
      calc
        gammaInfty (bidirectedDigraph H) μ (vertexCostCapacities _ c' hc')
            ≤ (32 / (1 - ε ^ 2)) * ∑ i : Fin k, wH i * (ρ' i) ^ 2 := hgam.trans hcost_le
        _ ≤ (32 / (1 - ε ^ 2)) * (32768 * (n : ℝ) ^ (1 - (2 : ℝ) / d)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = K / (1 - ε ^ 2) := by dsimp only [K]; ring
    have hgap : K / (1 - ε ^ 2) ≤ K + η := by
      rw [div_le_iff₀ h1e_pos]
      have hε_bound : ε ^ 2 ≤ η / (2 * K + η) := by rw [hεsq_eq]; exact min_le_right _ _
      have h1 : ε ^ 2 * (2 * K + η) ≤ η := (le_div_iff₀ (by linarith)).mp hε_bound
      nlinarith
    exact hstep.trans hgap
  · -- Heavy center fiber `S₀ = {i | c i = q₀}` has `|S₀| > n / 4`; `cutIndicator μ {i₀}`
    -- cancels `μ i₀` in `c' i₀ * y i₀` identically!
    push Not at hfiber
    obtain ⟨q₀, hq₀⟩ := hfiber
    let S₀ : Finset (Fin k) := Finset.univ.filter (fun i => c i = q₀)
    have hS₀_card : (n : ℝ) / 4 < (S₀.card : ℝ) := by
      have hsum_le : ∑ i ∈ S₀, μ i ≤ (S₀.card : ℝ) * (2 / (n : ℝ)) := by
        calc
          ∑ i ∈ S₀, μ i ≤ ∑ _i ∈ S₀, (2 / (n : ℝ)) :=
            Finset.sum_le_sum (fun i _ => hμ_le_2n i)
          _ = (S₀.card : ℝ) * (2 / (n : ℝ)) := by simp
      have h1 : (1 / 2 : ℝ) < (S₀.card : ℝ) * (2 / (n : ℝ)) := lt_of_lt_of_le hq₀ hsum_le
      have h2 := (lt_div_iff₀ hn_pos).mp
        (by linarith [show (S₀.card : ℝ) * (2 / (n : ℝ)) = 2 * (S₀.card : ℝ) / (n : ℝ) by ring] :
          (1 / 2 : ℝ) < (2 * (S₀.card : ℝ)) / (n : ℝ))
      linarith
    have hS₀_ne : S₀.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; rw [hemp, Finset.card_empty] at hS₀_card; simp at hS₀_card; linarith
    obtain ⟨i₀, hi₀⟩ := hS₀_ne
    have hdeg_i₀ : (S₀.card : ℝ) ≤ (deg Γ (ι i₀) : ℝ) + 1 := by
      have hsub : S₀.erase i₀ ⊆ Finset.univ.filter (fun j => H.Adj i₀ j) := by
        intro j hj
        rw [Finset.mem_erase] at hj
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ j, (hadj i₀ j).mpr ⟨hj.1.symm, ?_⟩⟩
        rw [(Finset.mem_filter.mp hi₀).2, (Finset.mem_filter.mp hj.2).2, dist_self]
        linarith [hr i₀, hr j]
      have h1 : (S₀.erase i₀).card ≤ deg H i₀ := Finset.card_le_card hsub
      have h2 := Finset.card_erase_add_one hi₀
      have h3 : deg H i₀ ≤ deg Γ (ι i₀) := deg_comap_le Γ ι i₀
      exact_mod_cast (by omega : S₀.card ≤ deg Γ (ι i₀) + 1)
    set p₀ : ℝ := μ i₀
    have hp₀_pos : 0 < p₀ := μ.pos i₀
    have hp₀_le_half : p₀ ≤ 1 / 2 := hμ_le_half i₀
    have hq₀_ge_half : (1 / 2 : ℝ) ≤ 1 - p₀ := by linarith
    have hp_meas : μ.measure ({i₀} : Finset (Fin k)) = p₀ := by
      simp [ProbMeasure.measure, p₀]
    have hq_meas : μ.measure (({i₀} : Finset (Fin k))ᶜ) = 1 - p₀ := by
      rw [μ.measure_compl, hp_meas]
    have hp_pos : 0 < μ.measure ({i₀} : Finset (Fin k)) := by rw [hp_meas]; exact hp₀_pos
    have hq_pos : 0 < μ.measure (({i₀} : Finset (Fin k))ᶜ) := by rw [hq_meas]; linarith
    have hf0_unit : IsUnitEmbedding μ (cutIndicator μ {i₀}) := by
      refine ⟨isCentred_embed1D μ _ (cutIndicator1D_centred μ {i₀} hp_pos hq_pos), ?_⟩
      rw [cutIndicator, normSq_embed1D]
      exact cutIndicator1D_normSq μ {i₀} hp_pos hq_pos
    let y : Fin k → ℝ := fun i => 2 * vecNormSq (cutIndicator μ {i₀} i)
    have hy_feas : IsFeasibleDualPair H (cutIndicator μ {i₀}) y := by
      refine ⟨fun i => mul_nonneg (by norm_num) (vecNormSq_nonneg _), fun u v _ => ?_⟩
      dsimp only [y]
      unfold sqDist vecNormSq
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      nlinarith [sq_nonneg (cutIndicator μ {i₀} u j + cutIndicator μ {i₀} v j)]
    have hcost := (gammaInfty_le_of_unit (bidirectedDigraph H) μ
      (vertexCostCapacities _ c' hc') hf0_unit).trans
      (embedCost_le_two_dualPair (isBidirectedOf_bidirectedDigraph H).adj_of_arc hc' hy_feas)
    have hc'_eq : ∀ i : Fin k, c' i = (n : ℝ) * w (ι i) * μ i := fun i => by
      dsimp only [c']
      rw [hπ (ι i)]
      field_simp [ne_of_gt hn_pos]
    have hi0_norm : vecNormSq (cutIndicator μ {i₀} i₀) = (1 - p₀) / p₀ := by
      rw [cutIndicator, vecNormSq_embed1D μ.pos_n]
      simp only [cutIndicator1D, Finset.mem_singleton, ↓reduceIte, hp_meas, hq_meas]
      exact Real.sq_sqrt (div_nonneg (by linarith) (le_of_lt hp₀_pos))
    have hother_norm : ∀ i : Fin k, i ≠ i₀ →
        vecNormSq (cutIndicator μ {i₀} i) = p₀ / (1 - p₀) := by
      intro i hi
      rw [cutIndicator, vecNormSq_embed1D μ.pos_n]
      simp only [cutIndicator1D, Finset.mem_singleton, hi, ↓reduceIte, neg_sq, hp_meas, hq_meas]
      exact Real.sq_sqrt (div_nonneg (le_of_lt hp₀_pos) (by linarith))
    have hw_le1 : ∀ v : Fin n, w v ≤ 1 := fun v => by
      dsimp only [w]
      calc
        ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d) ≤ ((deg Γ v : ℝ) + 1) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) (deg Γ v)])
            (div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hd_pos))
        _ = 1 := Real.rpow_zero _
    have hw_i0_le : w (ι i₀) ≤ 4 * (n : ℝ) ^ (-(2 : ℝ) / d) := by
      dsimp only [w]
      have hge : (n : ℝ) / 4 ≤ (deg Γ (ι i₀) : ℝ) + 1 := by linarith
      have hexp : -(2 : ℝ) / d ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hd_pos)
      have h1 : ((deg Γ (ι i₀) : ℝ) + 1) ^ (-(2 : ℝ) / d) ≤ ((n : ℝ) / 4) ^ (-(2 : ℝ) / d) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hge hexp
      have h2 : ((n : ℝ) / 4) ^ (-(2 : ℝ) / d) =
          (4 : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (-(2 : ℝ) / d) := by
        rw [Real.div_rpow (le_of_lt hn_pos) (by norm_num)]
        have hneg : -(2 : ℝ) / d = -((2 : ℝ) / d) := by ring
        rw [hneg, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul, mul_comm]
      have h2d_le1 : (2 : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd2)
      have h3 : (4 : ℝ) ^ ((2 : ℝ) / d) ≤ 4 := by
        calc
          (4 : ℝ) ^ ((2 : ℝ) / d) ≤ (4 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h2d_le1
          _ = 4 := Real.rpow_one 4
      exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_right h3
        (Real.rpow_nonneg (le_of_lt hn_pos) _)))
    have hsum_cy : ∑ i : Fin k, c' i * y i ≤ 8 * (n : ℝ) ^ (1 - (2 : ℝ) / d) + 8 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hterm0 : c' i₀ * y i₀ ≤ 8 * (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
        rw [hc'_eq i₀]
        dsimp only [y]
        rw [hi0_norm]
        have hcancel : (n : ℝ) * w (ι i₀) * p₀ * (2 * ((1 - p₀) / p₀)) =
            2 * (n : ℝ) * w (ι i₀) * (1 - p₀) := by
          field_simp [ne_of_gt hp₀_pos]
        rw [hcancel]
        have h1 : 2 * (n : ℝ) * w (ι i₀) * (1 - p₀) ≤ 2 * (n : ℝ) * w (ι i₀) := by
          have hnn : 0 ≤ 2 * (n : ℝ) * w (ι i₀) :=
            mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
          nlinarith
        have h2 : 2 * (n : ℝ) * w (ι i₀) ≤ 2 * (n : ℝ) * (4 * (n : ℝ) ^ (-(2 : ℝ) / d)) :=
          mul_le_mul_of_nonneg_left hw_i0_le (by positivity)
        have hrpow : (n : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / d) = (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
          conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]
          congr 1; ring
        linarith [show 2 * (n : ℝ) * (4 * (n : ℝ) ^ (-(2 : ℝ) / d)) =
          8 * ((n : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / d)) by ring, hrpow]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, c' i * y i ≤ 8 := by
        have hpt : ∀ i ∈ Finset.univ.erase i₀, c' i * y i ≤ 8 * μ i := by
          intro i hi
          rw [hc'_eq i]
          dsimp only [y]
          rw [hother_norm i (Finset.ne_of_mem_erase hi)]
          have hrat : p₀ / (1 - p₀) ≤ 4 / (n : ℝ) := by
            rw [div_le_div_iff₀ (by linarith) hn_pos]
            have h1 := (le_div_iff₀ hn_pos).mp (hμ_le_2n i₀)
            nlinarith
          have hw1 : w (ι i) ≤ 1 := hw_le1 (ι i)
          have h1 : (n : ℝ) * w (ι i) * μ i * (2 * (p₀ / (1 - p₀))) ≤
              (n : ℝ) * 1 * μ i * (2 * (4 / (n : ℝ))) := by
            have hA : (n : ℝ) * w (ι i) * μ i ≤ (n : ℝ) * 1 * μ i := by
              have := mul_le_mul_of_nonneg_left hw1 (le_of_lt hn_pos)
              exact mul_le_mul_of_nonneg_right this (le_of_lt (μ.pos i))
            have hB : 2 * (p₀ / (1 - p₀)) ≤ 2 * (4 / (n : ℝ)) := by linarith
            exact mul_le_mul hA hB
              (mul_nonneg (by norm_num) (div_nonneg (le_of_lt hp₀_pos) (by linarith)))
              (mul_nonneg (mul_nonneg (le_of_lt hn_pos) zero_le_one) (le_of_lt (μ.pos i)))
          have h2 : (n : ℝ) * 1 * μ i * (2 * (4 / (n : ℝ))) = 8 * μ i := by
            field_simp [ne_of_gt hn_pos]; ring
          linarith
        calc
          ∑ i ∈ Finset.univ.erase i₀, c' i * y i
              ≤ ∑ i ∈ Finset.univ.erase i₀, 8 * μ i := Finset.sum_le_sum hpt
          _ = 8 * ∑ i ∈ Finset.univ.erase i₀, μ i := (Finset.mul_sum _ _ _).symm
          _ ≤ 8 * ∑ i : Fin k, μ i := by
                apply mul_le_mul_of_nonneg_left _ (by norm_num)
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun i _ _ => le_of_lt (μ.pos i))
          _ = 8 := by rw [μ.sum_eq_one, mul_one]
      linarith
    have hn_rpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - (2 : ℝ) / d) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) h1m2d_nn
    linarith

/-- **Balanced `γ_{5/3}` bound for ALL general ball graphs in `ℝ^d` (`2 ≤ d`, `4 ≤ n`,
NO ply bound, ZERO `d`-dependence!)**:
with degree-power vertex costs `w(v) = (deg_Γ(v) + 1)^{-2/d}` and uniform measure `π`,
`γ_{5/3}(G, π, w) ≤ 2097152 · n^{1 - 2/d}`. -/
theorem ballGraph_gamma_balanced_degPow_le {n m d : ℕ} (hn : 4 ≤ n) (hd2 : 2 ≤ d)
    {G : Digraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (hball : IsBallGraph d Γ) {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) :
    let w : Fin n → ℝ := fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d)
    have hw : ∀ v : Fin n, 0 < w v := fun v => Real.rpow_pos_of_pos (by positivity) _
    gammaKappa G π (vertexCostCapacities G w hw) (5 / 3) ≤
      2097152 * (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
  intro w hw
  have hpi_half : ∀ v : Fin n, π v ≤ 1 / 2 := fun v => by
    rw [hπ v]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
  have hlam_nn : 0 ≤ 1048576 * (n : ℝ) ^ (1 - (2 : ℝ) / d) := by positivity
  have htrans := gamma_balanced_le_two_of_hereditary_gammaInfty hbi π hpi_half hw hlam_nn
    (fun k ι μ hμ => ballGraph_gammaInfty_degWeighted_sub_le hn hd2 hball hπ ι μ hμ)
  exact htrans.trans_eq (by ring)

/-- **Dual vertex lengths and unified/ball-growing/Rademacher/padded-decomposition separators
for general ball graphs in ALL dimensions `2 ≤ d` (ZERO `d`-dependence!)**:
from any `κ`-balanced embedding `f` with `embedCost ≤ B` at degree-power costs
`w(v) = (deg_Γ(v) + 1)^{-2/d}` and any `0 < ξ`, finite Jensen/Hölder on `x ↦ x^{2/d}`
extracts edge-Lipschitz vertex lengths `ℓ` with
`∑_v ℓ(v) ≤ √(2 (B + ξ)) · n^{1/2 - 1/d} · (∑_v (deg_Γ(v) + 1))^{1/d}`
together with unconditional unified, `O(log n)` ball-growing, Rademacher, and
padded-decomposition separator guarantees. -/
theorem ballGraph_dualLength_and_unified_sep {n m k d : ℕ} (hd2 : 2 ≤ d)
    {G : Digraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (π : ProbMeasure n) {κ : ℝ} (hκ : 1 ≤ κ)
    {f : Fin n → Fin k → ℝ} (hf : IsBalanced π κ f)
    {B ξ : ℝ}
    (hB : embedCost G
      (vertexCostCapacities G
        (fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d))
        (fun v => Real.rpow_pos_of_pos (by positivity) _)) f ≤ B)
    (hξ : 0 < ξ) :
    let L_ub : ℝ :=
      Real.sqrt (2 * (B + ξ)) *
        (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) *
        (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d)
    ∃ ℓ : Fin n → ℝ,
      (∀ v : Fin n, 0 ≤ ℓ v) ∧
      (∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) ∧
      (∑ v : Fin n, ℓ v ≤ L_ub) ∧
      HasComponentSeparator Γ π (unifiedRoundingParam Γ π ℓ κ) (1 - 1 / (33554432 * κ)) ∧
      HasComponentSeparator Γ π (16 * Real.log ((n : ℝ) + 1) * L_ub) (1 - 1 / (33554432 * κ)) ∧
      HasComponentSeparator Γ π
        (196608 * (Real.sqrt (Real.log (2 + (n : ℝ))) + Real.sqrt κ) * L_ub)
        (1 - 1 / (33554432 * κ)) ∧
      (∀ β : ℝ, HasPaddedVertexDecomp Γ ℓ (1 / 8) β →
        HasComponentSeparator Γ π (8 * max 1 β * L_ub) (1 - 1 / (8 * κ))) := by
  intro L_ub
  let w : Fin n → ℝ := fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d)
  have hw : ∀ v : Fin n, 0 < w v := fun v => Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨ℓ, hℓ_nn, hℓ_lip, _, hℓ_sum⟩ := dualVertexLengths_of_embedCost hbi hw f hB hξ
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr π.pos_n
  have h2d_le1 : (2 : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd2)
  have hsum_inv_eq :
      ∑ v : Fin n, 1 / w v = ∑ v : Fin n, ((deg Γ v : ℝ) + 1) ^ ((2 : ℝ) / d) := by
    apply Finset.sum_congr rfl
    intro v _
    dsimp only [w]
    have hneg : -(2 : ℝ) / d = -((2 : ℝ) / d) := by ring
    rw [hneg, Real.rpow_neg (by positivity), one_div, inv_inv]
  have hsum_inv_le :
      ∑ v : Fin n, 1 / w v ≤
        (n : ℝ) ^ (1 - (2 : ℝ) / d) * (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((2 : ℝ) / d) := by
    rw [hsum_inv_eq]
    exact sum_rpow_le_of_le_one π.pos_n (by positivity) h2d_le1 (fun v => by positivity)
  have hSdeg_nn : 0 ≤ ∑ v : Fin n, ((deg Γ v : ℝ) + 1) :=
    Finset.sum_nonneg (fun v _ => by positivity)
  have hsqrt_inv :
      Real.sqrt (∑ v : Fin n, 1 / w v) ≤
        (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) *
          (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) := by
    calc
      Real.sqrt (∑ v : Fin n, 1 / w v)
          ≤ Real.sqrt ((n : ℝ) ^ (1 - (2 : ℝ) / d) *
              (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((2 : ℝ) / d)) :=
            Real.sqrt_le_sqrt hsum_inv_le
      _ = Real.sqrt ((n : ℝ) ^ (1 - (2 : ℝ) / d)) *
            Real.sqrt ((∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((2 : ℝ) / d)) :=
            Real.sqrt_mul (Real.rpow_nonneg (le_of_lt hn_pos) _) _
      _ = (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) *
            (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
              ← Real.rpow_mul (le_of_lt hn_pos), ← Real.rpow_mul hSdeg_nn]
            congr 1
            · congr 1; ring
            · congr 1; ring
  have hℓ_sum_ub : ∑ v : Fin n, ℓ v ≤ L_ub := by
    dsimp only [L_ub]
    have h1 := mul_le_mul_of_nonneg_left hsqrt_inv (Real.sqrt_nonneg (2 * (B + ξ)))
    linarith [show Real.sqrt (2 * (B + ξ)) *
      ((n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) *
        (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d)) =
      Real.sqrt (2 * (B + ξ)) *
        (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) *
        (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) by ring]
  have hUnif := unified_rounding_exists hbi π hκ hf hℓ_nn hℓ_lip
  have hRad := rademacher_componentSeparator_exists hbi π hκ hf hℓ_nn hℓ_lip
  have hBG_sep : HasComponentSeparator Γ π (16 * Real.log ((n : ℝ) + 1) * L_ub)
      (1 - 1 / (33554432 * κ)) := by
    obtain ⟨Z, hZc, hZcomp⟩ := hUnif
    have h1 : unifiedRoundingParam Γ π ℓ κ ≤ 16 * Real.log ((n : ℝ) + 1) * ∑ v : Fin n, ℓ v :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast π.pos_n
      exact Real.log_nonneg (by linarith)
    exact ⟨Z, (hZc.trans h1).trans (mul_le_mul_of_nonneg_left hℓ_sum_ub (by positivity)), hZcomp⟩
  have hRad_ub : HasComponentSeparator Γ π
      (196608 * (Real.sqrt (Real.log (2 + (n : ℝ))) + Real.sqrt κ) * L_ub)
      (1 - 1 / (33554432 * κ)) := by
    obtain ⟨Z, hZc, hZcomp⟩ := hRad
    have hdeg_le : ∀ u : Fin n, (deg Γ u : ℝ) ≤ (n : ℝ) := fun u => by
      have hcard : deg Γ u ≤ n := by
        unfold deg
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      exact_mod_cast hcard
    have hsum_rad :
        (∑ u : Fin n, ℓ u * Real.sqrt (Real.log (2 + (deg Γ u : ℝ)))) +
          Real.sqrt κ * ∑ u : Fin n, ℓ u ≤
        (Real.sqrt (Real.log (2 + (n : ℝ))) + Real.sqrt κ) * L_ub := by
      have h1 : ∑ u : Fin n, ℓ u * Real.sqrt (Real.log (2 + (deg Γ u : ℝ))) ≤
          Real.sqrt (Real.log (2 + (n : ℝ))) * ∑ u : Fin n, ℓ u := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro u _
        have hlog : Real.log (2 + (deg Γ u : ℝ)) ≤ Real.log (2 + (n : ℝ)) :=
          Real.log_le_log (by positivity) (by linarith [hdeg_le u])
        have hmul := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog) (hℓ_nn u)
        linarith [show Real.sqrt (Real.log (2 + (n : ℝ))) * ℓ u =
          ℓ u * Real.sqrt (Real.log (2 + (n : ℝ))) by ring]
      have h2 := mul_le_mul_of_nonneg_left hℓ_sum_ub
        (add_nonneg (Real.sqrt_nonneg (Real.log (2 + (n : ℝ)))) (Real.sqrt_nonneg κ))
      linarith
    have hscale :
        196608 * ((∑ u : Fin n, ℓ u * Real.sqrt (Real.log (2 + (deg Γ u : ℝ)))) +
          Real.sqrt κ * ∑ u : Fin n, ℓ u) ≤
        196608 * (Real.sqrt (Real.log (2 + (n : ℝ))) + Real.sqrt κ) * L_ub := by
      have := mul_le_mul_of_nonneg_left hsum_rad (by norm_num : (0 : ℝ) ≤ 196608)
      linarith [show 196608 * ((Real.sqrt (Real.log (2 + (n : ℝ))) + Real.sqrt κ) * L_ub) =
        196608 * (Real.sqrt (Real.log (2 + (n : ℝ))) + Real.sqrt κ) * L_ub by ring]
    exact ⟨Z, hZc.trans hscale, hZcomp⟩
  refine ⟨ℓ, hℓ_nn, hℓ_lip, hℓ_sum_ub, hUnif, hBG_sep, hRad_ub, fun β hpad => ?_⟩
  obtain ⟨Z, hZc, hZcomp⟩ :=
    paddedDecomp_plus_heavyBall_sep Γ π hκ hf.1.1 (by linarith [hf.1.2]) hf.2 hℓ_nn hℓ_lip hpad
  have hfac_nn : 0 ≤ 8 * max 1 β := by linarith [le_max_left (1 : ℝ) β]
  exact ⟨Z, hZc.trans (mul_le_mul_of_nonneg_left hℓ_sum_ub hfac_nn), hZcomp⟩

/-- **End-to-end balanced separator existence for ALL ball graphs in `ℝ^d` (`2 ≤ d`, `4 ≤ n`,
including `d = 2` disk graphs and `d = 3` 3D ball graphs, ZERO `d`-dependence!)**:
combines `ballGraph_gamma_balanced_degPow_le` with `ballGraph_dualLength_and_unified_sep`
to produce a `(5 / 3)`-balanced embedding `f` and edge-Lipschitz vertex lengths `ℓ` with
`∑_v ℓ(v) ≤ 4096 · (∑_v (deg_Γ(v) + 1))^{1/d} · n^{1 - 2/d}`,
directly feeding `unified_rounding_exists`, `O(log n)` ball-growing, Rademacher rounding,
and `paddedDecomp_plus_heavyBall_sep`. -/
theorem ballGraph_balanced_sep_exists {n m d : ℕ} (hn : 4 ≤ n) (hd2 : 2 ≤ d)
    {G : Digraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (hball : IsBallGraph d Γ) {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) :
    let L_bound : ℝ :=
      4096 * (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) *
        (n : ℝ) ^ (1 - (2 : ℝ) / d)
    ∃ (f : Fin n → Fin n → ℝ) (ℓ : Fin n → ℝ),
      IsBalanced π (5 / 3) f ∧
      (∀ v : Fin n, 0 ≤ ℓ v) ∧
      (∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) ∧
      (∑ v : Fin n, ℓ v ≤ L_bound) ∧
      HasComponentSeparator Γ π (unifiedRoundingParam Γ π ℓ (5 / 3))
        (1 - 1 / (33554432 * (5 / 3))) ∧
      HasComponentSeparator Γ π (16 * Real.log ((n : ℝ) + 1) * L_bound)
        (1 - 1 / (33554432 * (5 / 3))) ∧
      (∀ β : ℝ, HasPaddedVertexDecomp Γ ℓ (1 / 8) β →
        HasComponentSeparator Γ π (8 * max 1 β * L_bound) (1 - 1 / (8 * (5 / 3)))) := by
  intro L_bound
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let w : Fin n → ℝ := fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d)
  have hw : ∀ v : Fin n, 0 < w v := fun v => Real.rpow_pos_of_pos (by positivity) _
  let c := vertexCostCapacities G w hw
  have hgam := ballGraph_gamma_balanced_degPow_le hn hd2 hbi hball hπ
  set B0 : ℝ := 2097152 * (n : ℝ) ^ (1 - (2 : ℝ) / d)
  have hB0_pos : 0 < B0 := by positivity
  obtain ⟨f0, hf0⟩ := exists_balanced_five_thirds_uniform hn hπ
  have hS_ne : { r : ℝ | ∃ f : Fin n → Fin n → ℝ,
      IsBalanced π (5 / 3) f ∧ r = embedCost G c f }.Nonempty :=
    ⟨embedCost G c f0, f0, hf0, rfl⟩
  obtain ⟨r, ⟨f, hf_bal, rfl⟩, hr_lt⟩ :=
    exists_lt_of_csInf_lt hS_ne (show gammaKappa G π c (5 / 3) < 2 * B0 by linarith)
  obtain ⟨ℓ, hℓ_nn, hℓ_lip, hℓ_sum, hUnif, hBG, _, hPad⟩ :=
    ballGraph_dualLength_and_unified_sep hd2 hbi π (by norm_num : (1 : ℝ) ≤ 5 / 3)
      hf_bal (le_of_lt hr_lt) (show 0 < 2 * B0 by positivity)
  have hLub_eq :
      Real.sqrt (2 * (2 * B0 + 2 * B0)) *
        (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) *
        (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) = L_bound := by
    have hcoeff : 2 * (2 * B0 + 2 * B0) = (4096 : ℝ) ^ 2 * (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
      dsimp only [B0]; ring
    rw [hcoeff, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
      Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hn_pos)]
    have hexp : (1 - (2 : ℝ) / d) * (1 / 2 : ℝ) = (1 : ℝ) / 2 - (1 : ℝ) / d := by ring
    rw [hexp]
    have hprod_n :
        (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) * (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) =
          (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
      rw [← Real.rpow_add hn_pos]
      congr 1; ring
    dsimp only [L_bound]
    calc
      4096 * (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) * (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) *
          (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d)
          = 4096 * (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) *
              ((n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) * (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) := by
            ring
      _ = 4096 * (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) *
            (n : ℝ) ^ (1 - (2 : ℝ) / d) := by rw [hprod_n]
  rw [hLub_eq] at hℓ_sum hBG hPad
  exact ⟨f, ℓ, hf_bal, hℓ_nn, hℓ_lip, hℓ_sum, hUnif, hBG, hPad⟩

end BallGraphBalanced

/-! ## Section 5: Word-RAM Corollaries for `TSpectralSolve` -/

section WordRAMCorollaries

open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Word

private theorem sqrt_add_le_aux {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b), ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private theorem embedCost_vertexCost_le_mul_of_le {n m k : ℕ} (G : Digraph n m)
    {cV₁ cV₂ : Fin n → ℝ} (hcV₁ : ∀ v, 0 < cV₁ v) (hcV₂ : ∀ v, 0 < cV₂ v)
    {C : ℝ} (hC : 0 < C) (hle : ∀ v : Fin n, cV₁ v ≤ C * cV₂ v)
    (f : Fin n → Fin k → ℝ) :
    embedCost G (vertexCostCapacities G cV₁ hcV₁) f ≤
      C * embedCost G (vertexCostCapacities G cV₂ hcV₂) f := by
  apply embedCost_le
  intro z hz
  let z' : Fin m → ℝ := fun e => (1 / C) * z e
  have hz' : z' ∈ Circulations G (vertexCostCapacities G cV₂ hcV₂) :=
    { nonneg := fun e => mul_nonneg (by positivity) (hz.nonneg e)
      capE := fun _ => trivial
      balanced := fun v => by
        have hin : G.inFlow z' v = (1 / C) * G.inFlow z v := by
          unfold Digraph.inFlow z'
          rw [← Finset.mul_sum]
        have hout : G.outFlow z' v = (1 / C) * G.outFlow z v := by
          unfold Digraph.outFlow z'
          rw [← Finset.mul_sum]
        rw [hin, hout, hz.balanced v]
      capV := fun v => by
        change G.inFlow z' v ≤ cV₂ v
        have hin : G.inFlow z' v = (1 / C) * G.inFlow z v := by
          unfold Digraph.inFlow z'
          rw [← Finset.mul_sum]
        rw [hin]
        have hcap : G.inFlow z v ≤ cV₁ v := hz.capV v
        have h1 : (1 / C) * G.inFlow z v ≤ (1 / C) * (C * cV₂ v) :=
          mul_le_mul_of_nonneg_left (hcap.trans (hle v)) (by positivity)
        have h2 : (1 / C) * (C * cV₂ v) = cV₂ v := by field_simp [ne_of_gt hC]
        linarith }
  have hsum : ∑ e : Fin m, z e * sqDist f (G.tail e) (G.head e) =
      C * ∑ e : Fin m, z' e * sqDist f (G.tail e) (G.head e) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    dsimp only [z']
    field_simp [ne_of_gt hC]
  rw [hsum]
  exact mul_le_mul_of_nonneg_left (le_embedCost G (vertexCostCapacities G cV₂ hcV₂) f hz')
    (le_of_lt hC)

private theorem gammaKappa_vertexCost_le_mul_of_le {n m : ℕ} (G : Digraph n m)
    (π : ProbMeasure n) {cV₁ cV₂ : Fin n → ℝ}
    (hcV₁ : ∀ v, 0 < cV₁ v) (hcV₂ : ∀ v, 0 < cV₂ v)
    {C κ : ℝ} (hC : 0 < C) (hle : ∀ v : Fin n, cV₁ v ≤ C * cV₂ v)
    (hne : ∃ f₀ : Fin n → Fin n → ℝ, IsBalanced π κ f₀) :
    gammaKappa G π (vertexCostCapacities G cV₁ hcV₁) κ ≤
      C * gammaKappa G π (vertexCostCapacities G cV₂ hcV₂) κ := by
  let c₁ := vertexCostCapacities G cV₁ hcV₁
  let c₂ := vertexCostCapacities G cV₂ hcV₂
  obtain ⟨f₀, hf₀⟩ := hne
  have hS₂_ne : { r : ℝ | ∃ f : Fin n → Fin n → ℝ,
      IsBalanced π κ f ∧ r = embedCost G c₂ f }.Nonempty :=
    ⟨embedCost G c₂ f₀, f₀, hf₀, rfl⟩
  have hdiv_le : gammaKappa G π c₁ κ / C ≤ gammaKappa G π c₂ κ := by
    refine le_csInf hS₂_ne ?_
    rintro r ⟨f, hf, rfl⟩
    rw [div_le_iff₀ hC]
    have h1 := gammaKappa_le_of_balanced G π c₁ hf
    have h2 := embedCost_vertexCost_le_mul_of_le G hcV₁ hcV₂ hC hle f
    linarith
  exact ((div_le_iff₀ hC).mp hdiv_le).trans_eq (mul_comm _ _)

private theorem spectralSolve_kappa_five_thirds (x : SpectralSolveInput)
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3) :
    x.1.effKappa = 5 / 3 ∧
    8 * x.1.effKappa / (x.1.ε / 32) = 1280 / (3 * x.1.ε) ∧
    (1 : ℝ) ≤ 1280 / (3 * x.1.ε) ∧
    x.1.ε ≤ 1 ∧
    x.1.targetGamma x.2 =
      gammaKappa x.1.toDigraph (x.1.toMeasure x.2) (x.1.toCapacities x.2) (5 / 3) := by
  have heff : x.1.effKappa = 5 / 3 := by
    unfold DirectedSpectralData.effKappa
    rw [if_neg hk, hκ]
  have hε_pos : 0 < x.1.ε := x.2.eps_pos_real
  have hε_le1 : x.1.ε ≤ 1 := by
    unfold DirectedSpectralData.ε
    exact (div_le_one x.2.U_pos_real).mpr (by exact_mod_cast x.2.eps_le)
  have hrew : 8 * x.1.effKappa / (x.1.ε / 32) = 1280 / (3 * x.1.ε) := by
    rw [heff]; field_simp [ne_of_gt hε_pos]; ring
  have hge1 : (1 : ℝ) ≤ 1280 / (3 * x.1.ε) := by
    rw [one_le_div (by positivity : (0 : ℝ) < 3 * x.1.ε)]
    linarith
  have htg : x.1.targetGamma x.2 =
      gammaKappa x.1.toDigraph (x.1.toMeasure x.2) (x.1.toCapacities x.2) (5 / 3) := by
    unfold DirectedSpectralData.targetGamma
    rw [if_neg hk, hκ]
  exact ⟨heff, hrew, hge1, hε_le1, htg⟩

/-- **Hereditary average-distortion-`D` line-embeddable separator guarantee for
`SpectralSolveInput.accepts`** (covering `K_h^{(1)}`-induced-minor-free graphs at
`D = O(log h)` and arbitrary future average-distortion line-embeddable classes):
on a bidirected graph `(G, Γ)` with inverse-degree capacities
`c = vertexCostCapacities G (invDegCost n Γ) _`, `∀ v, π v ≤ 1 / 2`, and `κ = 5 / 3`,
the normalized rational embedding `f` returned by `TSpectralSolve` admits edge-Lipschitz
dual vertex lengths `ℓ` of total weight
`≤ (6 D h / c₀ + 2 √(δ / n)) · √(∑_v (deg_Γ(v) + 1))`
and delivers the unified, `O(log n)` ball-growing, Rademacher, and padded-decomposition
`O(max 1 β · (D h / c₀ + √(δ / n)) · √(2 m + n))` component separators. -/
theorem accepts_invDeg_lineAvgDistortion_sep (x : SpectralSolveInput) (y : Output)
    (hacc : SpectralSolveInput.accepts x y)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hpi : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v ≤ 1 / 2)
    (hc : x.1.toCapacities x.2 =
      vertexCostCapacities x.1.toDigraph (invDegCost x.1.n Γ)
        (invDegCost_pos Γ (x.1.toMeasure x.2).pos_n))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3)
    {c₀ h D : ℝ} (hc₀ : 0 < c₀) (hh : 0 < h) (hD : 0 < D)
    (hhered : ∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * (x.1.toMeasure x.2) (ι i)) →
      (Γ.comap ι).Connected →
      let c' : Fin k → ℝ := fun i => invDegCost x.1.n Γ (ι i) * μ i / (x.1.toMeasure x.2) (ι i)
      (∀ i : Fin k, (deg (Γ.comap ι) i : ℝ) * c' i ≤ 2 * (x.1.n : ℝ)) →
      ∃ (ℓ g : Fin k → ℝ),
        (∀ i : Fin k, 0 ≤ ℓ i) ∧
        ∑ i : Fin k, c' i * (ℓ i) ^ 2 ≤ 1 ∧
        c₀ / (h * Real.sqrt (2 * (x.1.n : ℝ))) ≤ avgVertexDist (Γ.comap ι) μ ℓ ∧
        IsEdgeVertexLip (Γ.comap ι) ℓ g ∧
        avgVertexDist (Γ.comap ι) μ ℓ / D ≤ lineSpread μ g) :
    let π := x.1.toMeasure x.2
    let f : Fin x.1.n → Fin (Output.embedDim y) → ℝ := normalizeEmbed π (Output.embedding y)
    let κ_out : ℝ := 1280 / (3 * x.1.ε)
    let L_ub : ℝ :=
      (6 * D * h / c₀ + 2 * Real.sqrt (x.1.δ / (x.1.n : ℝ))) *
        Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1))
    ∃ ℓ : Fin x.1.n → ℝ,
      (∀ v : Fin x.1.n, 0 ≤ ℓ v) ∧
      (∀ u v : Fin x.1.n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) ∧
      (∑ v : Fin x.1.n, ℓ v ≤ L_ub) ∧
      HasComponentSeparator Γ π (unifiedRoundingParam Γ π ℓ κ_out)
        (1 - 1 / (33554432 * κ_out)) ∧
      HasComponentSeparator Γ π (16 * Real.log ((x.1.n : ℝ) + 1) * L_ub)
        (1 - 1 / (33554432 * κ_out)) ∧
      HasComponentSeparator Γ π
        (196608 * (Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub)
        (1 - 1 / (33554432 * κ_out)) ∧
      (∀ β : ℝ, HasPaddedVertexDecomp Γ ℓ (1 / 8) β →
        HasComponentSeparator Γ π (8 * max 1 β * L_ub) (1 - 1 / (8 * κ_out))) := by
  dsimp only
  set G := x.1.toDigraph
  set π := x.1.toMeasure x.2
  set f : Fin x.1.n → Fin (Output.embedDim y) → ℝ := normalizeEmbed π (Output.embedding y)
  set κ_out : ℝ := 1280 / (3 * x.1.ε)
  set L_ub : ℝ :=
    (6 * D * h / c₀ + 2 * Real.sqrt (x.1.δ / (x.1.n : ℝ))) *
      Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1))
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := Nat.cast_pos.mpr π.pos_n
  obtain ⟨_, hκ_eq, hκ_ge1, hε_le1, htg⟩ := spectralSolve_kappa_five_thirds x hk hκ
  obtain ⟨_, _, _, _, _, _, hf_bal_raw, hcost_hat, hhat_le⟩ := hacc
  have hf_bal : IsBalanced π κ_out f := by rwa [hκ_eq] at hf_bal_raw
  have hgam := gamma_balanced_invDeg_of_lineAvgDistortion hbi π hpi hc₀ hh hD hhered
  have hcost_c :
      embedCost G (vertexCostCapacities G (invDegCost x.1.n Γ) (invDegCost_pos Γ π.pos_n)) f ≤
        16 * D ^ 2 * h ^ 2 * (x.1.n : ℝ) / c₀ ^ 2 + x.1.δ := by
    have h1 : embedCost G (x.1.toCapacities x.2) f ≤
        (1 + x.1.ε) * gammaKappa G π (x.1.toCapacities x.2) (5 / 3) + x.1.δ := by
      have := hcost_hat.trans hhat_le
      rwa [htg] at this
    rw [hc] at h1
    change embedCost G (vertexCostCapacities G (invDegCost x.1.n Γ) (invDegCost_pos Γ π.pos_n)) f ≤
      (1 + x.1.ε) * gammaKappa G π
        (vertexCostCapacities G (invDegCost x.1.n Γ) (invDegCost_pos Γ π.pos_n)) (5 / 3) +
        x.1.δ at h1
    have hgam_nn : 0 ≤ gammaKappa G π
        (vertexCostCapacities G (invDegCost x.1.n Γ) (invDegCost_pos Γ π.pos_n)) (5 / 3) := by
      have := x.2.targetGamma_nonneg
      rw [htg, hc] at this
      exact this
    have hmul : (1 + x.1.ε) * gammaKappa G π
        (vertexCostCapacities G (invDegCost x.1.n Γ) (invDegCost_pos Γ π.pos_n)) (5 / 3) ≤
        2 * (8 * D ^ 2 * h ^ 2 * (x.1.n : ℝ) / c₀ ^ 2) :=
      mul_le_mul (by linarith) hgam hgam_nn (by norm_num)
    linarith [show 2 * (8 * D ^ 2 * h ^ 2 * (x.1.n : ℝ) / c₀ ^ 2) =
      16 * D ^ 2 * h ^ 2 * (x.1.n : ℝ) / c₀ ^ 2 by ring]
  have hδ_pos : 0 < x.1.δ := x.2.delta_pos_real
  set B : ℝ := 16 * D ^ 2 * h ^ 2 * (x.1.n : ℝ) / c₀ ^ 2 + x.1.δ
  obtain ⟨ℓ, hℓ_nn, hℓ_lip, hℓ_sum, hUnif, hBG, _, hRad_ub, hPad⟩ :=
    hereditary_lineAvgDistortion_dualLength_and_sep hbi π hκ_ge1 hf_bal hcost_c hδ_pos
  have hL_le :
      Real.sqrt (2 * (B + x.1.δ)) *
        Real.sqrt ((∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) / (x.1.n : ℝ)) ≤ L_ub := by
    have hsum_nn : 0 ≤ ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) :=
      Finset.sum_nonneg (fun v _ => by positivity)
    have harg : 2 * (B + x.1.δ) ≤ (6 * D * h / c₀) ^ 2 * (x.1.n : ℝ) + 4 * x.1.δ := by
      dsimp only [B]
      have hnn : 0 ≤ D ^ 2 * h ^ 2 * (x.1.n : ℝ) / c₀ ^ 2 := by positivity
      linarith [show (6 * D * h / c₀) ^ 2 * (x.1.n : ℝ) =
        36 * (D ^ 2 * h ^ 2 * (x.1.n : ℝ) / c₀ ^ 2) by ring,
        show 2 * (16 * D ^ 2 * h ^ 2 * (x.1.n : ℝ) / c₀ ^ 2 + x.1.δ + x.1.δ) =
        32 * (D ^ 2 * h ^ 2 * (x.1.n : ℝ) / c₀ ^ 2) + 4 * x.1.δ by ring]
    have hsqrt1 : Real.sqrt (2 * (B + x.1.δ)) ≤
        (6 * D * h / c₀) * Real.sqrt (x.1.n : ℝ) + 2 * Real.sqrt x.1.δ := by
      calc
        Real.sqrt (2 * (B + x.1.δ))
            ≤ Real.sqrt ((6 * D * h / c₀) ^ 2 * (x.1.n : ℝ) + 4 * x.1.δ) :=
              Real.sqrt_le_sqrt harg
        _ ≤ Real.sqrt ((6 * D * h / c₀) ^ 2 * (x.1.n : ℝ)) + Real.sqrt (4 * x.1.δ) :=
              sqrt_add_le_aux (by positivity) (by positivity)
        _ = (6 * D * h / c₀) * Real.sqrt (x.1.n : ℝ) + 2 * Real.sqrt x.1.δ := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
                Real.sqrt_mul (by norm_num),
                show Real.sqrt 4 = 2 by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hprod_eq :
        ((6 * D * h / c₀) * Real.sqrt (x.1.n : ℝ) + 2 * Real.sqrt x.1.δ) *
          Real.sqrt ((∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) / (x.1.n : ℝ)) = L_ub := by
      dsimp only [L_ub]
      rw [Real.sqrt_div hsum_nn (x.1.n : ℝ), Real.sqrt_div (le_of_lt hδ_pos) (x.1.n : ℝ)]
      have hsn_ne : Real.sqrt (x.1.n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
      field_simp [hsn_ne]
    exact (mul_le_mul_of_nonneg_right hsqrt1 (Real.sqrt_nonneg _)).trans_eq hprod_eq
  have hlog_nn : 0 ≤ Real.log ((x.1.n : ℝ) + 1) := by
    have hn1 : (1 : ℝ) ≤ (x.1.n : ℝ) := by exact_mod_cast π.pos_n
    exact Real.log_nonneg (by linarith)
  refine ⟨ℓ, hℓ_nn, hℓ_lip, hℓ_sum.trans hL_le, hUnif, ?_, ?_, fun β hpad => ?_⟩
  · obtain ⟨Z, hZc, hZcomp⟩ := hBG
    exact ⟨Z, hZc.trans (mul_le_mul_of_nonneg_left hL_le (by positivity)), hZcomp⟩
  · obtain ⟨Z, hZc, hZcomp⟩ := hRad_ub
    exact ⟨Z, hZc.trans (mul_le_mul_of_nonneg_left hL_le
      (mul_nonneg (by norm_num) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))), hZcomp⟩
  · obtain ⟨Z, hZc, hZcomp⟩ := hPad β hpad
    have hfac_nn : 0 ≤ 8 * max 1 β := by linarith [le_max_left (1 : ℝ) β]
    exact ⟨Z, hZc.trans (mul_le_mul_of_nonneg_left hL_le hfac_nn), hZcomp⟩

/-- **Word-RAM `TSpectralSolve` corollary for hereditary average-distortion-`D` line-embeddable
classes** (including `K_h^{(1)}`-induced-minor-free graphs at `D = O(log h)`):
running `tSpectralSolve` at inverse-degree capacities `invDegCost n Γ` and `κ = 5 / 3` yields
a rational embedding whose dual vertex lengths achieve `∑ ℓ ≤ (6 D h / c₀ + 2 √(δ / n)) √(2m + n)`
and the unified, `O(log n)` ball-growing, Rademacher, and padded-decomposition separator bounds. -/
theorem tSpectralSolve_invDeg_lineAvgDistortion_sep (a : ℕ) (h : TSpectralSolve a) :
    SolvesNearLinearMC SpectralSolveInput (fun x y =>
      SpectralSolveInput.accepts x y ∧
      ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v ≤ 1 / 2) →
        x.1.toCapacities x.2 =
          vertexCostCapacities x.1.toDigraph (invDegCost x.1.n Γ)
            (invDegCost_pos Γ (x.1.toMeasure x.2).pos_n) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {c₀ h_param D : ℝ}, 0 < c₀ → 0 < h_param → 0 < D →
          (∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
            (∀ i : Fin k, μ i ≤ 2 * (x.1.toMeasure x.2) (ι i)) →
            (Γ.comap ι).Connected →
            let c' : Fin k → ℝ :=
              fun i => invDegCost x.1.n Γ (ι i) * μ i / (x.1.toMeasure x.2) (ι i)
            (∀ i : Fin k, (deg (Γ.comap ι) i : ℝ) * c' i ≤ 2 * (x.1.n : ℝ)) →
            ∃ (ℓ g : Fin k → ℝ),
              (∀ i : Fin k, 0 ≤ ℓ i) ∧
              ∑ i : Fin k, c' i * (ℓ i) ^ 2 ≤ 1 ∧
              c₀ / (h_param * Real.sqrt (2 * (x.1.n : ℝ))) ≤ avgVertexDist (Γ.comap ι) μ ℓ ∧
              IsEdgeVertexLip (Γ.comap ι) ℓ g ∧
              avgVertexDist (Γ.comap ι) μ ℓ / D ≤ lineSpread μ g) →
          let π := x.1.toMeasure x.2
          let f : Fin x.1.n → Fin (Output.embedDim y) → ℝ :=
            normalizeEmbed π (Output.embedding y)
          let κ_out : ℝ := 1280 / (3 * x.1.ε)
          let L_ub : ℝ :=
            (6 * D * h_param / c₀ + 2 * Real.sqrt (x.1.δ / (x.1.n : ℝ))) *
              Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1))
          ∃ ℓ : Fin x.1.n → ℝ,
            (∀ v : Fin x.1.n, 0 ≤ ℓ v) ∧
            (∀ u v : Fin x.1.n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) ∧
            (∑ v : Fin x.1.n, ℓ v ≤ L_ub) ∧
            HasComponentSeparator Γ π (unifiedRoundingParam Γ π ℓ κ_out)
              (1 - 1 / (33554432 * κ_out)) ∧
            HasComponentSeparator Γ π (16 * Real.log ((x.1.n : ℝ) + 1) * L_ub)
              (1 - 1 / (33554432 * κ_out)) ∧
            HasComponentSeparator Γ π
              (196608 * (Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub)
              (1 - 1 / (33554432 * κ_out)) ∧
            (∀ β : ℝ, HasPaddedVertexDecomp Γ ℓ (1 / 8) β →
              HasComponentSeparator Γ π (8 * max 1 β * L_ub) (1 - 1 / (8 * κ_out)))) a :=
  h.mono (fun x y hacc =>
    ⟨hacc, fun {_Γ} hbi hpi hc hk hκ {_c₀ _h _D} hc₀ hh hD hhered =>
      accepts_invDeg_lineAvgDistortion_sep x y hacc hbi hpi hc hk hκ hc₀ hh hD hhered⟩)

/-- **General ball-graph separator guarantee for `SpectralSolveInput.accepts` with any
factor-2 rational approximation `cV` to `(deg_Γ(v) + 1)^{-2/d}` (`2 ≤ d`, `4 ≤ n`,
ZERO `d`-dependence!)**:
since rational grid approximations `cV(v) ∈ [w(v), 2 w(v)]` always exist for every `d ≥ 2`,
this connects the rational word-RAM solver `TSpectralSolve` to ALL `d ≥ 2` ball graphs
(including `d = 2` disk graphs and `d = 3` 3D ball graphs) with explicit dual length bound
`∑ ℓ ≤ (4096 n^{1 - 2/d} + 2 √δ n^{1/2 - 1/d}) (∑ (deg + 1))^{1/d}`. -/
theorem accepts_ballGraph_degPow_approx_sep (x : SpectralSolveInput) (y : Output)
    (hacc : SpectralSolveInput.accepts x y)
    {d : ℕ} (hn : 4 ≤ x.1.n) (hd2 : 2 ≤ d)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hball : IsBallGraph d Γ)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    {cV : Fin x.1.n → ℝ} (hcV : ∀ v : Fin x.1.n, 0 < cV v)
    (hcV_lo : ∀ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d) ≤ cV v)
    (hcV_hi : ∀ v : Fin x.1.n, cV v ≤ 2 * ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d))
    (hc : x.1.toCapacities x.2 = vertexCostCapacities x.1.toDigraph cV hcV)
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3) :
    let π := x.1.toMeasure x.2
    let f : Fin x.1.n → Fin (Output.embedDim y) → ℝ := normalizeEmbed π (Output.embedding y)
    let κ_out : ℝ := 1280 / (3 * x.1.ε)
    let L_ub : ℝ :=
      (4096 * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) +
        2 * Real.sqrt x.1.δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) *
        (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d)
    ∃ ℓ : Fin x.1.n → ℝ,
      (∀ v : Fin x.1.n, 0 ≤ ℓ v) ∧
      (∀ u v : Fin x.1.n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) ∧
      (∑ v : Fin x.1.n, ℓ v ≤ L_ub) ∧
      HasComponentSeparator Γ π (unifiedRoundingParam Γ π ℓ κ_out)
        (1 - 1 / (33554432 * κ_out)) ∧
      HasComponentSeparator Γ π (16 * Real.log ((x.1.n : ℝ) + 1) * L_ub)
        (1 - 1 / (33554432 * κ_out)) ∧
      HasComponentSeparator Γ π
        (196608 * (Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub)
        (1 - 1 / (33554432 * κ_out)) ∧
      (∀ β : ℝ, HasPaddedVertexDecomp Γ ℓ (1 / 8) β →
        HasComponentSeparator Γ π (8 * max 1 β * L_ub) (1 - 1 / (8 * κ_out))) := by
  dsimp only
  set G := x.1.toDigraph
  set π := x.1.toMeasure x.2
  set f : Fin x.1.n → Fin (Output.embedDim y) → ℝ := normalizeEmbed π (Output.embedding y)
  set κ_out : ℝ := 1280 / (3 * x.1.ε)
  set L_ub : ℝ :=
    (4096 * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) +
      2 * Real.sqrt x.1.δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) *
      (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d)
  let w : Fin x.1.n → ℝ := fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d)
  have hw : ∀ v : Fin x.1.n, 0 < w v := fun v => Real.rpow_pos_of_pos (by positivity) _
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by exact_mod_cast (by omega : 0 < x.1.n)
  have h2d_le1 : (2 : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd2)
  obtain ⟨_, hκ_eq, hκ_ge1, hε_le1, htg⟩ := spectralSolve_kappa_five_thirds x hk hκ
  obtain ⟨_, _, _, _, _, _, hf_bal_raw, hcost_hat, hhat_le⟩ := hacc
  have hf_bal : IsBalanced π κ_out f := by rwa [hκ_eq] at hf_bal_raw
  have hgam_w := ballGraph_gamma_balanced_degPow_le hn hd2 hbi hball hπ
  have hgam_cV : gammaKappa G π (vertexCostCapacities G cV hcV) (5 / 3) ≤
      4194304 * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) := by
    have h1 := gammaKappa_vertexCost_le_mul_of_le G π hcV hw (by norm_num : (0 : ℝ) < 2)
      hcV_hi (exists_balanced_five_thirds_uniform hn hπ)
    linarith
  have hcost_cV : embedCost G (vertexCostCapacities G cV hcV) f ≤
      8388608 * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) + x.1.δ := by
    have h1 : embedCost G (x.1.toCapacities x.2) f ≤
        (1 + x.1.ε) * gammaKappa G π (x.1.toCapacities x.2) (5 / 3) + x.1.δ := by
      have := hcost_hat.trans hhat_le
      rwa [htg] at this
    rw [hc] at h1
    change embedCost G (vertexCostCapacities G cV hcV) f ≤
      (1 + x.1.ε) * gammaKappa G π (vertexCostCapacities G cV hcV) (5 / 3) + x.1.δ at h1
    have hgam_nn : 0 ≤ gammaKappa G π (vertexCostCapacities G cV hcV) (5 / 3) := by
      have := x.2.targetGamma_nonneg
      rw [htg, hc] at this
      exact this
    have hmul := mul_le_mul (show 1 + x.1.ε ≤ 2 by linarith) hgam_cV hgam_nn (by norm_num)
    linarith
  have hδ_pos : 0 < x.1.δ := x.2.delta_pos_real
  set B : ℝ := 8388608 * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) + x.1.δ
  obtain ⟨ℓ, hℓ_nn, hℓ_lip, _, hℓ_sum⟩ :=
    dualVertexLengths_of_embedCost hbi hcV f hcost_cV hδ_pos
  have hinv_le : ∑ v : Fin x.1.n, 1 / cV v ≤
      (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) *
        (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((2 : ℝ) / d) := by
    have h1 : ∑ v : Fin x.1.n, 1 / cV v ≤ ∑ v : Fin x.1.n, 1 / w v :=
      Finset.sum_le_sum (fun v _ => one_div_le_one_div_of_le (hw v) (hcV_lo v))
    have h2 : ∑ v : Fin x.1.n, 1 / w v = ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ ((2 : ℝ) / d) := by
      apply Finset.sum_congr rfl
      intro v _
      dsimp only [w]
      have hneg : -(2 : ℝ) / d = -((2 : ℝ) / d) := by ring
      rw [hneg, Real.rpow_neg (by positivity), one_div, inv_inv]
    rw [h2] at h1
    exact h1.trans (sum_rpow_le_of_le_one π.pos_n (by positivity) h2d_le1 (fun v => by positivity))
  have hSdeg_nn : 0 ≤ ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) :=
    Finset.sum_nonneg (fun v _ => by positivity)
  have hsqrt_inv :
      Real.sqrt (∑ v : Fin x.1.n, 1 / cV v) ≤
        (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) *
          (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) := by
    calc
      Real.sqrt (∑ v : Fin x.1.n, 1 / cV v)
          ≤ Real.sqrt ((x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) *
              (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((2 : ℝ) / d)) :=
            Real.sqrt_le_sqrt hinv_le
      _ = Real.sqrt ((x.1.n : ℝ) ^ (1 - (2 : ℝ) / d)) *
            Real.sqrt ((∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((2 : ℝ) / d)) :=
            Real.sqrt_mul (Real.rpow_nonneg (le_of_lt hn_pos) _) _
      _ = (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) *
            (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
              ← Real.rpow_mul (le_of_lt hn_pos), ← Real.rpow_mul hSdeg_nn]
            congr 1
            · congr 1; ring
            · congr 1; ring
  have hsqrt_B : Real.sqrt (2 * (B + x.1.δ)) ≤
      4096 * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) + 2 * Real.sqrt x.1.δ := by
    have heq : 2 * (B + x.1.δ) =
        (4096 : ℝ) ^ 2 * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) + 4 * x.1.δ := by
      dsimp only [B]; ring
    rw [heq]
    calc
      Real.sqrt ((4096 : ℝ) ^ 2 * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) + 4 * x.1.δ)
          ≤ Real.sqrt ((4096 : ℝ) ^ 2 * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d)) +
              Real.sqrt (4 * x.1.δ) :=
            sqrt_add_le_aux (by positivity) (by positivity)
      _ = 4096 * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) + 2 * Real.sqrt x.1.δ := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
              Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hn_pos),
              show (1 - (2 : ℝ) / d) * (1 / 2 : ℝ) = (1 : ℝ) / 2 - (1 : ℝ) / d by ring,
              Real.sqrt_mul (by norm_num),
              show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hℓ_sum_ub : ∑ v : Fin x.1.n, ℓ v ≤ L_ub := by
    have hmul :
        Real.sqrt (2 * (B + x.1.δ)) * Real.sqrt (∑ v : Fin x.1.n, 1 / cV v) ≤
          (4096 * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) + 2 * Real.sqrt x.1.δ) *
            ((x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) *
              (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d)) :=
      mul_le_mul hsqrt_B hsqrt_inv (Real.sqrt_nonneg _)
        (add_nonneg (by positivity) (by positivity))
    have hprod_n :
        (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) *
          (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) =
          (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) := by
      rw [← Real.rpow_add hn_pos]
      congr 1; ring
    have hrhs_eq :
        (4096 * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) + 2 * Real.sqrt x.1.δ) *
          ((x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) *
            (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d)) = L_ub := by
      dsimp only [L_ub]
      calc
        (4096 * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) + 2 * Real.sqrt x.1.δ) *
            ((x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) *
              (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d))
            = (4096 * ((x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) *
                  (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) +
                2 * Real.sqrt x.1.δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) *
                (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) := by ring
        _ = (4096 * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) +
              2 * Real.sqrt x.1.δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) *
              (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) := by rw [hprod_n]
    exact hℓ_sum.trans (hmul.trans_eq hrhs_eq)
  have hUnif := unified_rounding_exists hbi π hκ_ge1 hf_bal hℓ_nn hℓ_lip
  have hRad := rademacher_componentSeparator_exists hbi π hκ_ge1 hf_bal hℓ_nn hℓ_lip
  have hBG_sep : HasComponentSeparator Γ π (16 * Real.log ((x.1.n : ℝ) + 1) * L_ub)
      (1 - 1 / (33554432 * κ_out)) := by
    obtain ⟨Z, hZc, hZcomp⟩ := hUnif
    have h1 : unifiedRoundingParam Γ π ℓ κ_out ≤
        16 * Real.log ((x.1.n : ℝ) + 1) * ∑ v : Fin x.1.n, ℓ v :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hlog_nn : 0 ≤ Real.log ((x.1.n : ℝ) + 1) := by
      have hn1 : (1 : ℝ) ≤ (x.1.n : ℝ) := by exact_mod_cast π.pos_n
      exact Real.log_nonneg (by linarith)
    exact ⟨Z, (hZc.trans h1).trans (mul_le_mul_of_nonneg_left hℓ_sum_ub (by positivity)), hZcomp⟩
  have hRad_ub : HasComponentSeparator Γ π
      (196608 * (Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub)
      (1 - 1 / (33554432 * κ_out)) := by
    obtain ⟨Z, hZc, hZcomp⟩ := hRad
    have hdeg_le : ∀ u : Fin x.1.n, (deg Γ u : ℝ) ≤ (x.1.n : ℝ) := fun u => by
      have hcard : deg Γ u ≤ x.1.n := by
        unfold deg
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin x.1.n)
      exact_mod_cast hcard
    have hsum_rad :
        (∑ u : Fin x.1.n, ℓ u * Real.sqrt (Real.log (2 + (deg Γ u : ℝ)))) +
          Real.sqrt κ_out * ∑ u : Fin x.1.n, ℓ u ≤
        (Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub := by
      have h1 : ∑ u : Fin x.1.n, ℓ u * Real.sqrt (Real.log (2 + (deg Γ u : ℝ))) ≤
          Real.sqrt (Real.log (2 + (x.1.n : ℝ))) * ∑ u : Fin x.1.n, ℓ u := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro u _
        have hlog : Real.log (2 + (deg Γ u : ℝ)) ≤ Real.log (2 + (x.1.n : ℝ)) :=
          Real.log_le_log (by positivity) (by linarith [hdeg_le u])
        have hmul := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog) (hℓ_nn u)
        linarith [show Real.sqrt (Real.log (2 + (x.1.n : ℝ))) * ℓ u =
          ℓ u * Real.sqrt (Real.log (2 + (x.1.n : ℝ))) by ring]
      have h2 := mul_le_mul_of_nonneg_left hℓ_sum_ub
        (add_nonneg (Real.sqrt_nonneg (Real.log (2 + (x.1.n : ℝ)))) (Real.sqrt_nonneg κ_out))
      linarith
    have hscale :
        196608 * ((∑ u : Fin x.1.n, ℓ u * Real.sqrt (Real.log (2 + (deg Γ u : ℝ)))) +
          Real.sqrt κ_out * ∑ u : Fin x.1.n, ℓ u) ≤
        196608 * (Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub := by
      have := mul_le_mul_of_nonneg_left hsum_rad (by norm_num : (0 : ℝ) ≤ 196608)
      linarith [show 196608 * ((Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub) =
        196608 * (Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub by ring]
    exact ⟨Z, hZc.trans hscale, hZcomp⟩
  refine ⟨ℓ, hℓ_nn, hℓ_lip, hℓ_sum_ub, hUnif, hBG_sep, hRad_ub, fun β hpad => ?_⟩
  obtain ⟨Z, hZc, hZcomp⟩ :=
    paddedDecomp_plus_heavyBall_sep Γ π hκ_ge1 hf_bal.1.1 (by linarith [hf_bal.1.2])
      hf_bal.2 hℓ_nn hℓ_lip hpad
  have hfac_nn : 0 ≤ 8 * max 1 β := by linarith [le_max_left (1 : ℝ) β]
  exact ⟨Z, hZc.trans (mul_le_mul_of_nonneg_left hℓ_sum_ub hfac_nn), hZcomp⟩

/-- **General ball-graph separator guarantee for `SpectralSolveInput.accepts` at exact
degree-power capacities `c = vertexCostCapacities G (fun v => (deg_Γ(v) + 1)^{-2/d}) _`**
for ALL `2 ≤ d` (`4 ≤ n`, ZERO `d`-dependence!). -/
theorem accepts_ballGraph_degPow_sep (x : SpectralSolveInput) (y : Output)
    (hacc : SpectralSolveInput.accepts x y)
    {d : ℕ} (hn : 4 ≤ x.1.n) (hd2 : 2 ≤ d)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hball : IsBallGraph d Γ)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 =
      vertexCostCapacities x.1.toDigraph
        (fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d))
        (fun v => Real.rpow_pos_of_pos (by positivity) _))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3) :
    let π := x.1.toMeasure x.2
    let f : Fin x.1.n → Fin (Output.embedDim y) → ℝ := normalizeEmbed π (Output.embedding y)
    let κ_out : ℝ := 1280 / (3 * x.1.ε)
    let L_ub : ℝ :=
      (4096 * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) +
        2 * Real.sqrt x.1.δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) *
        (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d)
    ∃ ℓ : Fin x.1.n → ℝ,
      (∀ v : Fin x.1.n, 0 ≤ ℓ v) ∧
      (∀ u v : Fin x.1.n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) ∧
      (∑ v : Fin x.1.n, ℓ v ≤ L_ub) ∧
      HasComponentSeparator Γ π (unifiedRoundingParam Γ π ℓ κ_out)
        (1 - 1 / (33554432 * κ_out)) ∧
      HasComponentSeparator Γ π (16 * Real.log ((x.1.n : ℝ) + 1) * L_ub)
        (1 - 1 / (33554432 * κ_out)) ∧
      HasComponentSeparator Γ π
        (196608 * (Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub)
        (1 - 1 / (33554432 * κ_out)) ∧
      (∀ β : ℝ, HasPaddedVertexDecomp Γ ℓ (1 / 8) β →
        HasComponentSeparator Γ π (8 * max 1 β * L_ub) (1 - 1 / (8 * κ_out))) :=
  accepts_ballGraph_degPow_approx_sep x y hacc hn hd2 hbi hball hπ
    (fun v => Real.rpow_pos_of_pos (by positivity) _)
    (fun _ => le_rfl)
    (fun v => by
      have hp : 0 < ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d) :=
        Real.rpow_pos_of_pos (by positivity) _
      linarith)
    hc hk hκ

/-- **Word-RAM `TSpectralSolve` corollary for ALL ball graphs in `ℝ^d` (`2 ≤ d`, `4 ≤ n`,
ZERO `d`-dependence!)** at exact degree-power capacities `(deg_Γ(v) + 1)^{-2/d}`. -/
theorem tSpectralSolve_ballGraph_degPow_sep (a : ℕ) (h : TSpectralSolve a) :
    SolvesNearLinearMC SpectralSolveInput (fun x y =>
      SpectralSolveInput.accepts x y ∧
      ∀ {d : ℕ}, 4 ≤ x.1.n → 2 ≤ d →
        ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf x.1.toDigraph Γ →
          IsBallGraph d Γ →
          (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
          x.1.toCapacities x.2 =
            vertexCostCapacities x.1.toDigraph
              (fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d))
              (fun v => Real.rpow_pos_of_pos (by positivity) _) →
          x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
          let π := x.1.toMeasure x.2
          let f : Fin x.1.n → Fin (Output.embedDim y) → ℝ :=
            normalizeEmbed π (Output.embedding y)
          let κ_out : ℝ := 1280 / (3 * x.1.ε)
          let L_ub : ℝ :=
            (4096 * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) +
              2 * Real.sqrt x.1.δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) *
              (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d)
          ∃ ℓ : Fin x.1.n → ℝ,
            (∀ v : Fin x.1.n, 0 ≤ ℓ v) ∧
            (∀ u v : Fin x.1.n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) ∧
            (∑ v : Fin x.1.n, ℓ v ≤ L_ub) ∧
            HasComponentSeparator Γ π (unifiedRoundingParam Γ π ℓ κ_out)
              (1 - 1 / (33554432 * κ_out)) ∧
            HasComponentSeparator Γ π (16 * Real.log ((x.1.n : ℝ) + 1) * L_ub)
              (1 - 1 / (33554432 * κ_out)) ∧
            HasComponentSeparator Γ π
              (196608 * (Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub)
              (1 - 1 / (33554432 * κ_out)) ∧
            (∀ β : ℝ, HasPaddedVertexDecomp Γ ℓ (1 / 8) β →
              HasComponentSeparator Γ π (8 * max 1 β * L_ub) (1 - 1 / (8 * κ_out)))) a :=
  h.mono (fun x y hacc =>
    ⟨hacc, fun {_d} hn hd2 {_Γ} hbi hball hπ hc hk hκ =>
      accepts_ballGraph_degPow_sep x y hacc hn hd2 hbi hball hπ hc hk hκ⟩)

/-- **Word-RAM `TSpectralSolve` corollary for ALL ball graphs in `ℝ^d` (`2 ≤ d`, `4 ≤ n`,
ZERO `d`-dependence!)** at ANY factor-2 rational approximation `cV` to `(deg_Γ(v) + 1)^{-2/d}`. -/
theorem tSpectralSolve_ballGraph_degPow_approx_sep (a : ℕ) (h : TSpectralSolve a) :
    SolvesNearLinearMC SpectralSolveInput (fun x y =>
      SpectralSolveInput.accepts x y ∧
      ∀ {d : ℕ}, 4 ≤ x.1.n → 2 ≤ d →
        ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf x.1.toDigraph Γ →
          IsBallGraph d Γ →
          (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
          ∀ {cV : Fin x.1.n → ℝ} (hcV : ∀ v : Fin x.1.n, 0 < cV v),
            (∀ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d) ≤ cV v) →
            (∀ v : Fin x.1.n, cV v ≤ 2 * ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d)) →
            x.1.toCapacities x.2 = vertexCostCapacities x.1.toDigraph cV hcV →
            x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
            let π := x.1.toMeasure x.2
            let f : Fin x.1.n → Fin (Output.embedDim y) → ℝ :=
              normalizeEmbed π (Output.embedding y)
            let κ_out : ℝ := 1280 / (3 * x.1.ε)
            let L_ub : ℝ :=
              (4096 * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) +
                2 * Real.sqrt x.1.δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) *
                (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d)
            ∃ ℓ : Fin x.1.n → ℝ,
              (∀ v : Fin x.1.n, 0 ≤ ℓ v) ∧
              (∀ u v : Fin x.1.n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) ∧
              (∑ v : Fin x.1.n, ℓ v ≤ L_ub) ∧
              HasComponentSeparator Γ π (unifiedRoundingParam Γ π ℓ κ_out)
                (1 - 1 / (33554432 * κ_out)) ∧
              HasComponentSeparator Γ π (16 * Real.log ((x.1.n : ℝ) + 1) * L_ub)
                (1 - 1 / (33554432 * κ_out)) ∧
              HasComponentSeparator Γ π
                (196608 * (Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub)
                (1 - 1 / (33554432 * κ_out)) ∧
              (∀ β : ℝ, HasPaddedVertexDecomp Γ ℓ (1 / 8) β →
                HasComponentSeparator Γ π (8 * max 1 β * L_ub) (1 - 1 / (8 * κ_out)))) a :=
  h.mono (fun x y hacc =>
    ⟨hacc, fun {_d} hn hd2 {_Γ} hbi hball hπ {_cV} hcV hlo hhi hc hk hκ =>
      accepts_ballGraph_degPow_approx_sep x y hacc hn hd2 hbi hball hπ hcV hlo hhi hc hk hκ⟩)

end WordRAMCorollaries

/-! ## Section 6: `L`-Nested Mixed Ball–Sphere Separators (ALL `2 ≤ d`, ZERO `d`-dependence!) -/

section MixedBallSphereNested

open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Word

/-- **End-to-end balanced separator existence for ALL `L`-nested mixed ball–sphere graphs in
`ℝ^d` (`2 ≤ d`, `4 ≤ n`, `1 ≤ L`, ZERO `d`-dependence!)**:
combines `mixedBallSphere_nested_gamma_balanced_le` with `ballGraph_dualLength_and_unified_sep`
to produce a `(5 / 3)`-balanced embedding `f` and edge-Lipschitz vertex lengths `ℓ` with
`∑_v ℓ(v) ≤ 4096 · L^{1/d} · (∑_v (deg_Γ(v) + 1))^{1/d} · n^{1 - 2/d}`,
directly feeding `unified_rounding_exists`, `O(log n)` ball-growing, and
`paddedDecomp_plus_heavyBall_sep`. -/
theorem mixedBallSphere_nested_balanced_sep_exists {n m d L : ℕ}
    (hn : 4 ≤ n) (hd2 : 2 ≤ d) (hL : 1 ≤ L)
    {G : Digraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    {isBall : Fin n → Bool} {c : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    (hr : ∀ v, 0 < r v)
    (hadj : ∀ u v, Γ.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    (hh : HasNestingHeight isBall c r L)
    {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) :
    let L_bound : ℝ :=
      4096 * (L : ℝ) ^ ((1 : ℝ) / d) *
        (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) *
        (n : ℝ) ^ (1 - (2 : ℝ) / d)
    ∃ (f : Fin n → Fin n → ℝ) (ℓ : Fin n → ℝ),
      IsBalanced π (5 / 3) f ∧
      (∀ v : Fin n, 0 ≤ ℓ v) ∧
      (∀ u v : Fin n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) ∧
      (∑ v : Fin n, ℓ v ≤ L_bound) ∧
      HasComponentSeparator Γ π (unifiedRoundingParam Γ π ℓ (5 / 3))
        (1 - 1 / (33554432 * (5 / 3))) ∧
      HasComponentSeparator Γ π (16 * Real.log ((n : ℝ) + 1) * L_bound)
        (1 - 1 / (33554432 * (5 / 3))) ∧
      (∀ β : ℝ, HasPaddedVertexDecomp Γ ℓ (1 / 8) β →
        HasComponentSeparator Γ π (8 * max 1 β * L_bound) (1 - 1 / (8 * (5 / 3)))) := by
  intro L_bound
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  let w : Fin n → ℝ := fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d)
  have hw : ∀ v : Fin n, 0 < w v := fun v => Real.rpow_pos_of_pos (by positivity) _
  let cap := vertexCostCapacities G w hw
  have hgam := mixedBallSphere_nested_gamma_balanced_le hn hd2 hL hbi hr hadj hh hπ
  set B0 : ℝ := 2097152 * (L : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d)
  have hB0_pos : 0 < B0 := by positivity
  have hgam_lt : gammaKappa G π cap (5 / 3) < 2 * B0 := by
    have hprod_pos : 0 < (L : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) := by positivity
    dsimp only [cap, B0] at hgam ⊢
    nlinarith
  obtain ⟨f0, hf0⟩ := exists_balanced_five_thirds_uniform hn hπ
  have hS_ne : { val : ℝ | ∃ f : Fin n → Fin n → ℝ,
      IsBalanced π (5 / 3) f ∧ val = embedCost G cap f }.Nonempty :=
    ⟨embedCost G cap f0, f0, hf0, rfl⟩
  obtain ⟨val, ⟨f, hf_bal, rfl⟩, hval_lt⟩ := exists_lt_of_csInf_lt hS_ne hgam_lt
  obtain ⟨ℓ, hℓ_nn, hℓ_lip, hℓ_sum, hUnif, hBG, _, hPad⟩ :=
    ballGraph_dualLength_and_unified_sep hd2 hbi π (by norm_num : (1 : ℝ) ≤ 5 / 3)
      hf_bal (le_of_lt hval_lt) (show 0 < 2 * B0 by positivity)
  have hLub_eq :
      Real.sqrt (2 * (2 * B0 + 2 * B0)) *
        (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) *
        (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) = L_bound := by
    have hcoeff : 2 * (2 * B0 + 2 * B0) =
        (4096 : ℝ) ^ 2 * (L : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
      dsimp only [B0]; ring
    rw [hcoeff, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (le_of_lt hL_pos), ← Real.rpow_mul (le_of_lt hn_pos)]
    have hexpL : ((2 : ℝ) / d) * (1 / 2 : ℝ) = (1 : ℝ) / d := by ring
    have hexpN : (1 - (2 : ℝ) / d) * (1 / 2 : ℝ) = (1 : ℝ) / 2 - (1 : ℝ) / d := by ring
    rw [hexpL, hexpN]
    have hprod_n :
        (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) * (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) =
          (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
      rw [← Real.rpow_add hn_pos]
      congr 1; ring
    dsimp only [L_bound]
    calc
      4096 * (L : ℝ) ^ ((1 : ℝ) / d) * (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) *
          (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) *
          (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d)
          = 4096 * (L : ℝ) ^ ((1 : ℝ) / d) *
              (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) *
              ((n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) *
                (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) := by ring
      _ = 4096 * (L : ℝ) ^ ((1 : ℝ) / d) *
            (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) *
            (n : ℝ) ^ (1 - (2 : ℝ) / d) := by rw [hprod_n]
  rw [hLub_eq] at hℓ_sum hBG hPad
  exact ⟨f, ℓ, hf_bal, hℓ_nn, hℓ_lip, hℓ_sum, hUnif, hBG, hPad⟩

/-- **Separator guarantee for `SpectralSolveInput.accepts` on `L`-nested mixed ball–sphere
graphs with ANY factor-2 rational approximation `cV` to `(deg_Γ(v) + 1)^{-2/d}`
(`2 ≤ d`, `4 ≤ n`, `1 ≤ L`, ZERO `d`-dependence!)**:
realizable on the word RAM for every `d ≥ 2` (including `d = 2` and `d = 3`), yielding dual
vertex lengths with
`∑ ℓ ≤ (4096 L^{1/d} n^{1 - 2/d} + 2 √δ n^{1/2 - 1/d}) (∑ (deg + 1))^{1/d}`
together with unified, `O(log n)` ball-growing, Rademacher, and padded-decomposition
component separators. -/
theorem accepts_mixedBallSphere_nested_degPow_approx_sep (x : SpectralSolveInput) (y : Output)
    (hacc : SpectralSolveInput.accepts x y)
    {d L : ℕ} (hn : 4 ≤ x.1.n) (hd2 : 2 ≤ d) (hL : 1 ≤ L)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    {isBall : Fin x.1.n → Bool} {c : Fin x.1.n → EuclideanSpace ℝ (Fin d)} {r : Fin x.1.n → ℝ}
    (hr : ∀ v, 0 < r v)
    (hadj : ∀ u v, Γ.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    (hh : HasNestingHeight isBall c r L)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    {cV : Fin x.1.n → ℝ} (hcV : ∀ v : Fin x.1.n, 0 < cV v)
    (hcV_lo : ∀ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d) ≤ cV v)
    (hcV_hi : ∀ v : Fin x.1.n, cV v ≤ 2 * ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d))
    (hc : x.1.toCapacities x.2 = vertexCostCapacities x.1.toDigraph cV hcV)
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3) :
    let π := x.1.toMeasure x.2
    let f : Fin x.1.n → Fin (Output.embedDim y) → ℝ := normalizeEmbed π (Output.embedding y)
    let κ_out : ℝ := 1280 / (3 * x.1.ε)
    let L_ub : ℝ :=
      (4096 * (L : ℝ) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) +
        2 * Real.sqrt x.1.δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) *
        (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d)
    ∃ ℓ : Fin x.1.n → ℝ,
      (∀ v : Fin x.1.n, 0 ≤ ℓ v) ∧
      (∀ u v : Fin x.1.n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) ∧
      (∑ v : Fin x.1.n, ℓ v ≤ L_ub) ∧
      HasComponentSeparator Γ π (unifiedRoundingParam Γ π ℓ κ_out)
        (1 - 1 / (33554432 * κ_out)) ∧
      HasComponentSeparator Γ π (16 * Real.log ((x.1.n : ℝ) + 1) * L_ub)
        (1 - 1 / (33554432 * κ_out)) ∧
      HasComponentSeparator Γ π
        (196608 * (Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub)
        (1 - 1 / (33554432 * κ_out)) ∧
      (∀ β : ℝ, HasPaddedVertexDecomp Γ ℓ (1 / 8) β →
        HasComponentSeparator Γ π (8 * max 1 β * L_ub) (1 - 1 / (8 * κ_out))) := by
  dsimp only
  set G := x.1.toDigraph
  set π := x.1.toMeasure x.2
  set f : Fin x.1.n → Fin (Output.embedDim y) → ℝ := normalizeEmbed π (Output.embedding y)
  set κ_out : ℝ := 1280 / (3 * x.1.ε)
  set L_ub : ℝ :=
    (4096 * (L : ℝ) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) +
      2 * Real.sqrt x.1.δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) *
      (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d)
  let w : Fin x.1.n → ℝ := fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d)
  have hw : ∀ v : Fin x.1.n, 0 < w v := fun v => Real.rpow_pos_of_pos (by positivity) _
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by exact_mod_cast (by omega : 0 < x.1.n)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have h2d_le1 : (2 : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd2)
  obtain ⟨_, hκ_eq, hκ_ge1, hε_le1, htg⟩ := spectralSolve_kappa_five_thirds x hk hκ
  obtain ⟨_, _, _, _, _, _, hf_bal_raw, hcost_hat, hhat_le⟩ := hacc
  have hf_bal : IsBalanced π κ_out f := by rwa [hκ_eq] at hf_bal_raw
  have hgam_w := mixedBallSphere_nested_gamma_balanced_le hn hd2 hL hbi hr hadj hh hπ
  have hgam_cV : gammaKappa G π (vertexCostCapacities G cV hcV) (5 / 3) ≤
      4194304 * (L : ℝ) ^ ((2 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) := by
    have h1 := gammaKappa_vertexCost_le_mul_of_le G π hcV hw (by norm_num : (0 : ℝ) < 2)
      hcV_hi (exists_balanced_five_thirds_uniform hn hπ)
    have hprod_nn : 0 ≤ (L : ℝ) ^ ((2 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) := by positivity
    nlinarith
  have hcost_cV : embedCost G (vertexCostCapacities G cV hcV) f ≤
      8388608 * (L : ℝ) ^ ((2 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) + x.1.δ := by
    have h1 : embedCost G (x.1.toCapacities x.2) f ≤
        (1 + x.1.ε) * gammaKappa G π (x.1.toCapacities x.2) (5 / 3) + x.1.δ := by
      have := hcost_hat.trans hhat_le
      rwa [htg] at this
    rw [hc] at h1
    change embedCost G (vertexCostCapacities G cV hcV) f ≤
      (1 + x.1.ε) * gammaKappa G π (vertexCostCapacities G cV hcV) (5 / 3) + x.1.δ at h1
    have hgam_nn : 0 ≤ gammaKappa G π (vertexCostCapacities G cV hcV) (5 / 3) := by
      have := x.2.targetGamma_nonneg
      rw [htg, hc] at this
      exact this
    have hmul := mul_le_mul (show 1 + x.1.ε ≤ 2 by linarith) hgam_cV hgam_nn (by norm_num)
    linarith
  have hδ_pos : 0 < x.1.δ := x.2.delta_pos_real
  set B : ℝ := 8388608 * (L : ℝ) ^ ((2 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) + x.1.δ
  obtain ⟨ℓ, hℓ_nn, hℓ_lip, _, hℓ_sum⟩ :=
    dualVertexLengths_of_embedCost hbi hcV f hcost_cV hδ_pos
  have hinv_le : ∑ v : Fin x.1.n, 1 / cV v ≤
      (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) *
        (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((2 : ℝ) / d) := by
    have h1 : ∑ v : Fin x.1.n, 1 / cV v ≤ ∑ v : Fin x.1.n, 1 / w v :=
      Finset.sum_le_sum (fun v _ => one_div_le_one_div_of_le (hw v) (hcV_lo v))
    have h2 : ∑ v : Fin x.1.n, 1 / w v = ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ ((2 : ℝ) / d) := by
      apply Finset.sum_congr rfl
      intro v _
      dsimp only [w]
      have hneg : -(2 : ℝ) / d = -((2 : ℝ) / d) := by ring
      rw [hneg, Real.rpow_neg (by positivity), one_div, inv_inv]
    rw [h2] at h1
    exact h1.trans (sum_rpow_le_of_le_one π.pos_n (by positivity) h2d_le1 (fun v => by positivity))
  have hSdeg_nn : 0 ≤ ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) :=
    Finset.sum_nonneg (fun v _ => by positivity)
  have hsqrt_inv :
      Real.sqrt (∑ v : Fin x.1.n, 1 / cV v) ≤
        (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) *
          (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) := by
    calc
      Real.sqrt (∑ v : Fin x.1.n, 1 / cV v)
          ≤ Real.sqrt ((x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) *
              (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((2 : ℝ) / d)) :=
            Real.sqrt_le_sqrt hinv_le
      _ = Real.sqrt ((x.1.n : ℝ) ^ (1 - (2 : ℝ) / d)) *
            Real.sqrt ((∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((2 : ℝ) / d)) :=
            Real.sqrt_mul (Real.rpow_nonneg (le_of_lt hn_pos) _) _
      _ = (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) *
            (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
              ← Real.rpow_mul (le_of_lt hn_pos), ← Real.rpow_mul hSdeg_nn]
            congr 1
            · congr 1; ring
            · congr 1; ring
  have hsqrt_B : Real.sqrt (2 * (B + x.1.δ)) ≤
      4096 * (L : ℝ) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) +
        2 * Real.sqrt x.1.δ := by
    have heq : 2 * (B + x.1.δ) =
        (4096 : ℝ) ^ 2 * (L : ℝ) ^ ((2 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) +
          4 * x.1.δ := by
      dsimp only [B]; ring
    rw [heq]
    calc
      Real.sqrt ((4096 : ℝ) ^ 2 * (L : ℝ) ^ ((2 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) +
            4 * x.1.δ)
          ≤ Real.sqrt ((4096 : ℝ) ^ 2 * (L : ℝ) ^ ((2 : ℝ) / d) *
                (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d)) +
              Real.sqrt (4 * x.1.δ) :=
            sqrt_add_le_aux (by positivity) (by positivity)
      _ = 4096 * (L : ℝ) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) +
            2 * Real.sqrt x.1.δ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
              Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
              ← Real.rpow_mul (le_of_lt hL_pos), ← Real.rpow_mul (le_of_lt hn_pos),
              show ((2 : ℝ) / d) * (1 / 2 : ℝ) = (1 : ℝ) / d by ring,
              show (1 - (2 : ℝ) / d) * (1 / 2 : ℝ) = (1 : ℝ) / 2 - (1 : ℝ) / d by ring,
              Real.sqrt_mul (by norm_num),
              show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hℓ_sum_ub : ∑ v : Fin x.1.n, ℓ v ≤ L_ub := by
    have hmul :
        Real.sqrt (2 * (B + x.1.δ)) * Real.sqrt (∑ v : Fin x.1.n, 1 / cV v) ≤
          (4096 * (L : ℝ) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) +
              2 * Real.sqrt x.1.δ) *
            ((x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) *
              (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d)) :=
      mul_le_mul hsqrt_B hsqrt_inv (Real.sqrt_nonneg _)
        (add_nonneg (by positivity) (by positivity))
    have hprod_n :
        (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) *
          (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) =
          (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) := by
      rw [← Real.rpow_add hn_pos]
      congr 1; ring
    have hrhs_eq :
        (4096 * (L : ℝ) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) +
            2 * Real.sqrt x.1.δ) *
          ((x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) *
            (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d)) = L_ub := by
      dsimp only [L_ub]
      calc
        (4096 * (L : ℝ) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) +
            2 * Real.sqrt x.1.δ) *
            ((x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) *
              (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d))
            = (4096 * (L : ℝ) ^ ((1 : ℝ) / d) *
                  ((x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) *
                    (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) +
                2 * Real.sqrt x.1.δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) *
                (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) := by ring
        _ = (4096 * (L : ℝ) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) +
              2 * Real.sqrt x.1.δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) *
              (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) := by rw [hprod_n]
    exact hℓ_sum.trans (hmul.trans_eq hrhs_eq)
  have hUnif := unified_rounding_exists hbi π hκ_ge1 hf_bal hℓ_nn hℓ_lip
  have hRad := rademacher_componentSeparator_exists hbi π hκ_ge1 hf_bal hℓ_nn hℓ_lip
  have hBG_sep : HasComponentSeparator Γ π (16 * Real.log ((x.1.n : ℝ) + 1) * L_ub)
      (1 - 1 / (33554432 * κ_out)) := by
    obtain ⟨Z, hZc, hZcomp⟩ := hUnif
    have h1 : unifiedRoundingParam Γ π ℓ κ_out ≤
        16 * Real.log ((x.1.n : ℝ) + 1) * ∑ v : Fin x.1.n, ℓ v :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hlog_nn : 0 ≤ Real.log ((x.1.n : ℝ) + 1) := by
      have hn1 : (1 : ℝ) ≤ (x.1.n : ℝ) := by exact_mod_cast π.pos_n
      exact Real.log_nonneg (by linarith)
    exact ⟨Z, (hZc.trans h1).trans (mul_le_mul_of_nonneg_left hℓ_sum_ub (by positivity)), hZcomp⟩
  have hRad_ub : HasComponentSeparator Γ π
      (196608 * (Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub)
      (1 - 1 / (33554432 * κ_out)) := by
    obtain ⟨Z, hZc, hZcomp⟩ := hRad
    have hdeg_le : ∀ u : Fin x.1.n, (deg Γ u : ℝ) ≤ (x.1.n : ℝ) := fun u => by
      have hcard : deg Γ u ≤ x.1.n := by
        unfold deg
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin x.1.n)
      exact_mod_cast hcard
    have hsum_rad :
        (∑ u : Fin x.1.n, ℓ u * Real.sqrt (Real.log (2 + (deg Γ u : ℝ)))) +
          Real.sqrt κ_out * ∑ u : Fin x.1.n, ℓ u ≤
        (Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub := by
      have h1 : ∑ u : Fin x.1.n, ℓ u * Real.sqrt (Real.log (2 + (deg Γ u : ℝ))) ≤
          Real.sqrt (Real.log (2 + (x.1.n : ℝ))) * ∑ u : Fin x.1.n, ℓ u := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro u _
        have hlog : Real.log (2 + (deg Γ u : ℝ)) ≤ Real.log (2 + (x.1.n : ℝ)) :=
          Real.log_le_log (by positivity) (by linarith [hdeg_le u])
        have hmul := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog) (hℓ_nn u)
        linarith [show Real.sqrt (Real.log (2 + (x.1.n : ℝ))) * ℓ u =
          ℓ u * Real.sqrt (Real.log (2 + (x.1.n : ℝ))) by ring]
      have h2 := mul_le_mul_of_nonneg_left hℓ_sum_ub
        (add_nonneg (Real.sqrt_nonneg (Real.log (2 + (x.1.n : ℝ)))) (Real.sqrt_nonneg κ_out))
      linarith
    have hscale :
        196608 * ((∑ u : Fin x.1.n, ℓ u * Real.sqrt (Real.log (2 + (deg Γ u : ℝ)))) +
          Real.sqrt κ_out * ∑ u : Fin x.1.n, ℓ u) ≤
        196608 * (Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub := by
      have := mul_le_mul_of_nonneg_left hsum_rad (by norm_num : (0 : ℝ) ≤ 196608)
      linarith [show 196608 * ((Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub) =
        196608 * (Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub by ring]
    exact ⟨Z, hZc.trans hscale, hZcomp⟩
  refine ⟨ℓ, hℓ_nn, hℓ_lip, hℓ_sum_ub, hUnif, hBG_sep, hRad_ub, fun β hpad => ?_⟩
  obtain ⟨Z, hZc, hZcomp⟩ :=
    paddedDecomp_plus_heavyBall_sep Γ π hκ_ge1 hf_bal.1.1 (by linarith [hf_bal.1.2])
      hf_bal.2 hℓ_nn hℓ_lip hpad
  have hfac_nn : 0 ≤ 8 * max 1 β := by linarith [le_max_left (1 : ℝ) β]
  exact ⟨Z, hZc.trans (mul_le_mul_of_nonneg_left hℓ_sum_ub hfac_nn), hZcomp⟩

/-- **Separator guarantee for `SpectralSolveInput.accepts` on `L`-nested mixed ball–sphere
graphs at exact degree-power capacities `c = vertexCostCapacities G (fun v => (deg + 1)^{-2/d}) _`**
for ALL `2 ≤ d` (`4 ≤ n`, `1 ≤ L`, ZERO `d`-dependence!). -/
theorem accepts_mixedBallSphere_nested_degPow_sep (x : SpectralSolveInput) (y : Output)
    (hacc : SpectralSolveInput.accepts x y)
    {d L : ℕ} (hn : 4 ≤ x.1.n) (hd2 : 2 ≤ d) (hL : 1 ≤ L)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    {isBall : Fin x.1.n → Bool} {c : Fin x.1.n → EuclideanSpace ℝ (Fin d)} {r : Fin x.1.n → ℝ}
    (hr : ∀ v, 0 < r v)
    (hadj : ∀ u v, Γ.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    (hh : HasNestingHeight isBall c r L)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 =
      vertexCostCapacities x.1.toDigraph
        (fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d))
        (fun v => Real.rpow_pos_of_pos (by positivity) _))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3) :
    let π := x.1.toMeasure x.2
    let f : Fin x.1.n → Fin (Output.embedDim y) → ℝ := normalizeEmbed π (Output.embedding y)
    let κ_out : ℝ := 1280 / (3 * x.1.ε)
    let L_ub : ℝ :=
      (4096 * (L : ℝ) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) +
        2 * Real.sqrt x.1.δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) *
        (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d)
    ∃ ℓ : Fin x.1.n → ℝ,
      (∀ v : Fin x.1.n, 0 ≤ ℓ v) ∧
      (∀ u v : Fin x.1.n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) ∧
      (∑ v : Fin x.1.n, ℓ v ≤ L_ub) ∧
      HasComponentSeparator Γ π (unifiedRoundingParam Γ π ℓ κ_out)
        (1 - 1 / (33554432 * κ_out)) ∧
      HasComponentSeparator Γ π (16 * Real.log ((x.1.n : ℝ) + 1) * L_ub)
        (1 - 1 / (33554432 * κ_out)) ∧
      HasComponentSeparator Γ π
        (196608 * (Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub)
        (1 - 1 / (33554432 * κ_out)) ∧
      (∀ β : ℝ, HasPaddedVertexDecomp Γ ℓ (1 / 8) β →
        HasComponentSeparator Γ π (8 * max 1 β * L_ub) (1 - 1 / (8 * κ_out))) :=
  accepts_mixedBallSphere_nested_degPow_approx_sep x y hacc hn hd2 hL hbi hr hadj hh hπ
    (fun v => Real.rpow_pos_of_pos (by positivity) _)
    (fun _ => le_rfl)
    (fun v => by
      have hp : 0 < ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d) :=
        Real.rpow_pos_of_pos (by positivity) _
      linarith)
    hc hk hκ

/-- **Word-RAM `TSpectralSolve` corollary for ALL `L`-nested mixed ball–sphere graphs in `ℝ^d`
(`2 ≤ d`, `4 ≤ n`, `1 ≤ L`, ZERO `d`-dependence!)** at ANY factor-2 rational approximation `cV`
to `(deg_Γ(v) + 1)^{-2/d}`. -/
theorem tSpectralSolve_mixedBallSphere_nested_degPow_approx_sep (a : ℕ) (h : TSpectralSolve a) :
    SolvesNearLinearMC SpectralSolveInput (fun x y =>
      SpectralSolveInput.accepts x y ∧
      ∀ {d L : ℕ}, 4 ≤ x.1.n → 2 ≤ d → 1 ≤ L →
        ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf x.1.toDigraph Γ →
          ∀ {isBall : Fin x.1.n → Bool} {c : Fin x.1.n → EuclideanSpace ℝ (Fin d)}
            {r : Fin x.1.n → ℝ}, (∀ v, 0 < r v) →
            (∀ u v, Γ.Adj u v ↔ u ≠ v ∧
              (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty) →
            HasNestingHeight isBall c r L →
            (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
            ∀ {cV : Fin x.1.n → ℝ} (hcV : ∀ v : Fin x.1.n, 0 < cV v),
              (∀ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d) ≤ cV v) →
              (∀ v : Fin x.1.n, cV v ≤ 2 * ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d)) →
              x.1.toCapacities x.2 = vertexCostCapacities x.1.toDigraph cV hcV →
              x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
              let π := x.1.toMeasure x.2
              let f : Fin x.1.n → Fin (Output.embedDim y) → ℝ :=
                normalizeEmbed π (Output.embedding y)
              let κ_out : ℝ := 1280 / (3 * x.1.ε)
              let L_ub : ℝ :=
                (4096 * (L : ℝ) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) +
                  2 * Real.sqrt x.1.δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) *
                  (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d)
              ∃ ℓ : Fin x.1.n → ℝ,
                (∀ v : Fin x.1.n, 0 ≤ ℓ v) ∧
                (∀ u v : Fin x.1.n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) ∧
                (∑ v : Fin x.1.n, ℓ v ≤ L_ub) ∧
                HasComponentSeparator Γ π (unifiedRoundingParam Γ π ℓ κ_out)
                  (1 - 1 / (33554432 * κ_out)) ∧
                HasComponentSeparator Γ π (16 * Real.log ((x.1.n : ℝ) + 1) * L_ub)
                  (1 - 1 / (33554432 * κ_out)) ∧
                HasComponentSeparator Γ π
                  (196608 * (Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub)
                  (1 - 1 / (33554432 * κ_out)) ∧
                (∀ β : ℝ, HasPaddedVertexDecomp Γ ℓ (1 / 8) β →
                  HasComponentSeparator Γ π (8 * max 1 β * L_ub) (1 - 1 / (8 * κ_out)))) a :=
  h.mono (fun x y hacc =>
    ⟨hacc, fun {_d _L} hn hd2 hL {_Γ} hbi {_isBall _c _r} hr hadj hh hπ {_cV} hcV hlo hhi
        hc hk hκ =>
      accepts_mixedBallSphere_nested_degPow_approx_sep x y hacc hn hd2 hL hbi hr hadj hh hπ
        hcV hlo hhi hc hk hκ⟩)

/-- **Word-RAM `TSpectralSolve` corollary for ALL `L`-nested mixed ball–sphere graphs in `ℝ^d`
(`2 ≤ d`, `4 ≤ n`, `1 ≤ L`, ZERO `d`-dependence!)** at exact degree-power capacities
`(deg_Γ(v) + 1)^{-2/d}`. -/
theorem tSpectralSolve_mixedBallSphere_nested_degPow_sep (a : ℕ) (h : TSpectralSolve a) :
    SolvesNearLinearMC SpectralSolveInput (fun x y =>
      SpectralSolveInput.accepts x y ∧
      ∀ {d L : ℕ}, 4 ≤ x.1.n → 2 ≤ d → 1 ≤ L →
        ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf x.1.toDigraph Γ →
          ∀ {isBall : Fin x.1.n → Bool} {c : Fin x.1.n → EuclideanSpace ℝ (Fin d)}
            {r : Fin x.1.n → ℝ}, (∀ v, 0 < r v) →
            (∀ u v, Γ.Adj u v ↔ u ≠ v ∧
              (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty) →
            HasNestingHeight isBall c r L →
            (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
            x.1.toCapacities x.2 =
              vertexCostCapacities x.1.toDigraph
                (fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d))
                (fun v => Real.rpow_pos_of_pos (by positivity) _) →
            x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
            let π := x.1.toMeasure x.2
            let f : Fin x.1.n → Fin (Output.embedDim y) → ℝ :=
              normalizeEmbed π (Output.embedding y)
            let κ_out : ℝ := 1280 / (3 * x.1.ε)
            let L_ub : ℝ :=
              (4096 * (L : ℝ) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) +
                2 * Real.sqrt x.1.δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) *
                (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d)
            ∃ ℓ : Fin x.1.n → ℝ,
              (∀ v : Fin x.1.n, 0 ≤ ℓ v) ∧
              (∀ u v : Fin x.1.n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) ∧
              (∑ v : Fin x.1.n, ℓ v ≤ L_ub) ∧
              HasComponentSeparator Γ π (unifiedRoundingParam Γ π ℓ κ_out)
                (1 - 1 / (33554432 * κ_out)) ∧
              HasComponentSeparator Γ π (16 * Real.log ((x.1.n : ℝ) + 1) * L_ub)
                (1 - 1 / (33554432 * κ_out)) ∧
              HasComponentSeparator Γ π
                (196608 * (Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub)
                (1 - 1 / (33554432 * κ_out)) ∧
              (∀ β : ℝ, HasPaddedVertexDecomp Γ ℓ (1 / 8) β →
                HasComponentSeparator Γ π (8 * max 1 β * L_ub) (1 - 1 / (8 * κ_out)))) a :=
  h.mono (fun x y hacc =>
    ⟨hacc, fun {_d _L} hn hd2 hL {_Γ} hbi {_isBall _c _r} hr hadj hh hπ hc hk hκ =>
      accepts_mixedBallSphere_nested_degPow_sep x y hacc hn hd2 hL hbi hr hadj hh hπ hc hk hκ⟩)

end MixedBallSphereNested

end Formalgo.Algorithms.DirectedSpectralCuts.Math
