import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MobiusCentering
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.SpecialClasses
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.Transfer
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.BallEntropy
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.WordSpec

set_option linter.all false

/-!
# `k`-Nearest-Neighbor Graphs: Sparsity, Cone Packing, Reweighted Eigenvalues, and Separators

Completely self-contained formalization (zero external axioms or hypotheses, explicit absolute
constants with ZERO dimension `d`-dependence!) for `k`-nearest-neighbor (`k`-NN) graphs in
`ℝ^d`:

1. **Definition (`IsKNNGraph`)**: `1 ≤ d`, `1 ≤ k`, injective centers `c : Fin n → ℝ^d`, and
   out-neighborhoods `N : Fin n → Finset (Fin n)` of cardinality at most `k` consisting of
   nearest other points.
2. **Sparsity & Ball-Entropy (`knnGraph_sum_deg_le`, `knnGraph_ballEntropy_le`)**:
   - `∑ v, deg Γ v ≤ 2 k n`,
   - `Ξ_π(Γ) ≤ 1 / 2 + ln 2 + ln(1 + 2 k)` (zero `d`-dependence).
3. **Cone-Packing Reduction to Bounded-Ply Ball Graphs (`knnGraph_exists_plyBalls`)**:
   every `k`-NN graph in `ℝ^d` embeds into a `(5^d * (k + 1))`-ply system of open balls
   centered at `c` with intersection edges (proved from scratch via maximal `(1/2)`-separated
   nets on `S^{d-1}` and Euclidean volume packing in `ℝ^d`).
4. **Hereditary `lambda2Star` Bounds (Zero `d`-Dependence)**:
   - `knnGraph_one_lambda2Star_le` (`d = 1`, via 1D weighted median cut):
     `λ₂*(Γ[U], μ) ≤ 60 (k + 1) M`.
   - `knnGraph_lambda2Star_le` (`2 ≤ d`, via Douady–Earle Möbius centering + radial-cone
     ball packing + Young's inequality):
     `λ₂*(Γ[U], μ) ≤ 819200 ((k + 1) M)^{2/d}` — pure absolute constant, zero `d`-dependence!
5. **`DirectedCutInput.accepts` & `TDirectedSpectralCut` Balanced Separator Bounds**:
   - `accepts_knnGraph_separator` and `tDirectedSpectralCut_knnGraph_separator` (`2 ≤ d`),
     yielding constant-fraction balanced vertex separators with expansion
     `≤ 2560 * cutExpansionConst * √(2 + ln(1 + 2 k)) * ((k + 1) / n)^{1/d} + cutExpansionConst * δ`
     and boundary size
     `≤ 2560 * cutExpansionConst * √(2 + ln(1 + 2 k)) * (k + 1)^{1/d} * n^{1 - 1/d}`
     `  + cutExpansionConst * n * δ`,
     with ZERO `d`-dependence and no geometric coordinates given to the algorithm.
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

open MeasureTheory
open scoped RealInnerProductSpace
open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Word

/-! ## Section 1: Definition, Sparsity, and Ball-Entropy -/

/-- A `k`-nearest-neighbor (`k`-NN) graph in `ℝ^d` (`1 ≤ d`, `1 ≤ k`): injective points
`c : Fin n → ℝ^d` with directed out-neighborhoods `N u` of size at most `k` consisting of
nearest other points to `u`, such that every edge of `Γ` is oriented in `N`. -/
def IsKNNGraph {n : ℕ} (d k : ℕ) (Γ : SimpleGraph (Fin n)) : Prop :=
  1 ≤ d ∧ 1 ≤ k ∧
  ∃ (c : Fin n → EuclideanSpace ℝ (Fin d)) (N : Fin n → Finset (Fin n)),
    Function.Injective c ∧
    (∀ u, (N u).card ≤ k) ∧
    (∀ u, u ∉ N u) ∧
    (∀ u v, Γ.Adj u v → v ∈ N u ∨ u ∈ N v) ∧
    (∀ u v w, v ∈ N u → w ∉ N u → w ≠ u → dist (c u) (c v) ≤ dist (c u) (c w))

/-- Every `k`-NN graph on `n` vertices has degree sum at most `2 k n`. -/
theorem knnGraph_sum_deg_le {n d k : ℕ} {Γ : SimpleGraph (Fin n)}
    (h : IsKNNGraph d k Γ) :
    ∑ v : Fin n, (deg Γ v : ℝ) ≤ 2 * (k : ℝ) * (n : ℝ) := by
  classical
  obtain ⟨_, _, _, N, _, hcard, _, hadj, _⟩ := h
  have hnat : ∑ u : Fin n, deg Γ u ≤ 2 * k * n := by
    have hdeg_le : ∀ u : Fin n,
        deg Γ u ≤ (N u).card + (Finset.univ.filter (fun v : Fin n => u ∈ N v)).card := by
      intro u
      unfold deg
      have hsub : Finset.univ.filter (fun v => Γ.Adj u v) ⊆
          N u ∪ Finset.univ.filter (fun v => u ∈ N v) := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hv ⊢
        exact hadj u v hv
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hsum1 : ∑ u : Fin n, (N u).card ≤ k * n := by
      calc
        ∑ u : Fin n, (N u).card ≤ ∑ _u : Fin n, k := Finset.sum_le_sum (fun u _ => hcard u)
        _ = n * k := by simp
        _ = k * n := mul_comm _ _
    have hsum2 : ∑ u : Fin n, (Finset.univ.filter (fun v : Fin n => u ∈ N v)).card =
        ∑ v : Fin n, (N v).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.card_filter]
      congr 1
      ext u
      simp
    calc
      ∑ u : Fin n, deg Γ u
          ≤ ∑ u : Fin n, ((N u).card + (Finset.univ.filter (fun v => u ∈ N v)).card) :=
            Finset.sum_le_sum (fun u _ => hdeg_le u)
      _ = (∑ u : Fin n, (N u).card) +
            ∑ u : Fin n, (Finset.univ.filter (fun v => u ∈ N v)).card :=
            Finset.sum_add_distrib
      _ = 2 * ∑ u : Fin n, (N u).card := by rw [hsum2]; ring
      _ ≤ 2 * (k * n) := Nat.mul_le_mul_left 2 hsum1
      _ = 2 * k * n := by ring
  exact_mod_cast hnat

/-- Ball-entropy profile bound for `k`-NN graphs under uniform measure (zero `d`-dependence):
`Ξ_π(Γ) ≤ 1 / 2 + ln 2 + ln(1 + 2 k)`. -/
theorem knnGraph_ballEntropy_le {n d k : ℕ} {π : ProbMeasure n}
    (hn : 2 ≤ n) (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ))
    {Γ : SimpleGraph (Fin n)} (h : IsKNNGraph d k Γ) :
    ballEntropyProfile π Γ ≤ 1 / 2 + Real.log 2 + Real.log (1 + 2 * (k : ℝ)) :=
  ballEntropyProfile_uniform_le_of_edgeBound hn hπ Γ (Nat.cast_nonneg k) (knnGraph_sum_deg_le h)

/-- Simplified ball-entropy bound for `k`-NN graphs under uniform measure (zero `d`-dependence):
`Ξ_π(Γ) ≤ 2 + ln(1 + 2 k)`. -/
theorem knnGraph_ballEntropy_le_two {n d k : ℕ} {π : ProbMeasure n}
    (hn : 2 ≤ n) (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ))
    {Γ : SimpleGraph (Fin n)} (h : IsKNNGraph d k Γ) :
    ballEntropyProfile π Γ ≤ 2 + Real.log (1 + 2 * (k : ℝ)) :=
  ballEntropyProfile_uniform_le_two_add_log hn hπ Γ (Nat.cast_nonneg k) (knnGraph_sum_deg_le h)

/-! ## Section 2: Cone-Packing Reduction to `(5^d * (k + 1))`-Ply Balls -/

/-- Volume packing on `S^{d-1}`: any `(1/2)`-separated finite set of unit vectors in `ℝ^d`
has cardinality at most `5^d`. -/
private theorem unitSphere_half_separated_card_le {d : ℕ} {ι : Type*} (T : Finset ι)
    (u : ι → EuclideanSpace ℝ (Fin d))
    (hnorm : ∀ i ∈ T, ‖u i‖ = 1)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (1 / 2 : ℝ) ≤ dist (u i) (u j)) :
    T.card ≤ 5 ^ d := by
  classical
  have hsub : ∀ i ∈ T,
      Metric.ball (u i) (1 / 4 : ℝ) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (5 / 4) := by
    intro i hi q hq
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hq
    have h1 : ‖q‖ ≤ ‖q - u i‖ + ‖u i‖ := by
      have := norm_add_le (q - u i) (u i)
      simpa using this
    linarith [hnorm i hi]
  have hdisj : (T : Set ι).PairwiseDisjoint (fun i => Metric.ball (u i) (1 / 4 : ℝ)) := by
    intro i hi j hj hne
    rw [Function.onFun, Set.disjoint_left]
    intro q hqi hqj
    rw [Metric.mem_ball] at hqi hqj
    have hd1 := hsep i hi j hj hne
    have htri : dist (u i) (u j) ≤ dist (u i) q + dist q (u j) := dist_triangle _ _ _
    rw [dist_comm (u i) q] at htri
    linarith
  have hvol_le : ∑ i ∈ T, volume (Metric.ball (u i) (1 / 4 : ℝ)) ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (5 / 4)) := by
    rw [← measure_biUnion_finset hdisj (fun _ _ => Metric.isOpen_ball.measurableSet)]
    exact measure_mono (Set.iUnion₂_subset hsub)
  have hball_vol : ∀ (c : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
      volume (Metric.ball c r) =
        ENNReal.ofReal (r ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    intro c r hr
    rw [Measure.addHaar_ball_of_pos volume c hr, finrank_euclideanSpace_fin]
  have hlhs : ∑ i ∈ T, volume (Metric.ball (u i) (1 / 4 : ℝ)) =
      ENNReal.ofReal ((T.card : ℝ) * (1 / 4 : ℝ) ^ d) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    have hterm : ∀ i ∈ T,
        volume (Metric.ball (u i) (1 / 4 : ℝ)) =
          ENNReal.ofReal ((1 / 4 : ℝ) ^ d) *
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      fun i _ => hball_vol (u i) (by norm_num)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hrhs : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (5 / 4)) =
      ENNReal.ofReal ((5 : ℝ) ^ d * (1 / 4 : ℝ) ^ d) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [hball_vol 0 (by norm_num),
      show (5 / 4 : ℝ) ^ d = (5 : ℝ) ^ d * (1 / 4 : ℝ) ^ d by rw [← mul_pow]; norm_num]
  rw [hlhs, hrhs] at hvol_le
  have hpos : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
    ne_of_gt (Metric.measure_ball_pos volume 0 zero_lt_one)
  have htop : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
    ne_of_lt (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1))
  have hofReal :
      ENNReal.ofReal ((T.card : ℝ) * (1 / 4 : ℝ) ^ d) ≤
        ENNReal.ofReal ((5 : ℝ) ^ d * (1 / 4 : ℝ) ^ d) :=
    (ENNReal.mul_le_mul_iff_left hpos htop).mp hvol_le
  have hreal : (T.card : ℝ) * (1 / 4 : ℝ) ^ d ≤ (5 : ℝ) ^ d * (1 / 4 : ℝ) ^ d :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hofReal
  have hle : (T.card : ℝ) ≤ (5 : ℝ) ^ d :=
    le_of_mul_le_mul_right hreal (pow_pos (by norm_num : (0 : ℝ) < 1 / 4) d)
  exact_mod_cast hle

/-- Greedy maximal `(1/2)`-separated subset of a finite set in a metric space. -/
private theorem exists_maximal_half_separated {ι E : Type*} [PseudoMetricSpace E]
    (S : Finset ι) (u : ι → E) :
    ∃ T ⊆ S,
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → (1 / 2 : ℝ) ≤ dist (u i) (u j)) ∧
      (∀ i ∈ S, ∃ j ∈ T, dist (u i) (u j) < 1 / 2) := by
  classical
  let good : Finset (Finset ι) :=
    S.powerset.filter (fun T => ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (1 / 2 : ℝ) ≤ dist (u i) (u j))
  have hemp : ∅ ∈ good := by simp [good]
  obtain ⟨T, hTmem, hTmax⟩ := good.exists_max_image Finset.card ⟨∅, hemp⟩
  have hTprop := Finset.mem_filter.mp hTmem
  refine ⟨T, Finset.mem_powerset.mp hTprop.1, hTprop.2, ?_⟩
  intro i hiS
  by_contra hnone
  push Not at hnone
  have hi_not : i ∉ T := by
    intro hiT
    have h0 := hnone i hiT
    rw [dist_self] at h0
    linarith
  have hins_mem : insert i T ∈ good := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset_iff.mpr ⟨hiS, Finset.mem_powerset.mp hTprop.1⟩, ?_⟩
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hxT <;>
      rcases Finset.mem_insert.mp hy with rfl | hyT
    · exact absurd rfl hxy
    · exact hnone y hyT
    · rw [dist_comm]; exact hnone x hxT
    · exact hTprop.2 x hxT y hyT hxy
  have hle := hTmax (insert i T) hins_mem
  rw [Finset.card_insert_of_notMem hi_not] at hle
  omega

/-- Cosine-law cone lemma: if two nonzero vectors `a, b` satisfy `‖a‖ ≤ ‖b‖` and their unit
directions are within distance `< 1`, then `‖a - b‖ < ‖b‖`. -/
private theorem norm_sub_lt_of_dir_dist_lt_one {d : ℕ}
    {a b : EuclideanSpace ℝ (Fin d)} (ha : 0 < ‖a‖) (hb : 0 < ‖b‖)
    (hab : ‖a‖ ≤ ‖b‖)
    (hang : dist ((‖a‖)⁻¹ • a) ((‖b‖)⁻¹ • b) < 1) :
    ‖a - b‖ < ‖b‖ := by
  have hua : ‖(‖a‖)⁻¹ • a‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ha)),
      inv_mul_cancel₀ (ne_of_gt ha)]
  have hub : ‖(‖b‖)⁻¹ • b‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hb)),
      inv_mul_cancel₀ (ne_of_gt hb)]
  have hsq_lt : ‖(‖a‖)⁻¹ • a - (‖b‖)⁻¹ • b‖ ^ 2 < 1 := by
    have h0 : 0 ≤ ‖(‖a‖)⁻¹ • a - (‖b‖)⁻¹ • b‖ := norm_nonneg _
    have hlt : ‖(‖a‖)⁻¹ • a - (‖b‖)⁻¹ • b‖ < 1 := by simpa [dist_eq_norm] using hang
    nlinarith
  rw [norm_sub_sq_real, hua, hub] at hsq_lt
  have hdot_unit : (1 / 2 : ℝ) < ⟪(‖a‖)⁻¹ • a, (‖b‖)⁻¹ • b⟫ := by linarith
  have hscale : ⟪(‖a‖)⁻¹ • a, (‖b‖)⁻¹ • b⟫ = (‖a‖⁻¹ * ‖b‖⁻¹) * ⟪a, b⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hscale] at hdot_unit
  have hprod_pos : 0 < ‖a‖ * ‖b‖ := mul_pos ha hb
  have hm := mul_lt_mul_of_pos_left hdot_unit hprod_pos
  have hcancel : (‖a‖ * ‖b‖) * ((‖a‖⁻¹ * ‖b‖⁻¹) * ⟪a, b⟫) = ⟪a, b⟫ := by
    field_simp [ne_of_gt ha, ne_of_gt hb]
  have hdot_ab : ‖a‖ * ‖b‖ * (1 / 2 : ℝ) < ⟪a, b⟫ := by linarith
  have hdiff_sq : ‖a - b‖ ^ 2 < ‖b‖ ^ 2 := by
    rw [norm_sub_sq_real]
    nlinarith [mul_le_mul_of_nonneg_left hab (le_of_lt ha)]
  nlinarith [norm_nonneg (a - b)]

/-- **Cone-Packing Reduction for `k`-NN Graphs**: every `k`-NN graph in `ℝ^d` admits
injective centers `c : Fin n → ℝ^d` and positive radii `r : Fin n → ℝ` of ply at most
`5^d * (k + 1)` such that every edge connects intersecting closed balls. -/
theorem knnGraph_exists_plyBalls {n d k : ℕ} {Γ : SimpleGraph (Fin n)}
    (h : IsKNNGraph d k Γ) :
    ∃ (c : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ),
      Function.Injective c ∧
      (∀ v, 0 < r v) ∧
      (∀ q : EuclideanSpace ℝ (Fin d),
        (Finset.univ.filter (fun v : Fin n => dist q (c v) < r v)).card ≤ 5 ^ d * (k + 1)) ∧
      (∀ u v : Fin n, Γ.Adj u v → dist (c u) (c v) ≤ r u + r v) := by
  classical
  obtain ⟨_, _, c, N, hinj, hcard, hnotself, hadj, hnear⟩ := h
  let r : Fin n → ℝ := fun v =>
    if hN : (N v).Nonempty then
      (N v).sup' hN (fun w => dist (c v) (c w))
    else if hO : (Finset.univ.erase v).Nonempty then
      (Finset.univ.erase v).inf' hO (fun w => dist (c v) (c w)) / 2
    else 1
  have hr_pos : ∀ v : Fin n, 0 < r v := by
    intro v
    dsimp only [r]
    split_ifs with hN hO
    · obtain ⟨w, hw⟩ := hN
      have hne : w ≠ v := fun heq => hnotself v (heq ▸ hw)
      have hpos : 0 < dist (c v) (c w) := dist_pos.mpr (fun heq => hne (hinj heq).symm)
      exact lt_of_lt_of_le hpos (Finset.le_sup' (fun w' => dist (c v) (c w')) hw)
    · apply div_pos _ (by norm_num)
      rw [Finset.lt_inf'_iff]
      intro w hw
      have hne : w ≠ v := (Finset.mem_erase.mp hw).1
      exact dist_pos.mpr (fun heq => hne (hinj heq).symm)
    · norm_num
  have hmem_le_r : ∀ u v : Fin n, v ∈ N u → dist (c u) (c v) ≤ r u := by
    intro u v hv
    have hN : (N u).Nonempty := ⟨v, hv⟩
    simp only [r, dif_pos hN]
    exact Finset.le_sup' (fun w => dist (c u) (c w)) hv
  have hlt_r_mem : ∀ u w : Fin n, w ≠ u → dist (c u) (c w) < r u → w ∈ N u := by
    intro u w hne hlt
    by_contra hnot
    dsimp only [r] at hlt
    split_ifs at hlt with hN hO
    · obtain ⟨v, hv, hmax⟩ := (N u).exists_mem_eq_sup' hN (fun z => dist (c u) (c z))
      rw [hmax] at hlt
      have hle := hnear u v w hv hnot hne
      linarith
    · have hmem : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ w⟩
      have hle := Finset.inf'_le (fun z => dist (c u) (c z)) hmem
      have hpos : 0 < dist (c u) (c w) := dist_pos.mpr (fun heq => hne (hinj heq).symm)
      linarith
    · exact hO ⟨w, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ w⟩⟩
  refine ⟨c, r, hinj, hr_pos, ?_, ?_⟩
  · intro q
    set S : Finset (Fin n) := Finset.univ.filter (fun v => dist q (c v) < r v)
    let S0 : Finset (Fin n) := S.filter (fun v => c v = q)
    let S1 : Finset (Fin n) := S.filter (fun v => c v ≠ q)
    have hS_eq : S = S0 ∪ S1 := by
      ext v
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
      tauto
    have hS0_le : S0.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u hu v hv
      exact hinj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
    by_cases hS1_emp : S1 = ∅
    · rw [hS_eq, hS1_emp, Finset.union_empty]
      have h5 : 1 ≤ 5 ^ d := Nat.one_le_pow d 5 (by omega)
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      calc
        S0.card ≤ 1 := hS0_le
        _ = 1 * 1 := by ring
        _ ≤ 5 ^ d * (k + 1) := Nat.mul_le_mul h5 hk1
    · have hS1_ne : S1.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS1_emp
      let uvec : Fin n → EuclideanSpace ℝ (Fin d) := fun v => (‖c v - q‖)⁻¹ • (c v - q)
      have huvec_norm : ∀ v ∈ S1, ‖uvec v‖ = 1 := by
        intro v hv
        have hne : c v - q ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hv).2
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
      obtain ⟨T, hTS1, hTsep, hTcov⟩ := exists_maximal_half_separated S1 uvec
      have hTcard : T.card ≤ 5 ^ d :=
        unitSphere_half_separated_card_le T uvec (fun i hi => huvec_norm i (hTS1 hi)) hTsep
      obtain ⟨t0, ht0⟩ : T.Nonempty := by
        obtain ⟨v0, hv0⟩ := hS1_ne
        obtain ⟨t0, ht0, _⟩ := hTcov v0 hv0
        exact ⟨t0, ht0⟩
      let C : Fin n → Finset (Fin n) := fun t =>
        let base := S1.filter (fun v => dist (uvec v) (uvec t) < 1 / 2)
        if t = t0 then base ∪ S0 else base
      have hC_card : ∀ t ∈ T, (C t).card ≤ k + 1 := by
        intro t ht
        let base := S1.filter (fun v => dist (uvec v) (uvec t) < 1 / 2)
        have hbase_ne : base.Nonempty := by
          refine ⟨t, Finset.mem_filter.mpr ⟨hTS1 ht, ?_⟩⟩
          rw [dist_self]; norm_num
        obtain ⟨vstar, hvstar_mem, hvstar_max⟩ :=
          base.exists_max_image (fun v => dist q (c v)) hbase_ne
        have hvstar_S1 : vstar ∈ S1 := (Finset.mem_filter.mp hvstar_mem).1
        have hvstar_S : vstar ∈ S := (Finset.mem_filter.mp hvstar_S1).1
        have hvstar_r : dist q (c vstar) < r vstar := (Finset.mem_filter.mp hvstar_S).2
        have hvstar_ang : dist (uvec vstar) (uvec t) < 1 / 2 := (Finset.mem_filter.mp hvstar_mem).2
        have hsub_N : (C t).erase vstar ⊆ N vstar := by
          intro u hu
          have hne : u ≠ vstar := (Finset.mem_erase.mp hu).1
          have huC : u ∈ C t := (Finset.mem_erase.mp hu).2
          have hu_dist_lt : dist (c vstar) (c u) < r vstar := by
            dsimp only [C] at huC
            by_cases hbase_u : u ∈ base
            · have huS1 : u ∈ S1 := (Finset.mem_filter.mp hbase_u).1
              have hu_ang : dist (uvec u) (uvec t) < 1 / 2 := (Finset.mem_filter.mp hbase_u).2
              have hang_uv : dist (uvec u) (uvec vstar) < 1 := by
                have htri := dist_triangle (uvec u) (uvec t) (uvec vstar)
                rw [dist_comm (uvec t) (uvec vstar)] at htri
                linarith
              have ha_pos : 0 < ‖c u - q‖ :=
                norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp huS1).2)
              have hb_pos : 0 < ‖c vstar - q‖ :=
                norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hvstar_S1).2)
              have hab_le : ‖c u - q‖ ≤ ‖c vstar - q‖ := by
                have := hvstar_max u hbase_u
                simpa [dist_eq_norm, norm_sub_rev] using this
              have hlt := norm_sub_lt_of_dir_dist_lt_one ha_pos hb_pos hab_le hang_uv
              have hsub_eq : c vstar - c u = -((c u - q) - (c vstar - q)) := by abel
              have hdist_lt : dist (c vstar) (c u) < dist q (c vstar) := by
                rw [dist_eq_norm, dist_eq_norm, hsub_eq, norm_neg, norm_sub_rev q (c vstar)]
                exact hlt
              exact hdist_lt.trans hvstar_r
            · split_ifs at huC with ht0_eq
              · rcases Finset.mem_union.mp huC with hbu | huS0
                · exact absurd hbu hbase_u
                · have hcu : c u = q := (Finset.mem_filter.mp huS0).2
                  rw [hcu, dist_comm]
                  exact hvstar_r
              · exact absurd huC hbase_u
          exact hlt_r_mem vstar u hne hu_dist_lt
        have hvstar_in_C : vstar ∈ C t := by
          dsimp only [C]
          split_ifs
          · exact Finset.mem_union_left _ hvstar_mem
          · exact hvstar_mem
        rw [← Finset.card_erase_add_one hvstar_in_C]
        exact Nat.add_le_add_right ((Finset.card_le_card hsub_N).trans (hcard vstar)) 1
      have hS_sub : S ⊆ T.biUnion C := by
        intro v hv
        rw [hS_eq] at hv
        rcases Finset.mem_union.mp hv with hv0 | hv1
        · refine Finset.mem_biUnion.mpr ⟨t0, ht0, ?_⟩
          dsimp only [C]
          rw [if_pos rfl]
          exact Finset.mem_union_right _ hv0
        · obtain ⟨t, htT, hdt⟩ := hTcov v hv1
          refine Finset.mem_biUnion.mpr ⟨t, htT, ?_⟩
          have hmem_base : v ∈ S1.filter (fun w => dist (uvec w) (uvec t) < 1 / 2) :=
            Finset.mem_filter.mpr ⟨hv1, hdt⟩
          dsimp only [C]
          split_ifs
          · exact Finset.mem_union_left _ hmem_base
          · exact hmem_base
      calc
        S.card ≤ (T.biUnion C).card := Finset.card_le_card hS_sub
        _ ≤ ∑ t ∈ T, (C t).card := Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ T, (k + 1) := Finset.sum_le_sum hC_card
        _ = T.card * (k + 1) := by simp
        _ ≤ 5 ^ d * (k + 1) := Nat.mul_le_mul_right (k + 1) hTcard
  · intro u v huv
    rcases hadj u v huv with hv | hu
    · linarith [hmem_le_r u v hv, hr_pos v]
    · rw [dist_comm]
      linarith [hmem_le_r v u hu, hr_pos u]

/-! ## Section 3: Hereditary `lambda2Star` Bounds (Zero `d`-Dependence) -/

/-- Density of `Set.range stereoProj` in `S^d` (`1 ≤ d`): every unit vector `q ∈ S^d`
can be approximated arbitrarily closely by `stereoProj v` for some `v ∈ ℝ^d`. -/
private theorem exists_stereoProj_close {d : ℕ} (hd : 1 ≤ d)
    {q : EuclideanSpace ℝ (Fin (d + 1))} (hq : ‖q‖ = 1) {η : ℝ} (hη : 0 < η) :
    ∃ v : EuclideanSpace ℝ (Fin d), ‖stereoProj v - q‖ < η := by
  by_cases hlast : q.ofLp (Fin.last d) = 1
  · -- Near the north pole `N = (0, ..., 0, 1)`: choose `v = R • e₀` with `R` large.
    have hq_rest : ∀ i : Fin d, q.ofLp (Fin.castSucc i) = 0 := by
      have hsq : ∑ i : Fin (d + 1), (q.ofLp i) ^ 2 = 1 := by
        have h1 : ‖q‖ ^ 2 = 1 := by rw [hq]; norm_num
        rw [PiLp.norm_sq_eq_of_L2] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1
      rw [Fin.sum_univ_castSucc, hlast] at hsq
      have hsum0 : ∑ i : Fin d, (q.ofLp (Fin.castSucc i)) ^ 2 = 0 := by linarith
      intro i
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum0 i
        (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi0
    let R : ℝ := 2 / η + 1
    have hR_pos : 0 < R := by positivity
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have he0 : ‖e0‖ = 1 := by simp [e0]
    let v : EuclideanSpace ℝ (Fin d) := R • e0
    have hv_norm : ‖v‖ = R := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hR_pos), he0, mul_one]
    have hinner : ⟪stereoProj v, q⟫ = (R ^ 2 - 1) / (R ^ 2 + 1) := by
      rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
      have hsum0 :
          ∑ i : Fin d, q.ofLp (Fin.castSucc i) * (stereoProj v).ofLp (Fin.castSucc i) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [hq_rest i, zero_mul]
      have hlast_s : (stereoProj v).ofLp (Fin.last d) = (R ^ 2 - 1) / (R ^ 2 + 1) := by
        simp [stereoProj, hv_norm]
      simp only [RCLike.inner_apply, conj_trivial]
      rw [hsum0, zero_add, hlast, hlast_s, one_mul]
    have hdist_sq : ‖stereoProj v - q‖ ^ 2 = 4 / (R ^ 2 + 1) := by
      rw [norm_sub_sq_real, stereoProj_norm_sq, hq, hinner]
      have hden : R ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hden]
      ring
    have hlt_sq : ‖stereoProj v - q‖ ^ 2 < η ^ 2 := by
      rw [hdist_sq, div_lt_iff₀ (by positivity : 0 < R ^ 2 + 1)]
      have hR_ge : 2 / η < R := by dsimp only [R]; linarith
      have h1 : 4 / η ^ 2 < R ^ 2 := by
        have hpos2 : 0 < 2 / η := by positivity
        have hsq : (2 / η) ^ 2 < R ^ 2 := by nlinarith
        rw [div_pow] at hsq
        norm_num at hsq
        exact hsq
      have h2 : 4 < η ^ 2 * R ^ 2 := by
        have := (div_lt_iff₀ (sq_pos_of_pos hη)).mp h1
        linarith
      nlinarith [sq_pos_of_pos hη]
    exact ⟨v, by nlinarith [norm_nonneg (stereoProj v - q)]⟩
  · -- Exact stereographic inverse for `q.ofLp (Fin.last d) ≠ 1`.
    have hq_sq : ∑ i : Fin d, (q.ofLp (Fin.castSucc i)) ^ 2 + (q.ofLp (Fin.last d)) ^ 2 = 1 := by
      have h1 : ‖q‖ ^ 2 = 1 := by rw [hq]; norm_num
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have h1m_ne : 1 - q.ofLp (Fin.last d) ≠ 0 := sub_ne_zero.mpr (Ne.symm hlast)
    let v : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i : Fin d => q.ofLp (Fin.castSucc i) / (1 - q.ofLp (Fin.last d)))
    have hv_sq : ‖v‖ ^ 2 = (1 + q.ofLp (Fin.last d)) / (1 - q.ofLp (Fin.last d)) := by
      rw [PiLp.norm_sq_eq_of_L2]
      have h1 : ∑ i : Fin d, ‖v.ofLp i‖ ^ 2 =
          (∑ i : Fin d, (q.ofLp (Fin.castSucc i)) ^ 2) / (1 - q.ofLp (Fin.last d)) ^ 2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        simp [v, Real.norm_eq_abs, sq_abs, div_pow]
      rw [h1]
      have hnum : ∑ i : Fin d, (q.ofLp (Fin.castSucc i)) ^ 2 =
          (1 - q.ofLp (Fin.last d)) * (1 + q.ofLp (Fin.last d)) := by linarith
      rw [hnum]
      field_simp [h1m_ne]
    have hstereo_eq : stereoProj v = q := by
      apply PiLp.ext
      intro idx
      refine Fin.lastCases ?_ ?_ idx
      · simp only [stereoProj, Fin.snoc_last]
        rw [hv_sq]
        field_simp [h1m_ne]
        ring
      · intro i
        simp only [stereoProj, Fin.snoc_castSucc, v]
        rw [hv_sq]
        field_simp [h1m_ne]
        ring
    exact ⟨v, by rw [hstereo_eq, sub_self, norm_zero]; exact hη⟩

/-- Centering + normalization of a unit-sphere embedding `g : Fin m → S^d` with small mean
`‖∑ μ_i g_i‖ < ε` (`ε < 1`) produces a `Fin m → Fin m → ℝ` centred unit embedding with
`sqDist f i j = ‖g i - g j‖² / (1 - ‖b‖²)`. -/
private theorem unitEmbedding_of_approx_centered {d m : ℕ} (μ : ProbMeasure m)
    {g : Fin m → EuclideanSpace ℝ (Fin (d + 1))} (hg : ∀ i, ‖g i‖ = 1)
    {ε : ℝ} (hε1 : ε < 1)
    (hmean : ‖∑ i : Fin m, μ i • g i‖ < ε) :
    ∃ f : Fin m → Fin m → ℝ,
      IsUnitEmbedding μ f ∧
      ∀ i j : Fin m, sqDist f i j ≤ ‖g i - g j‖ ^ 2 / (1 - ε ^ 2) := by
  let b : EuclideanSpace ℝ (Fin (d + 1)) := ∑ i : Fin m, μ i • g i
  have hb_lt : ‖b‖ < ε := hmean
  have hden_pos : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  have h1e_pos : 0 < 1 - ε ^ 2 := by nlinarith [norm_nonneg b]
  have hden_ge : 1 - ε ^ 2 ≤ 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  let s : ℝ := Real.sqrt (1 - ‖b‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hden_pos
  have hs_sq : s ^ 2 = 1 - ‖b‖ ^ 2 := Real.sq_sqrt (le_of_lt hden_pos)
  let fRaw : Fin m → Fin (d + 1) → ℝ := fun i l => ((g i - b).ofLp l) / s
  have hfRaw_cent : IsCentred μ fRaw := by
    intro l
    have hsum_vec : ∑ i : Fin m, μ i • (g i - b) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, μ.sum_eq_one, one_smul]
      exact sub_self b
    have hcoord := congrArg (EuclideanSpace.proj l) hsum_vec
    have hcoord' : ∑ i : Fin m, μ i * (g i - b).ofLp l = 0 := by
      rw [map_sum, map_zero] at hcoord
      simpa [EuclideanSpace.proj, smul_eq_mul] using hcoord
    have hdiv : ∑ i : Fin m, μ i * fRaw i l = (∑ i : Fin m, μ i * (g i - b).ofLp l) / s := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [fRaw]
      ring
    rw [hdiv, hcoord', zero_div]
  have hfRaw_normSq : normSq μ fRaw = 1 := by
    have hvec : ∀ i : Fin m, vecNormSq (fRaw i) = ‖g i - b‖ ^ 2 / (1 - ‖b‖ ^ 2) := by
      intro i
      unfold vecNormSq
      have h1 : ∑ l : Fin (d + 1), (fRaw i l) ^ 2 =
          (∑ l : Fin (d + 1), ((g i - b).ofLp l) ^ 2) / s ^ 2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro l _
        dsimp only [fRaw]
        rw [div_pow]
      rw [h1, hs_sq]
      congr 1
      rw [PiLp.norm_sq_eq_of_L2]
      apply Finset.sum_congr rfl
      intro l _
      simp [Real.norm_eq_abs, sq_abs]
    have hsum_norm : ∑ i : Fin m, μ i * ‖g i - b‖ ^ 2 = 1 - ‖b‖ ^ 2 := by
      have hexp : ∀ i : Fin m, μ i * ‖g i - b‖ ^ 2 =
          μ i - 2 * ⟪μ i • g i, b⟫ + μ i * ‖b‖ ^ 2 := by
        intro i
        rw [norm_sub_sq_real, hg i, real_inner_smul_left]
        ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, μ.sum_eq_one, ← sum_inner]
      change 1 - 2 * ⟪b, b⟫ + 1 * ‖b‖ ^ 2 = 1 - ‖b‖ ^ 2
      rw [real_inner_self_eq_norm_sq]
      ring
    unfold normSq
    simp_rw [hvec]
    have hdiv : ∑ i : Fin m, μ i * (‖g i - b‖ ^ 2 / (1 - ‖b‖ ^ 2)) =
        (∑ i : Fin m, μ i * ‖g i - b‖ ^ 2) / (1 - ‖b‖ ^ 2) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hdiv, hsum_norm, div_self (ne_of_gt hden_pos)]
  have hfRaw_sqDist : ∀ i j : Fin m, sqDist fRaw i j = ‖g i - g j‖ ^ 2 / (1 - ‖b‖ ^ 2) := by
    intro i j
    unfold sqDist
    have h1 : ∑ l : Fin (d + 1), (fRaw i l - fRaw j l) ^ 2 =
        (∑ l : Fin (d + 1), ((g i - g j).ofLp l) ^ 2) / s ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro l _
      dsimp only [fRaw]
      rw [← sub_div, div_pow]
      congr 2
      change (g i).ofLp l - b.ofLp l - ((g j).ofLp l - b.ofLp l) = (g i).ofLp l - (g j).ofLp l
      ring
    rw [h1, hs_sq]
    congr 1
    rw [PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro l _
    simp [Real.norm_eq_abs, sq_abs]
  obtain ⟨f, hf_norm, hf_dist, hf_cent⟩ := compress_embedding μ fRaw
  refine ⟨f, ⟨hf_cent hfRaw_cent, ?_⟩, ?_⟩
  · unfold normSq
    simp_rw [hf_norm]
    exact hfRaw_normSq
  · intro i j
    rw [hf_dist i j, hfRaw_sqDist i j]
    exact div_le_div_of_nonneg_left (sq_nonneg _) h1e_pos hden_ge

/-- Young's inequality bound on `∑ μ_i ρ_i^2` from `∑ ρ_i^d ≤ R` and `∀ i, μ_i ≤ M` (`2 ≤ d`). -/
private theorem sum_weighted_sq_le_of_sum_pow {m d : ℕ} (hd : 2 ≤ d) (μ : ProbMeasure m)
    {ρ : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {M R : ℝ} (hM : ∀ i, μ i ≤ M) (hR : 0 < R)
    (hsum : ∑ i : Fin m, (ρ i) ^ d ≤ R) :
    ∑ i : Fin m, μ i * (ρ i) ^ 2 ≤ (R * M) ^ ((2 : ℝ) / d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hM_pos : 0 < M := lt_of_lt_of_le (μ.pos ⟨0, μ.pos_n⟩) (hM ⟨0, μ.pos_n⟩)
  set S : ℝ := R * M
  have hS_pos : 0 < S := mul_pos hR hM_pos
  set α : ℝ := 2 / (d : ℝ)
  set β : ℝ := 1 - 2 / (d : ℝ)
  have hα_nn : 0 ≤ α := by positivity
  have hβ_nn : 0 ≤ β := by
    dsimp only [β]
    rw [sub_nonneg, div_le_one hd_pos]
    exact hd_ge2
  have hαβ : α + β = 1 := by dsimp only [α, β]; ring
  have hpt : ∀ i : Fin m,
      (ρ i) ^ 2 ≤ S ^ α * (α * ((ρ i) ^ d / S) + β) := by
    intro i
    have hx_nn : 0 ≤ (ρ i) ^ d / S := div_nonneg (pow_nonneg (hρ i) d) (le_of_lt hS_pos)
    have ham := Real.geom_mean_le_arith_mean2_weighted hα_nn hβ_nn hx_nn zero_le_one hαβ
    rw [Real.one_rpow, mul_one, mul_one] at ham
    have hrpow_eq : ((ρ i) ^ d / S) ^ α = (ρ i) ^ 2 / S ^ α := by
      rw [Real.div_rpow (pow_nonneg (hρ i) d) (le_of_lt hS_pos), ← Real.rpow_natCast (ρ i) d,
        ← Real.rpow_mul (hρ i)]
      have hexp : (d : ℝ) * α = (2 : ℕ) := by
        dsimp only [α]; field_simp [ne_of_gt hd_pos]; norm_num
      rw [hexp, Real.rpow_natCast]
    rw [hrpow_eq, div_le_iff₀ (Real.rpow_pos_of_pos hS_pos α)] at ham
    linarith [mul_comm (α * ((ρ i) ^ d / S) + β) (S ^ α)]
  calc
    ∑ i : Fin m, μ i * (ρ i) ^ 2
        ≤ ∑ i : Fin m, μ i * (S ^ α * (α * ((ρ i) ^ d / S) + β)) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hpt i) (le_of_lt (μ.pos i)))
    _ = S ^ α * (α / S * (∑ i : Fin m, μ i * (ρ i) ^ d) + β * (∑ i : Fin m, μ i)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ ≤ S ^ α * (α / S * (M * R) + β * 1) := by
          rw [μ.sum_eq_one]
          have hmul_sum : ∑ i : Fin m, μ i * (ρ i) ^ d ≤ M * R := by
            calc
              ∑ i : Fin m, μ i * (ρ i) ^ d
                  ≤ ∑ i : Fin m, M * (ρ i) ^ d :=
                    Finset.sum_le_sum (fun i _ =>
                      mul_le_mul_of_nonneg_right (hM i) (pow_nonneg (hρ i) d))
              _ = M * ∑ i : Fin m, (ρ i) ^ d := (Finset.mul_sum _ _ _).symm
              _ ≤ M * R := mul_le_mul_of_nonneg_left hsum (le_of_lt hM_pos)
          have h1 : α / S * (∑ i : Fin m, μ i * (ρ i) ^ d) ≤ α / S * (M * R) :=
            mul_le_mul_of_nonneg_left hmul_sum (div_nonneg hα_nn (le_of_lt hS_pos))
          exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (Real.rpow_pos_of_pos hS_pos α))
    _ = S ^ α := by
          have hcancel : α / S * (M * R) = α := by
            dsimp only [S]
            field_simp [ne_of_gt hR, ne_of_gt hM_pos]
          rw [hcancel, mul_one, hαβ, mul_one]

/-- **Hereditary `lambda2Star` bound for `k`-NN graphs (`2 ≤ d`)** with an explicit absolute
constant and **ZERO `d`-dependence**:
for any `IsKNNGraph d k Γ` (`2 ≤ d`), any induced subgraph `Γ.comap ι` (`ι : Fin m ↪ Fin n`),
and any `μ : ProbMeasure m` with `∀ i, μ i ≤ M`,
`λ₂*(Γ.comap ι, μ) ≤ 819200 * ((k + 1) * M)^(2 / d)`. -/
theorem knnGraph_lambda2Star_le {n m d k : ℕ} (hd : 2 ≤ d)
    {Γ : SimpleGraph (Fin n)} (h : IsKNNGraph d k Γ)
    (ι : Fin m ↪ Fin n) (μ : ProbMeasure m) {M : ℝ} (hM : ∀ i : Fin m, μ i ≤ M) :
    lambda2Star (Γ.comap ι) μ ≤ 819200 * (((k : ℝ) + 1) * M) ^ ((2 : ℝ) / d) := by
  classical
  have hk1 : 1 ≤ k := h.2.1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hM_pos : 0 < M := lt_of_lt_of_le (μ.pos ⟨0, μ.pos_n⟩) (hM ⟨0, μ.pos_n⟩)
  -- Fallback when `M > 1 / 2`: `(k + 1) * M ≥ 1`, so `λ₂* ≤ 2 ≤ 819200 * ((k + 1) M)^(2/d)`.
  by_cases hM_half : M ≤ 1 / 2
  · obtain ⟨c, r, hinj, hr_pos, hply, hadj⟩ := knnGraph_exists_plyBalls h
    -- Stereographic image of each ball `B(c (ι i), r (ι i))`.
    let p : Fin m → EuclideanSpace ℝ (Fin (d + 1)) := fun i => stereoProj (c (ι i))
    have hp_norm : ∀ i, ‖p i‖ = 1 := fun i => stereoProj_norm_eq_one (c (ι i))
    have hp_inj : Function.Injective p := stereoProj_injective.comp (hinj.comp ι.injective)
    have hcaps : ∀ i : Fin m,
        ∃ (a : EuclideanSpace ℝ (Fin (d + 1))) (ρ : ℝ),
          ‖a‖ = 1 ∧ 0 < ρ ∧ ρ < 2 ∧
          (∀ v : EuclideanSpace ℝ (Fin d),
            dist v (c (ι i)) < r (ι i) ↔ ‖stereoProj v - a‖ < ρ) ∧
          (∀ v : EuclideanSpace ℝ (Fin d),
            dist v (c (ι i)) ≤ r (ι i) ↔ ‖stereoProj v - a‖ ≤ ρ) := by
      intro i
      obtain ⟨a, ρ, ha, hρ0, hρ2, hlt, hle, _⟩ := stereoProj_mem_ball_iff (c (ι i)) (hr_pos (ι i))
      exact ⟨a, ρ, ha, hρ0, hρ2, hlt, hle⟩
    choose a ρ ha_norm hρ_pos hρ_lt2 hcap_lt hcap_le using hcaps
    -- Prove `lambda2Star (Γ.comap ι) μ ≤ 819200 * ((k + 1) M)^(2/d) + η` for every `η > 0`.
    set B : ℝ := 819200 * (((k : ℝ) + 1) * M) ^ ((2 : ℝ) / d)
    have hB_pos : 0 < B := by positivity
    apply le_of_forall_pos_le_add
    intro η hη
    -- Choose `ε ∈ (0, 1 / 2)` small enough that `B / (1 - ε²) ≤ B + η`.
    let ε : ℝ := min (1 / 2) (Real.sqrt (η / (2 * (B + η))))
    have hε_pos : 0 < ε := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
    have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hε_sq : ε ^ 2 ≤ η / (2 * (B + η)) := by
      have h1 : ε ≤ Real.sqrt (η / (2 * (B + η))) := min_le_right _ _
      have h2 := pow_le_pow_left₀ (le_of_lt hε_pos) h1 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    obtain ⟨x, hx_lt1, hmean⟩ :=
      exists_mobius_approx_centered hp_norm hp_inj μ (fun i => (hM i).trans hM_half) hε_pos
    -- Transform each cap by `mobiusMap x`.
    have hmob_caps : ∀ i : Fin m,
        ∃ (a' : EuclideanSpace ℝ (Fin (d + 1))) (ρ' : ℝ),
          ‖a'‖ = 1 ∧ 0 < ρ' ∧ ρ' < 2 ∧
          (∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
            (‖q - a i‖ < ρ i ↔ ‖mobiusMap x q - a'‖ < ρ')) ∧
          (∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
            (‖q - a i‖ ≤ ρ i ↔ ‖mobiusMap x q - a'‖ ≤ ρ')) := by
      intro i
      obtain ⟨a', ρ', ha', hρ'0, hρ'2, hlt, hle, _⟩ :=
        mobiusMap_cap_iff hx_lt1 (ha_norm i) (hρ_pos i) (hρ_lt2 i)
      exact ⟨a', ρ', ha', hρ'0, hρ'2, hlt, hle⟩
    choose a' ρ' ha'_norm hρ'_pos hρ'_lt2 hmob_lt hmob_le using hmob_caps
    -- Verify pointwise ply `≤ 5^d * (k + 1)` of the transformed caps on `S^d`.
    have hply_sphere : ∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
        (∑ _i ∈ Finset.univ.filter (fun i : Fin m => ‖q - a' i‖ < ρ' i), (1 : ℝ)) ≤
          ((5 ^ d * (k + 1) : ℕ) : ℝ) := by
      intro q hq
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      let q0 : EuclideanSpace ℝ (Fin (d + 1)) := mobiusMap (-x) q
      have hnx : ‖-x‖ < 1 := by rwa [norm_neg]
      have hq0_norm : ‖q0‖ = 1 := mobiusMap_norm_eq_one hnx hq
      have hmq0 : mobiusMap x q0 = q := by
        have := mobiusMap_involutive hnx hq
        simpa [q0, neg_neg] using this
      set I : Finset (Fin m) := Finset.univ.filter (fun i => ‖q - a' i‖ < ρ' i)
      have hI_iff : ∀ i ∈ I, ‖q0 - a i‖ < ρ i := by
        intro i hi
        have h1 : ‖q - a' i‖ < ρ' i := (Finset.mem_filter.mp hi).2
        rw [← hmq0] at h1
        exact (hmob_lt i q0 hq0_norm).mpr h1
      by_cases hIne : I.Nonempty
      · let margin : ℝ := I.inf' hIne (fun i => ρ i - ‖q0 - a i‖)
        have hmargin_pos : 0 < margin := by
          rw [Finset.lt_inf'_iff]
          intro i hi
          linarith [hI_iff i hi]
        obtain ⟨v, hv⟩ := exists_stereoProj_close (by omega : 1 ≤ d) hq0_norm hmargin_pos
        have hsub : I.image ι ⊆ Finset.univ.filter (fun w : Fin n => dist v (c w) < r w) := by
          intro w hw
          obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hcap_lt i v]
          have htri : ‖stereoProj v - a i‖ ≤ ‖stereoProj v - q0‖ + ‖q0 - a i‖ := by
            calc
              ‖stereoProj v - a i‖ = ‖(stereoProj v - q0) + (q0 - a i)‖ := by congr 1; abel
              _ ≤ ‖stereoProj v - q0‖ + ‖q0 - a i‖ := norm_add_le _ _
          have hmle : margin ≤ ρ i - ‖q0 - a i‖ :=
            Finset.inf'_le (fun j => ρ j - ‖q0 - a j‖) hiI
          linarith
        have hcard_le : I.card ≤ 5 ^ d * (k + 1) := by
          calc
            I.card = (I.image ι).card := (Finset.card_image_of_injective I ι.injective).symm
            _ ≤ (Finset.univ.filter (fun w : Fin n => dist v (c w) < r w)).card :=
              Finset.card_le_card hsub
            _ ≤ 5 ^ d * (k + 1) := hply v
        exact_mod_cast hcard_le
      · rw [Finset.not_nonempty_iff_eq_empty.mp hIne, Finset.card_empty]
        exact_mod_cast Nat.zero_le (5 ^ d * (k + 1))
    -- Radial-cone volume packing gives `∑ (ρ' i)^d ≤ 16 * 80^d * (k + 1)`.
    have hsum_pow : ∑ i : Fin m, (ρ' i) ^ d ≤ 16 * (80 : ℝ) ^ d * ((k : ℝ) + 1) := by
      have hsharp := radialCone_weighted_cap_bound_sharp ha'_norm hρ'_pos (fun _ => zero_le_one)
        (Nat.cast_nonneg _) hply_sphere
      have hstep : ∑ i : Fin m, (ρ' i) ^ d ≤
          (2 : ℝ) ^ d * ∑ i : Fin m, (1 : ℝ) * (min (ρ' i) 1) ^ d := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        rw [one_mul]
        have hle : ρ' i ≤ 2 * min (ρ' i) 1 := by
          rcases le_total (ρ' i) 1 with h1 | h1
          · rw [min_eq_left h1]; linarith [hρ'_pos i]
          · rw [min_eq_right h1]; linarith [hρ'_lt2 i]
        have hpow := pow_le_pow_left₀ (le_of_lt (hρ'_pos i)) hle d
        rwa [mul_pow] at hpow
      have hmul := mul_le_mul_of_nonneg_left hsharp (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d)
      have hcast : ((5 ^ d * (k + 1) : ℕ) : ℝ) = (5 : ℝ) ^ d * ((k : ℝ) + 1) := by push_cast; ring
      have heq : (2 : ℝ) ^ d * (16 * (8 : ℝ) ^ d * ((5 ^ d * (k + 1) : ℕ) : ℝ)) =
          16 * (80 : ℝ) ^ d * ((k : ℝ) + 1) := by
        rw [hcast]
        have h80 : (2 : ℝ) ^ d * (8 : ℝ) ^ d * (5 : ℝ) ^ d = (80 : ℝ) ^ d := by
          rw [← mul_pow, ← mul_pow]; norm_num
        calc
          (2 : ℝ) ^ d * (16 * (8 : ℝ) ^ d * ((5 : ℝ) ^ d * ((k : ℝ) + 1)))
              = 16 * ((2 : ℝ) ^ d * (8 : ℝ) ^ d * (5 : ℝ) ^ d) * ((k : ℝ) + 1) := by ring
          _ = 16 * (80 : ℝ) ^ d * ((k : ℝ) + 1) := by rw [h80]
      linarith
    -- Construct centred unit embedding `f` from `g i = mobiusMap x (p i)`.
    let g : Fin m → EuclideanSpace ℝ (Fin (d + 1)) := fun i => mobiusMap x (p i)
    have hg_norm : ∀ i, ‖g i‖ = 1 := fun i => mobiusMap_norm_eq_one hx_lt1 (hp_norm i)
    obtain ⟨f, hf_unit, hf_dist⟩ := unitEmbedding_of_approx_centered μ hg_norm hε_lt1 hmean
    -- Feasible dual pair `y i = 8 * (ρ' i)^2 / (1 - ε^2)` for `f` on `Γ.comap ι`.
    have h1e_pos : 0 < 1 - ε ^ 2 := by nlinarith
    let y : Fin m → ℝ := fun i => 8 * (ρ' i) ^ 2 / (1 - ε ^ 2)
    have hy_feas : IsFeasibleDualPair (Γ.comap ι) f y := by
      refine ⟨fun i => div_nonneg (by positivity) (le_of_lt h1e_pos), fun i j hij => ?_⟩
      have hdist_ij : dist (c (ι i)) (c (ι j)) ≤ r (ι i) + r (ι j) := hadj (ι i) (ι j) hij
      -- Midpoint witness `w ∈ closedBall (c (ι i)) (r (ι i)) ∩ closedBall (c (ι j)) (r (ι j))`.
      have hsum_r : 0 < r (ι i) + r (ι j) := add_pos (hr_pos (ι i)) (hr_pos (ι j))
      let t : ℝ := r (ι i) / (r (ι i) + r (ι j))
      have ht0 : 0 ≤ t := div_nonneg (le_of_lt (hr_pos (ι i))) (le_of_lt hsum_r)
      have ht1 : t ≤ 1 := (div_le_one hsum_r).mpr (by linarith [hr_pos (ι j)])
      let w : EuclideanSpace ℝ (Fin d) := c (ι i) + t • (c (ι j) - c (ι i))
      have hwi : dist w (c (ι i)) ≤ r (ι i) := by
        rw [dist_eq_norm, show w - c (ι i) = t • (c (ι j) - c (ι i)) by dsimp [w]; abel,
          norm_smul, Real.norm_of_nonneg ht0, ← dist_eq_norm, dist_comm]
        calc
          t * dist (c (ι i)) (c (ι j)) ≤ t * (r (ι i) + r (ι j)) :=
            mul_le_mul_of_nonneg_left hdist_ij ht0
          _ = r (ι i) := div_mul_cancel₀ _ (ne_of_gt hsum_r)
      have hwj : dist w (c (ι j)) ≤ r (ι j) := by
        rw [dist_eq_norm,
          show w - c (ι j) = (1 - t) • (c (ι i) - c (ι j)) by
            dsimp [w]; module,
          norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm]
        calc
          (1 - t) * dist (c (ι i)) (c (ι j)) ≤ (1 - t) * (r (ι i) + r (ι j)) :=
            mul_le_mul_of_nonneg_left hdist_ij (by linarith)
          _ = r (ι j) := by
            dsimp only [t]
            field_simp [ne_of_gt hsum_r]
            ring
      let qw : EuclideanSpace ℝ (Fin (d + 1)) := mobiusMap x (stereoProj w)
      have hgi_a' : ‖g i - a' i‖ < ρ' i :=
        (hmob_lt i (p i) (hp_norm i)).mp ((hcap_lt i (c (ι i))).mp (by simp [hr_pos (ι i)]))
      have hgj_a' : ‖g j - a' j‖ < ρ' j :=
        (hmob_lt j (p j) (hp_norm j)).mp ((hcap_lt j (c (ι j))).mp (by simp [hr_pos (ι j)]))
      have hqw_i : ‖qw - a' i‖ ≤ ρ' i :=
        (hmob_le i (stereoProj w) (stereoProj_norm_eq_one w)).mp ((hcap_le i w).mp hwi)
      have hqw_j : ‖qw - a' j‖ ≤ ρ' j :=
        (hmob_le j (stereoProj w) (stereoProj_norm_eq_one w)).mp ((hcap_le j w).mp hwj)
      have htri : ‖g i - g j‖ ≤ 2 * ρ' i + 2 * ρ' j := by
        have h1 : ‖g i - qw‖ ≤ ‖g i - a' i‖ + ‖qw - a' i‖ := by
          calc
            ‖g i - qw‖ = ‖(g i - a' i) - (qw - a' i)‖ := by congr 1; abel
            _ ≤ ‖g i - a' i‖ + ‖qw - a' i‖ := norm_sub_le _ _
        have h2 : ‖qw - g j‖ ≤ ‖qw - a' j‖ + ‖g j - a' j‖ := by
          calc
            ‖qw - g j‖ = ‖(qw - a' j) - (g j - a' j)‖ := by congr 1; abel
            _ ≤ ‖qw - a' j‖ + ‖g j - a' j‖ := norm_sub_le _ _
        have h3 : ‖g i - g j‖ ≤ ‖g i - qw‖ + ‖qw - g j‖ := by
          calc
            ‖g i - g j‖ = ‖(g i - qw) + (qw - g j)‖ := by congr 1; abel
            _ ≤ ‖g i - qw‖ + ‖qw - g j‖ := norm_add_le _ _
        linarith
      have hsq_g : ‖g i - g j‖ ^ 2 ≤ 8 * (ρ' i) ^ 2 + 8 * (ρ' j) ^ 2 := by
        have hsq1 : ‖g i - g j‖ ^ 2 ≤ (2 * ρ' i + 2 * ρ' j) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (ρ' i - ρ' j)]
      calc
        sqDist f i j ≤ ‖g i - g j‖ ^ 2 / (1 - ε ^ 2) := hf_dist i j
        _ ≤ (8 * (ρ' i) ^ 2 + 8 * (ρ' j) ^ 2) / (1 - ε ^ 2) :=
          div_le_div_of_nonneg_right hsq_g (le_of_lt h1e_pos)
        _ = y i + y j := by dsimp only [y]; ring
    -- Apply dual-pair bound `lambda2Star ≤ ∑ μ i * y i`.
    have hlam_le_y : lambda2Star (Γ.comap ι) μ ≤ ∑ i : Fin m, μ i * y i := by
      have hbdd : BddBelow { r : ℝ | ∃ f' : Fin m → Fin m → ℝ,
          IsUnitEmbedding μ f' ∧ r = supDirichletEnergy (Γ.comap ι) μ f' } := by
        refine ⟨0, ?_⟩
        rintro r ⟨f', _, rfl⟩
        exact le_csSup (supDirichletEnergy_set_bddAbove (Γ.comap ι) μ f')
          ⟨fun _ _ => 0, zero_mem_admissibleWeights (Γ.comap ι) μ, by simp [dirichletEnergy]⟩
      have hle_sup : lambda2Star (Γ.comap ι) μ ≤ supDirichletEnergy (Γ.comap ι) μ f :=
        csInf_le hbdd ⟨f, hf_unit, rfl⟩
      have hbi := isBidirectedOf_bidirectedDigraph (Γ.comap ι)
      have hcost := embedCost_le_two_dualPair hbi.adj_of_arc μ.pos hy_feas
      have hcap_eq : vertexCostCapacities (bidirectedDigraph (Γ.comap ι)) μ μ.pos =
          vertexCapacities (bidirectedDigraph (Γ.comap ι)) μ := rfl
      rw [hcap_eq, embedCost_bidirected_eq_two_sup_dirichlet hbi μ f] at hcost
      linarith
    -- Bound `∑ μ i * (ρ' i)^2` via Young's inequality and cancel `d`-dependence.
    have hsum_sq : ∑ i : Fin m, μ i * (ρ' i) ^ 2 ≤
        102400 * (((k : ℝ) + 1) * M) ^ ((2 : ℝ) / d) := by
      have hyoung := sum_weighted_sq_le_of_sum_pow hd μ (fun i => le_of_lt (hρ'_pos i)) hM
        (by positivity : 0 < 16 * (80 : ℝ) ^ d * ((k : ℝ) + 1)) hsum_pow
      have hfactor :
          (16 * (80 : ℝ) ^ d * ((k : ℝ) + 1) * M) ^ ((2 : ℝ) / d) ≤
            102400 * (((k : ℝ) + 1) * M) ^ ((2 : ℝ) / d) := by
        rw [show 16 * (80 : ℝ) ^ d * ((k : ℝ) + 1) * M =
          (16 * (80 : ℝ) ^ d) * (((k : ℝ) + 1) * M) by ring,
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by norm_num) (by positivity)]
        have h80 : ((80 : ℝ) ^ d) ^ ((2 : ℝ) / d) = 6400 := by
          rw [← Real.rpow_natCast (80 : ℝ) d, ← Real.rpow_mul (by norm_num)]
          have hexp : (d : ℝ) * ((2 : ℝ) / d) = (2 : ℕ) := by
            field_simp [ne_of_gt hd_pos]; norm_num
          rw [hexp, Real.rpow_natCast]
          norm_num
        have h16 : (16 : ℝ) ^ ((2 : ℝ) / d) ≤ 16 := by
          have hexp_le : (2 : ℝ) / d ≤ 1 :=
            (div_le_one hd_pos).mpr (by exact_mod_cast hd)
          calc
            (16 : ℝ) ^ ((2 : ℝ) / d) ≤ (16 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
            _ = 16 := Real.rpow_one 16
        rw [h80]
        have hkm_nn : 0 ≤ (((k : ℝ) + 1) * M) ^ ((2 : ℝ) / d) := by positivity
        nlinarith
      exact hyoung.trans hfactor
    have hsum_y : ∑ i : Fin m, μ i * y i ≤ B / (1 - ε ^ 2) := by
      have heq : ∑ i : Fin m, μ i * y i =
          (8 * ∑ i : Fin m, μ i * (ρ' i) ^ 2) / (1 - ε ^ 2) := by
        rw [Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [y]
        ring
      rw [heq]
      apply div_le_div_of_nonneg_right _ (le_of_lt h1e_pos)
      dsimp only [B]
      linarith
    have hB_div : B / (1 - ε ^ 2) ≤ B + η := by
      rw [div_le_iff₀ h1e_pos]
      have h1 : (B + η) * ε ^ 2 ≤ η / 2 := by
        have hm := mul_le_mul_of_nonneg_left hε_sq (by linarith : 0 ≤ B + η)
        have hcancel : (B + η) * (η / (2 * (B + η))) = η / 2 := by
          field_simp [ne_of_gt (by linarith : 0 < B + η)]
        linarith
      nlinarith
    linarith
  · push Not at hM_half
    have hkm_ge1 : 1 ≤ ((k : ℝ) + 1) * M := by
      have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith
    have hrpow_ge1 : 1 ≤ (((k : ℝ) + 1) * M) ^ ((2 : ℝ) / d) :=
      Real.one_le_rpow hkm_ge1 (by positivity)
    have h2 := lambda2Star_le_two (Γ.comap ι) μ
    linarith

/-- **Hereditary `lambda2Star` bound for `1`-dimensional `k`-NN graphs (`d = 1`)** via a
weighted median separator:
`λ₂*(Γ.comap ι, μ) ≤ 60 * (k + 1) * M`. -/
theorem knnGraph_one_lambda2Star_le {n m k : ℕ}
    {Γ : SimpleGraph (Fin n)} (h : IsKNNGraph 1 k Γ)
    (ι : Fin m ↪ Fin n) (μ : ProbMeasure m) {M : ℝ} (hM : ∀ i : Fin m, μ i ≤ M) :
    lambda2Star (Γ.comap ι) μ ≤ 60 * ((k : ℝ) + 1) * M := by
  classical
  obtain ⟨c, r, _, hr_pos, hply, hadj⟩ := knnGraph_exists_plyBalls h
  let x : Fin m → ℝ := fun i => (c (ι i)).ofLp 0
  let rad : Fin m → ℝ := fun i => r (ι i)
  have hrad_pos : ∀ i, 0 < rad i := fun i => hr_pos (ι i)
  -- Pick a weighted median `t0` of `x` under `μ`.
  let vals : Finset ℝ := Finset.univ.image x
  let big : Finset ℝ :=
    vals.filter (fun t => 1 / 2 ≤ μ.measure (Finset.univ.filter (fun i => x i ≤ t)))
  have hvals_ne : vals.Nonempty := ⟨x ⟨0, μ.pos_n⟩, Finset.mem_image_of_mem x (Finset.mem_univ _)⟩
  have hbig_ne : big.Nonempty := by
    obtain ⟨tmax, htmax_mem, htmax_ge⟩ := vals.exists_max_image (fun s => s) hvals_ne
    refine ⟨tmax, Finset.mem_filter.mpr ⟨htmax_mem, ?_⟩⟩
    have hall : Finset.univ.filter (fun i : Fin m => x i ≤ tmax) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact htmax_ge (x i) (Finset.mem_image_of_mem x (Finset.mem_univ i))
    rw [hall, μ.measure_univ]
    norm_num
  obtain ⟨t0, ht0_mem, ht0_min⟩ := big.exists_min_image (fun s => s) hbig_ne
  have ht0_ge : 1 / 2 ≤ μ.measure (Finset.univ.filter (fun i => x i ≤ t0)) :=
    (Finset.mem_filter.mp ht0_mem).2
  have ht0_lt : μ.measure (Finset.univ.filter (fun i => x i < t0)) < 1 / 2 := by
    by_cases hlt_ne : (vals.filter (fun t => t < t0)).Nonempty
    · obtain ⟨t1, ht1_mem, ht1_max⟩ :=
        (vals.filter (fun t => t < t0)).exists_max_image (fun s => s) hlt_ne
      have ht1_vals : t1 ∈ vals := (Finset.mem_filter.mp ht1_mem).1
      have ht1_lt : t1 < t0 := (Finset.mem_filter.mp ht1_mem).2
      have hset_eq : Finset.univ.filter (fun i : Fin m => x i < t0) =
          Finset.univ.filter (fun i : Fin m => x i ≤ t1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hi
          exact ht1_max (x i) (Finset.mem_filter.mpr
            ⟨Finset.mem_image_of_mem x (Finset.mem_univ i), hi⟩)
        · intro hi
          exact lt_of_le_of_lt hi ht1_lt
      rw [hset_eq]
      by_contra hge
      push Not at hge
      have ht1_big : t1 ∈ big := Finset.mem_filter.mpr ⟨ht1_vals, hge⟩
      have := ht0_min t1 ht1_big
      linarith
    · have hemp : Finset.univ.filter (fun i : Fin m => x i < t0) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        exact hlt_ne ⟨x i, Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem x (Finset.mem_univ i), (Finset.mem_filter.mp hi).2⟩⟩
      rw [hemp]
      simp [ProbMeasure.measure]
  -- Choose `t > t0` avoiding all interval endpoints `{x i - rad i, x i + rad i}` and within
  -- `min_i rad i` and `min_{x i > t0} (x i - t0)` of `t0`.
  let bad : Finset ℝ :=
    (Finset.univ.image (fun i : Fin m => x i - rad i)) ∪
    (Finset.univ.image (fun i : Fin m => x i + rad i)) ∪
    (Finset.univ.image x)
  let posGaps : Finset ℝ :=
    (bad.filter (fun b => t0 < b)).image (fun b => b - t0) ∪
    Finset.univ.image rad
  have hposGaps_ne : posGaps.Nonempty :=
    ⟨rad ⟨0, μ.pos_n⟩, Finset.mem_union_right _ (Finset.mem_image_of_mem rad (Finset.mem_univ _))⟩
  obtain ⟨δ, hδ_mem, hδ_min⟩ := posGaps.exists_min_image (fun s => s) hposGaps_ne
  have hδ_pos : 0 < δ := by
    rcases Finset.mem_union.mp hδ_mem with h1 | h2
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h1
      linarith [(Finset.mem_filter.mp hb).2]
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
      exact hrad_pos i
  let t : ℝ := t0 + δ / 2
  have ht_avoid_bad : ∀ b ∈ bad, b ≠ t := by
    intro b hb heq
    have hgt : t0 < b := by rw [heq]; dsimp only [t]; linarith
    have hgap_mem : b - t0 ∈ posGaps :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hb, hgt⟩))
    have hle := hδ_min (b - t0) hgap_mem
    dsimp only [t] at heq
    linarith
  have ht_lt_rad : ∀ i : Fin m, δ / 2 < rad i := by
    intro i
    have hle := hδ_min (rad i)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem rad (Finset.mem_univ i)))
    linarith
  -- Separator `Z = {i | |t - x i| < rad i}` has size `≤ 5 * (k + 1)`.
  let Z : Finset (Fin m) := Finset.univ.filter (fun i => |t - x i| < rad i)
  have hZ_card : (Z.card : ℝ) ≤ 5 * ((k : ℝ) + 1) := by
    let q : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => t)
    have hsub : Z.image ι ⊆ Finset.univ.filter (fun v : Fin n => dist q (c v) < r v) := by
      intro v hv
      obtain ⟨i, hiZ, rfl⟩ := Finset.mem_image.mp hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hdist : dist q (c (ι i)) = |t - x i| := by
        rw [dist_eq_norm, PiLp.norm_eq_of_L2]
        simp [q, x, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      rw [hdist]
      exact (Finset.mem_filter.mp hiZ).2
    have hnat : Z.card ≤ 5 ^ 1 * (k + 1) := by
      calc
        Z.card = (Z.image ι).card := (Finset.card_image_of_injective Z ι.injective).symm
        _ ≤ (Finset.univ.filter (fun v : Fin n => dist q (c v) < r v)).card :=
          Finset.card_le_card hsub
        _ ≤ 5 ^ 1 * (k + 1) := hply q
    have hcast : (Z.card : ℝ) ≤ ((5 ^ 1 * (k + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith
  -- Every edge of `(Γ.comap ι) - Z` stays on the same side of `t`.
  have hno_cross : ∀ u v : Fin m, u ∉ Z → v ∉ Z → (Γ.comap ι).Adj u v →
      (x u < t ↔ x v < t) := by
    intro u v huZ hvZ huv
    have hdist : |x u - x v| ≤ rad u + rad v := by
      have h1 := hadj (ι u) (ι v) huv
      have h2 : dist (c (ι u)) (c (ι v)) = |x u - x v| := by
        rw [dist_eq_norm, PiLp.norm_eq_of_L2]
        simp [x, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      rwa [h2] at h1
    have hu_out : rad u ≤ |t - x u| := by
      by_contra hlt; push Not at hlt
      exact huZ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩)
    have hv_out : rad v ≤ |t - x v| := by
      by_contra hlt; push Not at hlt
      exact hvZ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩)
    have hu_ne_r : x u + rad u ≠ t := ht_avoid_bad _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))))
    have hv_ne_l : x v - rad v ≠ t := ht_avoid_bad _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))))
    have hv_ne_r : x v + rad v ≠ t := ht_avoid_bad _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))))
    have hu_ne_l : x u - rad u ≠ t := ht_avoid_bad _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))))
    have hu_ne_t : x u ≠ t := ht_avoid_bad _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
    have hv_ne_t : x v ≠ t := ht_avoid_bad _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    constructor
    · intro hu_lt
      by_contra hv_ge
      push Not at hv_ge
      have hv_gt : t < x v := lt_of_le_of_ne hv_ge hv_ne_t.symm
      rw [abs_of_pos (by linarith)] at hu_out
      rw [abs_of_neg (by linarith)] at hv_out
      have h1 : x u + rad u < t := lt_of_le_of_ne (by linarith) hu_ne_r
      have h2 : t < x v - rad v := lt_of_le_of_ne (by linarith) hv_ne_l.symm
      rw [abs_of_neg (by linarith)] at hdist
      linarith
    · intro hv_lt
      by_contra hu_ge
      push Not at hu_ge
      have hu_gt : t < x u := lt_of_le_of_ne hu_ge hu_ne_t.symm
      rw [abs_of_neg (by linarith)] at hu_out
      rw [abs_of_pos (by linarith)] at hv_out
      have h1 : x v + rad v < t := lt_of_le_of_ne (by linarith) hv_ne_r
      have h2 : t < x u - rad u := lt_of_le_of_ne (by linarith) hu_ne_l.symm
      rw [abs_of_pos (by linarith)] at hdist
      linarith
  -- Every connected component of `(Γ.comap ι) - Z` has measure `≤ 1 / 2 ≤ 2 / 3`.
  have hcomp_sep : HasComponentSeparator (Γ.comap ι) μ (5 * ((k : ℝ) + 1)) (2 / 3) := by
    refine ⟨Z, hZ_card, fun comp => ?_⟩
    by_cases hne : (compVerts (Γ.comap ι) Z comp).Nonempty
    · obtain ⟨u0, hu0⟩ := hne
      obtain ⟨hu0Z, hu0c⟩ := (Finset.mem_filter.mp hu0).2
      have hreach_side : ∀ a b : {w : Fin m // w ∉ Z},
          ((Γ.comap ι).induce {w : Fin m | w ∉ Z}).Reachable a b → (x a.1 < t ↔ x b.1 < t) := by
        intro a b ⟨walk⟩
        induction walk with
        | nil => rfl
        | @cons a b c' hab _ ih => exact (hno_cross a.1 b.1 a.2 b.2 hab).trans ih
      have hsame_side : ∀ v ∈ compVerts (Γ.comap ι) Z comp, (x v < t ↔ x u0 < t) := by
        intro v hv
        obtain ⟨hvZ, hvc⟩ := (Finset.mem_filter.mp hv).2
        have hreach : ((Γ.comap ι).induce {w : Fin m | w ∉ Z}).Reachable ⟨v, hvZ⟩ ⟨u0, hu0Z⟩ :=
          SimpleGraph.ConnectedComponent.exact (hvc.trans hu0c.symm)
        exact hreach_side ⟨v, hvZ⟩ ⟨u0, hu0Z⟩ hreach
      by_cases hu0_lt : x u0 < t
      · have hsub : compVerts (Γ.comap ι) Z comp ⊆
            Finset.univ.filter (fun i : Fin m => x i < t0) := by
          intro v hv
          have hvZ : v ∉ Z := (Finset.mem_filter.mp hv).2.1
          have hv_lt : x v < t := (hsame_side v hv).mpr hu0_lt
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hv_ge
          push Not at hv_ge
          rcases eq_or_lt_of_le hv_ge with heq | hgt
          · have : |t - x v| < rad v := by
              rw [← heq]
              dsimp only [t]
              rw [show t0 + δ / 2 - t0 = δ / 2 by ring, abs_of_pos (by positivity)]
              exact ht_lt_rad v
            exact hvZ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, this⟩)
          · have hgap_mem : x v - t0 ∈ posGaps :=
              Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
                ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem x (Finset.mem_univ v)), hgt⟩))
            have hle := hδ_min (x v - t0) hgap_mem
            dsimp only [t] at hv_lt
            linarith
        have hle : μ.measure (compVerts (Γ.comap ι) Z comp) ≤
            μ.measure (Finset.univ.filter (fun i : Fin m => x i < t0)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => le_of_lt (μ.pos i))
        linarith
      · have hsub : compVerts (Γ.comap ι) Z comp ⊆
            (Finset.univ.filter (fun i : Fin m => x i ≤ t0))ᶜ := by
          intro v hv
          have hv_ge : t ≤ x v := by
            by_contra hlt
            push Not at hlt
            exact hu0_lt ((hsame_side v hv).mp hlt)
          rw [Finset.mem_compl, Finset.mem_filter]
          intro ⟨_, hv_le⟩
          dsimp only [t] at hv_ge
          linarith
        have hle : μ.measure (compVerts (Γ.comap ι) Z comp) ≤
            μ.measure (Finset.univ.filter (fun i : Fin m => x i ≤ t0))ᶜ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => le_of_lt (μ.pos i))
        rw [μ.measure_compl] at hle
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp [ProbMeasure.measure]
      norm_num
  have hbound := lambda2Star_le_of_componentSeparator (Γ.comap ι) μ
    (by positivity : 0 ≤ 5 * ((k : ℝ) + 1)) hcomp_sep hM
  linarith [show 12 * (5 * ((k : ℝ) + 1)) * M = 60 * ((k : ℝ) + 1) * M by ring]

/-! ## Section 4: `DirectedCutInput.accepts` & `TDirectedSpectralCut` Separator Theorems -/

/-- **Balanced vertex separator for `k`-NN graphs (`2 ≤ d`, zero `d`-dependence)**:
on any bidirected `k`-NN graph in `ℝ^d` (`2 ≤ d`) under uniform vertex weights and vertex
capacities at `κ = 5/3`, every output accepted by `DirectedCutInput.accepts` yields a
constant-fraction balanced vertex separator with expansion
`≤ 2560 * cutExpansionConst * √(2 + ln(1 + 2 k)) * ((k + 1) / n)^{1/d} + cutExpansionConst * δ`
and boundary cardinality
`≤ 2560 * cutExpansionConst * √(2 + ln(1 + 2 k)) * (k + 1)^{1/d} * n^{1 - 1/d}`
`  + cutExpansionConst * n * δ`
with ZERO `d`-dependence and no geometric coordinates supplied to the algorithm. -/
theorem accepts_knnGraph_separator (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    {d k : ℕ} (hd : 2 ≤ d)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hknn : IsKNNGraph d k Γ)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        2560 * cutExpansionConst * Real.sqrt (2 + Real.log (1 + 2 * (k : ℝ))) *
          (((k : ℝ) + 1) / (x.1.n : ℝ)) ^ ((1 : ℝ) / d) +
          cutExpansionConst * x.1.δ ∧
      min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
        2560 * cutExpansionConst * Real.sqrt (2 + Real.log (1 + 2 * (k : ℝ))) *
          ((k : ℝ) + 1) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (1 : ℝ) / d) +
          cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by
  dsimp only
  set G := x.1.toDigraph
  set π := x.1.toMeasure x.2
  set S : Finset (Fin x.1.n) := Output.cutSet y
  have hn2 : 2 ≤ x.1.n := x.2.n_ge_two
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by exact_mod_cast (by omega : 0 < x.1.n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hpi_half : ∀ v : Fin x.1.n, π v ≤ 1 / 2 := by
    intro v
    rw [hπ v]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn2)
  set lam : ℝ := 1638400 * (((k : ℝ) + 1) / (x.1.n : ℝ)) ^ ((2 : ℝ) / d)
  have hlam_nn : 0 ≤ lam := by positivity
  have hhered : ∀ (m : ℕ) (ι : Fin m ↪ Fin x.1.n) (μ : ProbMeasure m),
      (∀ i : Fin m, μ i ≤ 2 * π (ι i)) →
      lambda2Star (Γ.comap ι) μ ≤ lam := by
    intro m ι μ hμ
    have hμ' : ∀ i : Fin m, μ i ≤ 2 / (x.1.n : ℝ) := by
      intro i
      have hi := hμ i
      rw [hπ (ι i)] at hi
      linarith [show 2 * (1 / (x.1.n : ℝ)) = 2 / (x.1.n : ℝ) by ring]
    have h1 := knnGraph_lambda2Star_le hd hknn ι μ hμ'
    have h2 : (((k : ℝ) + 1) * (2 / (x.1.n : ℝ))) ^ ((2 : ℝ) / d) ≤
        2 * (((k : ℝ) + 1) / (x.1.n : ℝ)) ^ ((2 : ℝ) / d) := by
      rw [show ((k : ℝ) + 1) * (2 / (x.1.n : ℝ)) = 2 * (((k : ℝ) + 1) / (x.1.n : ℝ)) by ring,
        Real.mul_rpow (by norm_num) (by positivity)]
      have h2r : (2 : ℝ) ^ ((2 : ℝ) / d) ≤ 2 := by
        calc
          (2 : ℝ) ^ ((2 : ℝ) / d) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              ((div_le_one hd_pos).mpr (by exact_mod_cast hd))
          _ = 2 := Real.rpow_one 2
      exact mul_le_mul_of_nonneg_right h2r (by positivity)
    dsimp only [lam]
    linarith
  obtain ⟨hbal, hexp⟩ :=
    DirectedCutInput.accepts_undirected_of_hereditary_lambda2Star
      x y hacc hbi hc hpi_half hk hκ hlam_nn hhered
  rw [shadowGraph_vertexCapacities_bidirected hbi π] at hexp
  have hXi := knnGraph_ballEntropy_le_two hn2 hπ hknn
  have hsqrt_le :
      Real.sqrt (lam * ballEntropyProfile π Γ) ≤
        1280 * Real.sqrt (2 + Real.log (1 + 2 * (k : ℝ))) *
          (((k : ℝ) + 1) / (x.1.n : ℝ)) ^ ((1 : ℝ) / d) := by
    have h1 : Real.sqrt (lam * ballEntropyProfile π Γ) ≤
        Real.sqrt (lam * (2 + Real.log (1 + 2 * (k : ℝ)))) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hXi hlam_nn)
    have hlog_nn : 0 ≤ 2 + Real.log (1 + 2 * (k : ℝ)) := by
      have hlog : 0 ≤ Real.log (1 + 2 * (k : ℝ)) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    have h2 : Real.sqrt (lam * (2 + Real.log (1 + 2 * (k : ℝ)))) =
        1280 * Real.sqrt (2 + Real.log (1 + 2 * (k : ℝ))) *
          (((k : ℝ) + 1) / (x.1.n : ℝ)) ^ ((1 : ℝ) / d) := by
      dsimp only [lam]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
      have hs1 : Real.sqrt 1638400 = 1280 := by
        rw [show (1638400 : ℝ) = 1280 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hs2 : Real.sqrt ((((k : ℝ) + 1) / (x.1.n : ℝ)) ^ ((2 : ℝ) / d)) =
          (((k : ℝ) + 1) / (x.1.n : ℝ)) ^ ((1 : ℝ) / d) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
        congr 1
        ring
      rw [hs1, hs2]
      ring
    exact h1.trans_eq h2
  have hc_nn : 0 ≤ cutExpansionConst := by norm_num [cutExpansionConst]
  have hexp' : directedVertexExpansion G π S ≤
      2560 * cutExpansionConst * Real.sqrt (2 + Real.log (1 + 2 * (k : ℝ))) *
        (((k : ℝ) + 1) / (x.1.n : ℝ)) ^ ((1 : ℝ) / d) +
        cutExpansionConst * x.1.δ := by
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le (by linarith : 0 ≤ 2 * cutExpansionConst)
    linarith
  have hbal_pos : 0 < min (π.measure S) (π.measure Sᶜ) :=
    lt_of_lt_of_le (by norm_num [cutBalanceConst]) hbal
  have hcard := min_outBoundary_card_le_of_directedVertexExpansion hπ S hexp' hbal_pos
  have hcard_eq :
      (x.1.n : ℝ) *
          (2560 * cutExpansionConst * Real.sqrt (2 + Real.log (1 + 2 * (k : ℝ))) *
            (((k : ℝ) + 1) / (x.1.n : ℝ)) ^ ((1 : ℝ) / d) +
            cutExpansionConst * x.1.δ) =
        2560 * cutExpansionConst * Real.sqrt (2 + Real.log (1 + 2 * (k : ℝ))) *
          ((k : ℝ) + 1) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (1 : ℝ) / d) +
          cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by
    have hscale : (x.1.n : ℝ) * (((k : ℝ) + 1) / (x.1.n : ℝ)) ^ ((1 : ℝ) / d) =
        ((k : ℝ) + 1) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (1 : ℝ) / d) := by
      rw [Real.div_rpow (by positivity) (le_of_lt hn_pos),
        Real.rpow_sub hn_pos, Real.rpow_one]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / d))]
    calc
      (x.1.n : ℝ) *
          (2560 * cutExpansionConst * Real.sqrt (2 + Real.log (1 + 2 * (k : ℝ))) *
            (((k : ℝ) + 1) / (x.1.n : ℝ)) ^ ((1 : ℝ) / d) +
            cutExpansionConst * x.1.δ)
          = 2560 * cutExpansionConst * Real.sqrt (2 + Real.log (1 + 2 * (k : ℝ))) *
              ((x.1.n : ℝ) * (((k : ℝ) + 1) / (x.1.n : ℝ)) ^ ((1 : ℝ) / d)) +
              cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by ring
      _ = 2560 * cutExpansionConst * Real.sqrt (2 + Real.log (1 + 2 * (k : ℝ))) *
            ((k : ℝ) + 1) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (1 : ℝ) / d) +
            cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by rw [hscale]; ring
  exact ⟨hbal, hexp', hcard.trans_eq hcard_eq⟩

/-- **Word-RAM `k`-NN separator corollary (`TDirectedSpectralCut`, `2 ≤ d`, zero
`d`-dependence)**: any near-linear solver for `TDirectedSpectralCut` produces constant-fraction
balanced `O(√(log(2 + k)) * (k + 1)^{1/d} * n^{1 - 1/d} + n δ)` vertex separators on every
bidirected `k`-NN graph in `ℝ^d` without being given the geometric embedding or dimension `d`. -/
theorem tDirectedSpectralCut_knnGraph_separator (a : ℕ) (h : TDirectedSpectralCut a) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {d k : ℕ}, 2 ≤ d →
        ∀ {Γ : SimpleGraph (Fin x.1.n)},
          IsBidirectedOf x.1.toDigraph Γ → IsKNNGraph d k Γ →
          (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
          x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
          x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              2560 * cutExpansionConst * Real.sqrt (2 + Real.log (1 + 2 * (k : ℝ))) *
                (((k : ℝ) + 1) / (x.1.n : ℝ)) ^ ((1 : ℝ) / d) +
                cutExpansionConst * x.1.δ ∧
            min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
                ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
              2560 * cutExpansionConst * Real.sqrt (2 + Real.log (1 + 2 * (k : ℝ))) *
                ((k : ℝ) + 1) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (1 : ℝ) / d) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ) a :=
  h.mono (fun x y hacc => ⟨hacc, fun {_d _k} hd {_Γ} hbi hknn hπ hc hk hκ =>
    accepts_knnGraph_separator x y hacc hd hbi hknn hπ hc hk hκ⟩)

end Formalgo.Algorithms.DirectedSpectralCuts.Math
