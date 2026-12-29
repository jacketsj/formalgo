import Mathlib
import Mathlib.Combinatorics.SetFamily.Shatter
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MixedSphereGraphs
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MixedSphereSeparators
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.DegreeSignGeometric

set_option linter.all false

/-!
# Exact Zero-`L` Bound for 3D Mixed Ball–Sphere & Hollow-Sphere Graphs

This module proves the **exact** unconditional (ZERO nesting height `L`, ZERO ply, ZERO log
factors) degree-weighted spectral bound for ALL 3D mixed ball–sphere & hollow-sphere graphs:

* `mixedBallSphere3_unconditional_gamma_exact_le`:
  For every 3D mixed ball–sphere graph `Γ` (`IsMixedBallSphereGraph 3 Γ`, `4 ≤ n`) with bidirected
  realization `G` and uniform measure `π(v) = 1 / n`,
  `γ_{5/3}(G, π, (deg + 1)^{-2/3}) ≤ mixedSphere3ExactConst · n^{1/3}`.

Combined with `DegreeSignGeometric.lean` (`tDegreeSignRound`, `degWeighted_jensen_separator_exists_of_gamma_le`),
this immediately eliminates the `m^{25/48} n^{1/6}` gap and yields:
* `mixedBallSphere3_exact_degreeSign_separator_exists` & `sphereGraph3_exact_degreeSign_separator_exists`:
  exact `O((2m + n)^{1/3} · n^{1/3} · √(log(8 (2m + n) / n)))` balanced vertex separators;
* `accepts_degreeSign_mixedBallSphere3_exact_le` & `tDegreeSignRound_mixedBallSphere3_exact`:
  compiled `Õ((n + m) · k)` Word-RAM corollary matching the exact bound;
* `mixedBallSphere_allDim_exact_exists` & `sphereGraph_allDim_exact_exists`:
  UNIFIED all-dimension `d ≥ 2` exact separator theorem
  `O((2m + n)^{1/d} · n^{1 - 2/d} · √(log(8 (2m + n) / n)))` with ZERO `L`, ZERO ply,
  ZERO `d`-dependence, and ZERO `√(log m)`.

## Proof Structure (4 Deterministic Lemmas)
1. **Section 1**: Uncentered vector / Euclidean / scalar dual-pair helpers, complement-mass basis
   embedding, two-set variance lower bound, and `2/3`–`1/3` Hölder inequality.
2. **Section 2 (Lemma A)**: Deterministic ancestor-cutoff poset ply (`∑_{v ∈ S} a(v) ≤ 2 T + 2`).
3. **Section 3 (Lemma B)**: 3-term Hölder (`1/6 + 1/3 + 1/2 = 1`) edge-to-vertex dual transfer.
4. **Section 4 (Lemma C)**: Outermost-first water-filling embedding on `P_{small,top}` + summation
   by parts.
5. **Section 5 (Lemma D)**: Elementary half-space `δ`-packing in `ℝ⁴` via Radon's theorem +
   Mathlib's Sauer–Shelah lemma (`Finset.card_le_card_shatterer`,
   `Finset.card_shatterer_le_sum_vcDim`).
6. **Section 6**: Four exhaustive cases assembling `mixedBallSphere3_unconditional_gamma_exact_le`.
7. **Section 7**: Separator, Word-RAM `tDegreeSignRound`, and unified all-`d ≥ 2` corollaries.
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Word
open BlockFlow.Word.DirectedSpectral

/-! ## Section 1: Uncentered Dual-Pair, Complement-Mass & Hölder Helpers -/

section Helpers

/-- Uncentered multi-dimensional dual-pair bound on `γ_∞(bidirectedDigraph Γ, μ, w)`:
any map `g : Fin k → Fin d0 → ℝ` with `μ`-variance `≥ V > 0` and vertex dual `y ≥ 0` covering
every edge `∑ j, (g u j - g v j)² ≤ y u + y v` certifies
`γ_∞(bidirectedDigraph Γ, μ, w) ≤ (2 * ∑ i, w i * y i) / V`. -/
lemma gammaInfty_le_of_vec_dualPair {k d0 : ℕ}
    (Γ : SimpleGraph (Fin k)) (μ : ProbMeasure k)
    {w : Fin k → ℝ} (hw : ∀ i, 0 < w i)
    (g : Fin k → Fin d0 → ℝ) (y : Fin k → ℝ)
    (hy_nn : ∀ i, 0 ≤ y i)
    (hy_edge : ∀ u v, Γ.Adj u v → (∑ j : Fin d0, (g u j - g v j) ^ 2) ≤ y u + y v)
    {V : ℝ} (hV_pos : 0 < V)
    (hV_le : V ≤ ∑ i : Fin k, μ i * ∑ j : Fin d0, (g i j - ∑ u : Fin k, μ u * g u j) ^ 2) :
    gammaInfty (bidirectedDigraph Γ) μ (vertexCostCapacities _ w hw) ≤
      (2 * ∑ i : Fin k, w i * y i) / V := by
  let gBar : Fin d0 → ℝ := fun j => ∑ u : Fin k, μ u * g u j
  let Vact : ℝ := ∑ i : Fin k, μ i * ∑ j : Fin d0, (g i j - gBar j) ^ 2
  have hVact_pos : 0 < Vact := lt_of_lt_of_le hV_pos hV_le
  let fRaw : Fin k → Fin d0 → ℝ := fun i j => (g i j - gBar j) / Real.sqrt Vact
  have hfRaw_cent : IsCentred μ fRaw := by
    intro j
    dsimp only [fRaw]
    have h1 : ∑ i : Fin k, μ i * ((g i j - gBar j) / Real.sqrt Vact) =
        ((∑ i : Fin k, μ i * g i j) - (∑ i : Fin k, μ i) * gBar j) / Real.sqrt Vact := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h1, μ.sum_eq_one, one_mul, sub_self, zero_div]
  have hfRaw_norm : normSq μ fRaw = 1 := by
    unfold normSq vecNormSq fRaw
    have h1 : ∑ i : Fin k, μ i * ∑ j : Fin d0, ((g i j - gBar j) / Real.sqrt Vact) ^ 2 =
        Vact / Vact := by
      dsimp only [Vact]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_div_assoc, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_pow, Real.sq_sqrt (le_of_lt hVact_pos)]
    rw [h1, div_self (ne_of_gt hVact_pos)]
  obtain ⟨f, hf_norm, hf_dist, hf_cent⟩ := compress_embedding μ fRaw
  have hf_unit : IsUnitEmbedding μ f := by
    refine ⟨hf_cent hfRaw_cent, ?_⟩
    unfold normSq at hfRaw_norm ⊢
    calc ∑ v : Fin k, μ v * vecNormSq (f v)
        = ∑ v : Fin k, μ v * vecNormSq (fRaw v) :=
          Finset.sum_congr rfl fun v _ => by rw [hf_norm v]
      _ = 1 := hfRaw_norm
  let ySc : Fin k → ℝ := fun i => y i / Vact
  have hySc_feas : IsFeasibleDualPair Γ f ySc := by
    refine ⟨fun i => div_nonneg (hy_nn i) (le_of_lt hVact_pos), ?_⟩
    intro u v huv
    rw [hf_dist u v]
    unfold sqDist fRaw
    have hdiff : ∑ j : Fin d0,
        ((g u j - gBar j) / Real.sqrt Vact - (g v j - gBar j) / Real.sqrt Vact) ^ 2 =
        (∑ j : Fin d0, (g u j - g v j) ^ 2) / Vact := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub : (g u j - gBar j) / Real.sqrt Vact - (g v j - gBar j) / Real.sqrt Vact =
          (g u j - g v j) / Real.sqrt Vact := by ring
      rw [hsub, div_pow, Real.sq_sqrt (le_of_lt hVact_pos)]
    rw [hdiff]
    calc (∑ j : Fin d0, (g u j - g v j) ^ 2) / Vact
        ≤ (y u + y v) / Vact := div_le_div_of_nonneg_right (hy_edge u v huv) (le_of_lt hVact_pos)
      _ = ySc u + ySc v := by dsimp only [ySc]; ring
  have hcost := embedCost_le_two_dualPair (isBidirectedOf_bidirectedDigraph Γ).adj_of_arc hw hySc_feas
  have hobj : 2 * ∑ i : Fin k, w i * ySc i = (2 * ∑ i : Fin k, w i * y i) / Vact := by
    dsimp only [ySc]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hobj] at hcost
  have hnum_nn : 0 ≤ 2 * ∑ i : Fin k, w i * y i :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hw i)) (hy_nn i))
  have hdiv : (2 * ∑ i : Fin k, w i * y i) / Vact ≤ (2 * ∑ i : Fin k, w i * y i) / V :=
    div_le_div_of_nonneg_left hnum_nn hV_pos hV_le
  exact (gammaInfty_le_of_unit (bidirectedDigraph Γ) μ _ hf_unit).trans (hcost.trans hdiv)

/-- Euclidean-space (`EuclideanSpace ℝ (Fin d0)`) specialization of `gammaInfty_le_of_vec_dualPair`. -/
lemma gammaInfty_le_of_euc_dualPair {k d0 : ℕ}
    (Γ : SimpleGraph (Fin k)) (μ : ProbMeasure k)
    {w : Fin k → ℝ} (hw : ∀ i, 0 < w i)
    (g : Fin k → EuclideanSpace ℝ (Fin d0)) (y : Fin k → ℝ)
    (hy_nn : ∀ i, 0 ≤ y i)
    (hy_edge : ∀ u v, Γ.Adj u v → ‖g u - g v‖ ^ 2 ≤ y u + y v)
    {V : ℝ} (hV_pos : 0 < V)
    (hV_le : V ≤ ∑ i : Fin k, μ i * ‖g i - ∑ u : Fin k, μ u • g u‖ ^ 2) :
    gammaInfty (bidirectedDigraph Γ) μ (vertexCostCapacities _ w hw) ≤
      (2 * ∑ i : Fin k, w i * y i) / V := by
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin d0),
      ‖x‖ ^ 2 = ∑ j : Fin d0, (x.ofLp j) ^ 2 := fun x => by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  refine gammaInfty_le_of_vec_dualPair Γ μ hw (fun i j => (g i).ofLp j) y hy_nn ?_ hV_pos ?_
  · intro u v huv
    have h1 := hy_edge u v huv
    rw [hnorm_sq (g u - g v)] at h1
    exact h1
  · refine hV_le.trans_eq ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [hnorm_sq]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsum : (∑ u : Fin k, μ u • g u).ofLp j = ∑ u : Fin k, μ u * (g u).ofLp j := by
      have h := map_sum (EuclideanSpace.proj j) (fun u : Fin k => μ u • g u) Finset.univ
      simpa [EuclideanSpace.proj, smul_eq_mul] using h
    simp [hsum]

/-- Scalar specialization (`g : Fin k → ℝ`) of `gammaInfty_le_of_vec_dualPair`. -/
lemma gammaInfty_le_of_scalar_dualPair {k : ℕ}
    (Γ : SimpleGraph (Fin k)) (μ : ProbMeasure k)
    {w : Fin k → ℝ} (hw : ∀ i, 0 < w i)
    (g : Fin k → ℝ) (y : Fin k → ℝ)
    (hy_nn : ∀ i, 0 ≤ y i)
    (hy_edge : ∀ u v, Γ.Adj u v → (g u - g v) ^ 2 ≤ y u + y v)
    {V : ℝ} (hV_pos : 0 < V)
    (hV_le : V ≤ ∑ i : Fin k, μ i * (g i - ∑ u : Fin k, μ u * g u) ^ 2) :
    gammaInfty (bidirectedDigraph Γ) μ (vertexCostCapacities _ w hw) ≤
      (2 * ∑ i : Fin k, w i * y i) / V := by
  refine gammaInfty_le_of_vec_dualPair (d0 := 1) Γ μ hw (fun i _ => g i) y hy_nn ?_ hV_pos ?_
  · intro u v huv
    simpa using hy_edge u v huv
  · simpa using hV_le

/-- Complement-mass basis embedding bound (handles Case 1 and Case 2A's small-`V''` branch):
if `μ(U) ≤ 11 / 12` and `∀ i, μ i ≤ 1 / 2`, then
`γ_∞(bidirectedDigraph Γ, μ, w) ≤ 48 * ∑ u ∈ Uᶜ, w u`. -/
lemma gammaInfty_le_of_complement_mass {k : ℕ}
    (Γ : SimpleGraph (Fin k)) (μ : ProbMeasure k)
    (hμ_half : ∀ i : Fin k, μ i ≤ 1 / 2)
    {w : Fin k → ℝ} (hw : ∀ i, 0 < w i)
    (U : Finset (Fin k)) (hU : μ.measure U ≤ 11 / 12) :
    gammaInfty (bidirectedDigraph Γ) μ (vertexCostCapacities _ w hw) ≤
      48 * ∑ u ∈ Uᶜ, w u := by
  classical
  let g : Fin k → Fin k → ℝ := fun u j => if u ∉ U ∧ u = j then 1 else 0
  let y : Fin k → ℝ := fun u => if u ∉ U then 1 else 0
  have hy_nn : ∀ i, 0 ≤ y i := fun i => by dsimp only [y]; split_ifs <;> norm_num
  have hy_edge : ∀ u v, Γ.Adj u v → (∑ j : Fin k, (g u j - g v j) ^ 2) ≤ y u + y v := by
    intro u v huv
    have hne : u ≠ v := Γ.ne_of_adj huv
    have h1 : ∀ j : Fin k, (g u j - g v j) ^ 2 = (g u j) ^ 2 + (g v j) ^ 2 := fun j => by
      dsimp only [g]
      by_cases hj : u = j
      · have hne' : v ≠ j := fun h => hne (hj.trans h.symm)
        simp [hj, hne']
      · simp [hj]
    have hsum_g : ∀ x : Fin k, ∑ j : Fin k, (g x j) ^ 2 = y x := fun x => by
      dsimp only [g, y]
      by_cases hx : x ∉ U
      · simp [hx]
      · simp [hx]
    exact le_of_eq <| by
      calc ∑ j : Fin k, (g u j - g v j) ^ 2
          = ∑ j : Fin k, ((g u j) ^ 2 + (g v j) ^ 2) := Finset.sum_congr rfl fun j _ => h1 j
        _ = (∑ j : Fin k, (g u j) ^ 2) + (∑ j : Fin k, (g v j) ^ 2) := Finset.sum_add_distrib
        _ = y u + y v := by rw [hsum_g u, hsum_g v]
  have hmean : ∀ j : Fin k, (∑ u : Fin k, μ u * g u j) = if j ∉ U then μ j else 0 := by
    intro j
    by_cases hj : j ∉ U
    · rw [if_pos hj, Finset.sum_eq_single j]
      · simp [g, hj]
      · intro u _ huj; simp [g, huj]
      · intro h; exact absurd (Finset.mem_univ j) h
    · rw [if_neg hj]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases huj : u = j
      · subst huj; simp [g, hj]
      · simp [g, huj]
  have hvar : (1 / 24 : ℝ) ≤
      ∑ i : Fin k, μ i * ∑ j : Fin k, (g i j - ∑ u : Fin k, μ u * g u j) ^ 2 := by
    have hswap :
        ∑ i : Fin k, μ i * ∑ j : Fin k, (g i j - ∑ u : Fin k, μ u * g u j) ^ 2 =
        ∑ j : Fin k, ∑ i : Fin k, μ i * (g i j - ∑ u : Fin k, μ u * g u j) ^ 2 := by
      trans ∑ i : Fin k, ∑ j : Fin k, μ i * (g i j - ∑ u : Fin k, μ u * g u j) ^ 2
      · exact Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
      · exact Finset.sum_comm
    rw [hswap]
    have hterm : ∀ j : Fin k,
        ∑ i : Fin k, μ i * (g i j - ∑ u : Fin k, μ u * g u j) ^ 2 =
          if j ∉ U then μ j * (1 - μ j) else 0 := by
      intro j
      rw [hmean j]
      by_cases hj : j ∉ U
      · simp only [hj, not_false_eq_true, ↓reduceIte]
        have hsplit : ∑ i : Fin k, μ i * (g i j - μ j) ^ 2 =
            μ j * (1 - μ j) ^ 2 + ∑ i ∈ Finset.univ.erase j, μ i * (0 - μ j) ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          congr 1
          · simp [g, hj]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hij : i ≠ j := (Finset.mem_erase.mp hi).1
            simp [g, hij]
        rw [hsplit]
        have herase : ∑ i ∈ Finset.univ.erase j, μ i = 1 - μ j := by
          have := Finset.add_sum_erase Finset.univ (fun i => μ i) (Finset.mem_univ j)
          linarith [μ.sum_eq_one]
        have htail : ∑ i ∈ Finset.univ.erase j, μ i * (0 - μ j) ^ 2 =
            (1 - μ j) * (μ j) ^ 2 := by
          rw [← Finset.sum_mul, herase]; ring
        rw [htail]; ring
      · simp only [hj, not_true_eq_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hij : i = j
        · subst hij; simp [g, hj]
        · simp [g, hij]
    have hsum_compl : ∑ j : Fin k, (if j ∉ U then μ j * (1 - μ j) else 0) =
        ∑ j ∈ Uᶜ, μ j * (1 - μ j) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp
    have hcomp_mass : (1 / 12 : ℝ) ≤ μ.measure Uᶜ := by
      have htot : μ.measure U + μ.measure Uᶜ = 1 := by
        unfold ProbMeasure.measure; rw [Finset.sum_add_sum_compl, μ.sum_eq_one]
      linarith
    calc (1 / 24 : ℝ)
        ≤ (1 / 2 : ℝ) * μ.measure Uᶜ := by linarith
      _ = ∑ j ∈ Uᶜ, (1 / 2 : ℝ) * μ j := by
          unfold ProbMeasure.measure; rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ Uᶜ, μ j * (1 - μ j) :=
          Finset.sum_le_sum fun j _ => by nlinarith [μ.pos j, hμ_half j]
      _ = ∑ j : Fin k, ∑ i : Fin k, μ i * (g i j - ∑ u : Fin k, μ u * g u j) ^ 2 := by
          rw [← hsum_compl]
          exact Finset.sum_congr rfl fun j _ => (hterm j).symm
  have hmain := gammaInfty_le_of_vec_dualPair Γ μ hw g y hy_nn hy_edge (by norm_num) hvar
  have hsum_y : ∑ i : Fin k, w i * y i = ∑ u ∈ Uᶜ, w u := by
    have h1 : ∑ i : Fin k, w i * y i = ∑ i : Fin k, (if i ∉ U then w i else 0) :=
      Finset.sum_congr rfl fun i _ => by dsimp only [y]; split_ifs <;> ring
    rw [h1, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp
  rw [hsum_y] at hmain
  linarith

/-- Two-set variance lower bound: for any `h : Fin k → ℝ` and `A : Finset (Fin k)` with positive
masses `μ(A) > 0` and `μ(Aᶜ) > 0`,
`Var_μ(h) ≥ μ(A) * μ(Aᶜ) * (m_A - m_{Aᶜ})^2`. -/
lemma variance_ge_two_sets {k : ℕ} (μ : ProbMeasure k) (h : Fin k → ℝ)
    (A : Finset (Fin k)) (hA_pos : 0 < μ.measure A) (hAc_pos : 0 < μ.measure Aᶜ) :
    let mA := (∑ u ∈ A, μ u * h u) / μ.measure A
    let mAc := (∑ u ∈ Aᶜ, μ u * h u) / μ.measure Aᶜ
    μ.measure A * μ.measure Aᶜ * (mA - mAc) ^ 2 ≤
      ∑ u : Fin k, μ u * (h u - ∑ v : Fin k, μ v * h v) ^ 2 := by
  intro mA mAc
  set mBar := ∑ v : Fin k, μ v * h v
  have hcs_set : ∀ (S : Finset (Fin k)), 0 < μ.measure S →
      μ.measure S * ((∑ u ∈ S, μ u * h u) / μ.measure S - mBar) ^ 2 ≤
        ∑ u ∈ S, μ u * (h u - mBar) ^ 2 := by
    intro S hS_pos
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun u => Real.sqrt (μ u)) (fun u => Real.sqrt (μ u) * (h u - mBar))
    have h1 : ∑ u ∈ S, Real.sqrt (μ u) * (Real.sqrt (μ u) * (h u - mBar)) =
        ∑ u ∈ S, μ u * (h u - mBar) :=
      Finset.sum_congr rfl fun u _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (le_of_lt (μ.pos u))]
    have h2 : ∑ u ∈ S, (Real.sqrt (μ u)) ^ 2 = μ.measure S := by
      unfold ProbMeasure.measure
      exact Finset.sum_congr rfl fun u _ => Real.sq_sqrt (le_of_lt (μ.pos u))
    have h3 : ∑ u ∈ S, (Real.sqrt (μ u) * (h u - mBar)) ^ 2 =
        ∑ u ∈ S, μ u * (h u - mBar) ^ 2 :=
      Finset.sum_congr rfl fun u _ => by
        rw [mul_pow, Real.sq_sqrt (le_of_lt (μ.pos u))]
    rw [h1, h2, h3] at hcs
    have hsub : ∑ u ∈ S, μ u * (h u - mBar) =
        μ.measure S * ((∑ u ∈ S, μ u * h u) / μ.measure S - mBar) := by
      have hne : μ.measure S ≠ 0 := ne_of_gt hS_pos
      have hexp : ∑ u ∈ S, μ u * (h u - mBar) = (∑ u ∈ S, μ u * h u) - μ.measure S * mBar := by
        unfold ProbMeasure.measure
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun u _ => by ring
      rw [hexp]; field_simp [hne]
    rw [hsub, mul_pow] at hcs
    have hdiv := div_le_div_of_nonneg_right hcs (le_of_lt hS_pos)
    have hne : μ.measure S ≠ 0 := ne_of_gt hS_pos
    have hL : (μ.measure S) ^ 2 * ((∑ u ∈ S, μ u * h u) / μ.measure S - mBar) ^ 2 / μ.measure S =
        μ.measure S * ((∑ u ∈ S, μ u * h u) / μ.measure S - mBar) ^ 2 := by field_simp [hne]
    have hR : μ.measure S * (∑ u ∈ S, μ u * (h u - mBar) ^ 2) / μ.measure S =
        ∑ u ∈ S, μ u * (h u - mBar) ^ 2 := by field_simp [hne]
    linarith
  have h1 := hcs_set A hA_pos
  have h2 := hcs_set Aᶜ hAc_pos
  have hsplit : ∑ u : Fin k, μ u * (h u - mBar) ^ 2 =
      (∑ u ∈ A, μ u * (h u - mBar) ^ 2) + (∑ u ∈ Aᶜ, μ u * (h u - mBar) ^ 2) :=
    (Finset.sum_add_sum_compl A (fun u => μ u * (h u - mBar) ^ 2)).symm
  have hmBar : mBar = μ.measure A * mA + μ.measure Aᶜ * mAc := by
    dsimp only [mBar, mA, mAc]
    rw [mul_div_cancel₀ _ (ne_of_gt hA_pos), mul_div_cancel₀ _ (ne_of_gt hAc_pos),
      Finset.sum_add_sum_compl]
  have htot : μ.measure A + μ.measure Aᶜ = 1 := by
    unfold ProbMeasure.measure; rw [Finset.sum_add_sum_compl, μ.sum_eq_one]
  have hid : μ.measure A * (mA - mBar) ^ 2 + μ.measure Aᶜ * (mAc - mBar) ^ 2 =
      μ.measure A * μ.measure Aᶜ * (mA - mAc) ^ 2 := by
    rw [hmBar]
    have hAc : μ.measure Aᶜ = 1 - μ.measure A := by linarith
    rw [hAc]; ring
  linarith

/-- Two-term `2/3`–`1/3` Hölder inequality on a finite set `A ⊆ Fin k` (`k ≤ n`):
`∑_{z ∈ A} d(z)^(-2/3) r(z)^2 ≤ (∑_{z ∈ A} d(z)⁻¹ r(z)^3)^(2/3) * (n : ℝ)^(1/3)`. -/
lemma holder23_sum_le {k n : ℕ} (hkn : k ≤ n) (A : Finset (Fin k))
    {d r : Fin k → ℝ} (hd : ∀ z, 0 < d z) (hr : ∀ z, 0 ≤ r z) :
    ∑ z ∈ A, (d z) ^ (-(2 : ℝ) / 3) * (r z) ^ 2 ≤
      (∑ z ∈ A, (d z)⁻¹ * (r z) ^ 3) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
  set B1 : ℝ := ∑ z ∈ A, (d z)⁻¹ * (r z) ^ 3
  have hB1_nn : 0 ≤ B1 := Finset.sum_nonneg fun z _ =>
    mul_nonneg (inv_nonneg.mpr (le_of_lt (hd z))) (pow_nonneg (hr z) 3)
  have hcard_le : (A.card : ℝ) ≤ (n : ℝ) := by
    have h1 : A.card ≤ k := (Finset.card_le_univ A).trans_eq (Fintype.card_fin k)
    exact_mod_cast h1.trans hkn
  by_cases hB1_zero : B1 = 0
  · have hzero : ∀ z ∈ A, (d z) ^ (-(2 : ℝ) / 3) * (r z) ^ 2 = 0 := by
      intro z hz
      have hterm0 : (d z)⁻¹ * (r z) ^ 3 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun w _ =>
          mul_nonneg (inv_nonneg.mpr (le_of_lt (hd w))) (pow_nonneg (hr w) 3)).mp hB1_zero z hz
      have hrz : r z = 0 := by
        rcases mul_eq_zero.mp hterm0 with hinv | hpow
        · exact absurd hinv (inv_ne_zero (ne_of_gt (hd z)))
        · exact eq_zero_of_pow_eq_zero hpow
      simp [hrz]
    rw [Finset.sum_eq_zero hzero]
    exact mul_nonneg (Real.rpow_nonneg hB1_nn _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · have hB1_pos : 0 < B1 := lt_of_le_of_ne hB1_nn (Ne.symm hB1_zero)
    have hA_ne : A.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact hB1_zero (by simp [B1, hempty])
    have hcard_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA_ne
    have hterm : ∀ z ∈ A,
        ((d z) ^ (-(2 : ℝ) / 3) * (r z) ^ 2) /
            (B1 ^ ((2 : ℝ) / 3) * (A.card : ℝ) ^ ((1 : ℝ) / 3)) ≤
          (2 / 3 : ℝ) * (((d z)⁻¹ * (r z) ^ 3) / B1) + (1 / 3 : ℝ) * (1 / (A.card : ℝ)) := by
      intro z _
      have hgm := Real.geom_mean_le_arith_mean2_weighted
        (show (0 : ℝ) ≤ 2 / 3 by norm_num) (show (0 : ℝ) ≤ 1 / 3 by norm_num)
        (div_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt (hd z))) (pow_nonneg (hr z) 3))
          (le_of_lt hB1_pos))
        (div_nonneg zero_le_one (le_of_lt hcard_pos))
        (by norm_num)
      refine le_trans ?_ hgm
      rw [Real.div_rpow (mul_nonneg (inv_nonneg.mpr (le_of_lt (hd z))) (pow_nonneg (hr z) 3))
            (le_of_lt hB1_pos),
          Real.div_rpow zero_le_one (le_of_lt hcard_pos), Real.one_rpow,
          Real.mul_rpow (inv_nonneg.mpr (le_of_lt (hd z))) (pow_nonneg (hr z) 3),
          ← Real.rpow_neg_one (d z), ← Real.rpow_mul (le_of_lt (hd z)),
          ← Real.rpow_natCast (r z) 3, ← Real.rpow_mul (hr z)]
      have he1 : (-1 : ℝ) * (2 / 3 : ℝ) = -(2 : ℝ) / 3 := by ring
      have he2 : ((3 : ℕ) : ℝ) * (2 / 3 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [he1, he2, Real.rpow_natCast]
      ring_nf; exact le_rfl
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      div_self (ne_of_gt hB1_pos), mul_one_div_cancel (ne_of_gt hcard_pos)] at hsum
    have hdenom_pos : 0 < B1 ^ ((2 : ℝ) / 3) * (A.card : ℝ) ^ ((1 : ℝ) / 3) :=
      mul_pos (Real.rpow_pos_of_pos hB1_pos _) (Real.rpow_pos_of_pos hcard_pos _)
    have hleA : ∑ z ∈ A, (d z) ^ (-(2 : ℝ) / 3) * (r z) ^ 2 ≤
        B1 ^ ((2 : ℝ) / 3) * (A.card : ℝ) ^ ((1 : ℝ) / 3) := by
      have h1 : (∑ z ∈ A, (d z) ^ (-(2 : ℝ) / 3) * (r z) ^ 2) /
          (B1 ^ ((2 : ℝ) / 3) * (A.card : ℝ) ^ ((1 : ℝ) / 3)) ≤ 1 := by linarith
      simpa using (div_le_iff₀ hdenom_pos).mp h1
    exact hleA.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_of_lt hcard_pos) hcard_le (by norm_num))
      (Real.rpow_nonneg hB1_nn _))

end Helpers

/-! ## Section 2 (Lemma A): Deterministic Ancestor-Cutoff Poset Ply -/

section LemmaA

/-- **Lemma A (Deterministic Ancestor-Cutoff Poset Ply)**:
for any finite strict partial order `(P, lt)` (only irreflexivity on `S` is needed!),
nonnegative weights `a : P → ℝ`, cutoff `T ≥ 0`, and subset `S ⊆ P` such that:
1. every `v ∈ S` has ancestor weight `∑_{z ∈ S, lt z v} a(z) ≤ T`, and
2. every `v ∈ S` satisfies `a(v) ≤ 1 / |I_S(v)|` where `I_S(v) = {u ∈ S : ¬ lt u v ∧ ¬ lt v u}`,
we have **`∑_{v ∈ S} a(v) ≤ 2 * T + 2`** (at `T = 1`, **`≤ 4`**). -/
lemma poset_ancestor_cutoff_ply_le {α : Type*} [DecidableEq α]
    (lt : α → α → Prop) [DecidableRel lt]
    (S : Finset α) {a : α → ℝ} (ha : ∀ v ∈ S, 0 ≤ a v)
    (hirrefl : ∀ v ∈ S, ¬ lt v v)
    {T : ℝ} (hT : 0 ≤ T)
    (hanc : ∀ v ∈ S, (∑ z ∈ S.filter (fun z => lt z v), a z) ≤ T)
    (hinc : ∀ v ∈ S, a v ≤ 1 / ((S.filter (fun u => ¬ lt u v ∧ ¬ lt v u)).card : ℝ)) :
    ∑ v ∈ S, a v ≤ 2 * T + 2 := by
  let I : α → Finset α := fun v => S.filter (fun u => ¬ lt u v ∧ ¬ lt v u)
  have hI_pos : ∀ v ∈ S, (0 : ℝ) < ((I v).card : ℝ) := fun v hv => by
    have hmem : v ∈ I v := Finset.mem_filter.mpr ⟨hv, hirrefl v hv, hirrefl v hv⟩
    exact_mod_cast Finset.card_pos.mpr ⟨v, hmem⟩
  have hpw : ∀ u ∈ S, ∀ v ∈ S,
      a u * a v ≤
        (if lt u v then a u * a v else 0) +
        (if lt v u then a u * a v else 0) +
        (if ¬ lt u v ∧ ¬ lt v u then a u / ((I u).card : ℝ) + a v / ((I v).card : ℝ) else 0) := by
    intro u hu v hv
    have hau : 0 ≤ a u := ha u hu
    have hav : 0 ≤ a v := ha v hv
    by_cases huv : lt u v
    · simp only [huv, ↓reduceIte, not_true_eq_false, false_and, add_zero]
      have : 0 ≤ (if lt v u then a u * a v else 0) := by split_ifs <;> positivity
      linarith
    · by_cases hvu : lt v u
      · simp only [huv, hvu, ↓reduceIte, not_true_eq_false, and_false, zero_add, add_zero]
        exact le_rfl
      · simp only [huv, hvu, ↓reduceIte, not_false_eq_true, and_self, zero_add]
        have hIu := hI_pos u hu
        have hIv := hI_pos v hv
        rcases le_total ((I u).card : ℝ) ((I v).card : ℝ) with hle | hle
        · have h1 : a u * a v ≤ a u / ((I u).card : ℝ) := by
            calc a u * a v ≤ a u * (1 / ((I v).card : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hinc v hv) hau
              _ = a u / ((I v).card : ℝ) := mul_one_div _ _
              _ ≤ a u / ((I u).card : ℝ) := div_le_div_of_nonneg_left hau hIu hle
          linarith [div_nonneg hav (le_of_lt hIv)]
        · have h1 : a u * a v ≤ a v / ((I v).card : ℝ) := by
            calc a u * a v ≤ (1 / ((I u).card : ℝ)) * a v :=
                  mul_le_mul_of_nonneg_right (hinc u hu) hav
              _ = a v / ((I u).card : ℝ) := one_div_mul_eq_div _ _
              _ ≤ a v / ((I v).card : ℝ) := div_le_div_of_nonneg_left hav hIv hle
          linarith [div_nonneg hau (le_of_lt hIu)]
  have hsq : (∑ v ∈ S, a v) ^ 2 ≤ (2 * T + 2) * (∑ v ∈ S, a v) := by
    have hexp : (∑ v ∈ S, a v) ^ 2 = ∑ u ∈ S, ∑ v ∈ S, a u * a v := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => Finset.mul_sum ..
    rw [hexp]
    have hsum_le : ∑ u ∈ S, ∑ v ∈ S, a u * a v ≤
        (∑ u ∈ S, ∑ v ∈ S, (if lt u v then a u * a v else 0)) +
        (∑ u ∈ S, ∑ v ∈ S, (if lt v u then a u * a v else 0)) +
        (∑ u ∈ S, ∑ v ∈ S, (if ¬ lt u v ∧ ¬ lt v u then a u / ((I u).card : ℝ) else 0)) +
        (∑ u ∈ S, ∑ v ∈ S, (if ¬ lt u v ∧ ¬ lt v u then a v / ((I v).card : ℝ) else 0)) := by
      have h1 : ∀ u ∈ S, ∑ v ∈ S, a u * a v ≤
          (∑ v ∈ S, (if lt u v then a u * a v else 0)) +
          (∑ v ∈ S, (if lt v u then a u * a v else 0)) +
          (∑ v ∈ S, (if ¬ lt u v ∧ ¬ lt v u then a u / ((I u).card : ℝ) else 0)) +
          (∑ v ∈ S, (if ¬ lt u v ∧ ¬ lt v u then a v / ((I v).card : ℝ) else 0)) := by
        intro u hu
        have h2 := Finset.sum_le_sum fun v hv => hpw u hu v hv
        simp only [Finset.sum_add_distrib] at h2
        have hsplit : ∑ v ∈ S, (if ¬ lt u v ∧ ¬ lt v u then a u / ((I u).card : ℝ) + a v / ((I v).card : ℝ) else 0) =
            (∑ v ∈ S, (if ¬ lt u v ∧ ¬ lt v u then a u / ((I u).card : ℝ) else 0)) +
            (∑ v ∈ S, (if ¬ lt u v ∧ ¬ lt v u then a v / ((I v).card : ℝ) else 0)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        linarith
      have h3 := Finset.sum_le_sum h1
      simp only [Finset.sum_add_distrib] at h3
      exact h3
    have hS1 : ∑ u ∈ S, ∑ v ∈ S, (if lt u v then a u * a v else 0) ≤ T * ∑ v ∈ S, a v := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hanc v hv) (ha v hv)
    have hS2 : ∑ u ∈ S, ∑ v ∈ S, (if lt v u then a u * a v else 0) ≤ T * ∑ u ∈ S, a u := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      calc a u * (∑ v ∈ S.filter (fun v => lt v u), a v)
          ≤ a u * T := mul_le_mul_of_nonneg_left (hanc u hu) (ha u hu)
        _ = T * a u := mul_comm _ _
    have hS3 : ∑ u ∈ S, ∑ v ∈ S, (if ¬ lt u v ∧ ¬ lt v u then a u / ((I u).card : ℝ) else 0) =
        ∑ u ∈ S, a u := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hfilt : S.filter (fun v => ¬ lt u v ∧ ¬ lt v u) = I u := by
        ext v; simp only [I, Finset.mem_filter]; tauto
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel₀ _ (ne_of_gt (hI_pos u hu))]
    have hS4 : ∑ u ∈ S, ∑ v ∈ S, (if ¬ lt u v ∧ ¬ lt v u then a v / ((I v).card : ℝ) else 0) =
        ∑ v ∈ S, a v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← Finset.sum_filter]
      change ∑ u ∈ I v, a v / ((I v).card : ℝ) = a v
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt (hI_pos v hv))]
    linarith
  have hsum_nn : 0 ≤ ∑ v ∈ S, a v := Finset.sum_nonneg ha
  by_cases h0 : ∑ v ∈ S, a v = 0
  · linarith
  · have hpos : 0 < ∑ v ∈ S, a v := lt_of_le_of_ne hsum_nn (Ne.symm h0)
    nlinarith

end LemmaA

/-! ## Section 3 (Lemma B): 3-Term Hölder Edge-to-Vertex Dual Transfer -/

section LemmaB

/-- Closed neighborhood inside a vertex subset `U ⊆ Fin k`. -/
def closedNbhdIn {k : ℕ} (Γ : SimpleGraph (Fin k)) [DecidableRel Γ.Adj]
    (U : Finset (Fin k)) (z : Fin k) : Finset (Fin k) :=
  U.filter (fun u => u = z ∨ Γ.Adj u z)

/-- Degree plus 1 inside a vertex subset `U ⊆ Fin k`. -/
noncomputable def degPlusOneIn {k : ℕ} (Γ : SimpleGraph (Fin k)) [DecidableRel Γ.Adj]
    (U : Finset (Fin k)) (z : Fin k) : ℝ :=
  ((U.filter (fun w => Γ.Adj z w)).card : ℝ) + 1

lemma degPlusOneIn_ge_one {k : ℕ} (Γ : SimpleGraph (Fin k)) [DecidableRel Γ.Adj]
    (U : Finset (Fin k)) (z : Fin k) : 1 ≤ degPlusOneIn Γ U z := by
  unfold degPlusOneIn
  linarith [Nat.cast_nonneg (α := ℝ) (U.filter (fun w => Γ.Adj z w)).card]

lemma degPlusOneIn_pos {k : ℕ} (Γ : SimpleGraph (Fin k)) [DecidableRel Γ.Adj]
    (U : Finset (Fin k)) (z : Fin k) : 0 < degPlusOneIn Γ U z :=
  lt_of_lt_of_le zero_lt_one (degPlusOneIn_ge_one Γ U z)

lemma card_closedNbhdIn_le {k : ℕ} (Γ : SimpleGraph (Fin k)) [DecidableRel Γ.Adj]
    (U : Finset (Fin k)) (z : Fin k) :
    ((closedNbhdIn Γ U z).card : ℝ) ≤ degPlusOneIn Γ U z := by
  have hsub : closedNbhdIn Γ U z ⊆ insert z (U.filter (fun w => Γ.Adj z w)) := by
    intro u hu
    simp only [closedNbhdIn, Finset.mem_filter] at hu
    rcases hu.2 with rfl | hadj
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hu.1, hadj.symm⟩)
  have hcard : (closedNbhdIn Γ U z).card ≤ (U.filter (fun w => Γ.Adj z w)).card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  unfold degPlusOneIn
  exact_mod_cast hcard

/-- **Lemma B1 (3-Term Hölder Pointwise Edge Jump Bound)**:
for any `A ⊆ U`, `S ⊆ A` with `∀ z ∈ S, u ∈ closedNbhdIn Γ U z`, and
`∑_{z ∈ S} (degPlusOneIn Γ U z)⁻¹ ≤ P_0`:
`(∑_{z ∈ S} (degPlusOneIn Γ U z)⁻¹ * r z)^2 ≤
  P_0^(1/3) * (degPlusOneIn Γ U u)^(2/3) *
    ∑_{z ∈ A.filter (fun z => u ∈ closedNbhdIn Γ U z)} (degPlusOneIn Γ U z)^(-5/3) * (r z)^2`. -/
lemma holder3_edge_sq_le {k : ℕ} (Γ : SimpleGraph (Fin k)) [DecidableRel Γ.Adj]
    (U A S : Finset (Fin k)) (u : Fin k) (hAU : A ⊆ U)
    {r : Fin k → ℝ} (hr : ∀ z, 0 ≤ r z)
    (hSA : S ⊆ A) (hSnb : ∀ z ∈ S, u ∈ closedNbhdIn Γ U z)
    {P0 : ℝ} (hP0 : 0 ≤ P0)
    (hply : ∑ z ∈ S, (degPlusOneIn Γ U z)⁻¹ ≤ P0) :
    (∑ z ∈ S, (degPlusOneIn Γ U z)⁻¹ * r z) ^ 2 ≤
      P0 ^ ((1 : ℝ) / 3) * (degPlusOneIn Γ U u) ^ ((2 : ℝ) / 3) *
        ∑ z ∈ A.filter (fun z => u ∈ closedNbhdIn Γ U z),
          (degPlusOneIn Γ U z) ^ (-(5 : ℝ) / 3) * (r z) ^ 2 := by
  let d : Fin k → ℝ := degPlusOneIn Γ U
  have hd : ∀ z, 0 < d z := degPlusOneIn_pos Γ U
  set B1 : ℝ := ∑ z ∈ S, (d z)⁻¹
  set B3 : ℝ := ∑ z ∈ S, (d z) ^ (-(5 : ℝ) / 3) * (r z) ^ 2
  have hB1_nn : 0 ≤ B1 := Finset.sum_nonneg fun z _ => inv_nonneg.mpr (le_of_lt (hd z))
  have hB3_nn : 0 ≤ B3 := Finset.sum_nonneg fun z _ =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt (hd z)) _) (sq_nonneg _)
  have hS_sub_nb : S ⊆ closedNbhdIn Γ U u := fun z hz => by
    have h := hSnb z hz
    simp only [closedNbhdIn, Finset.mem_filter] at h ⊢
    refine ⟨hAU (hSA hz), ?_⟩
    rcases h.2 with rfl | hadj
    · exact Or.inl rfl
    · exact Or.inr hadj.symm
  have hS_sub_filt : S ⊆ A.filter (fun z => u ∈ closedNbhdIn Γ U z) := fun z hz =>
    Finset.mem_filter.mpr ⟨hSA hz, hSnb z hz⟩
  have hB3_le_full : B3 ≤ ∑ z ∈ A.filter (fun z => u ∈ closedNbhdIn Γ U z),
      (d z) ^ (-(5 : ℝ) / 3) * (r z) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hS_sub_filt fun z _ _ =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt (hd z)) _) (sq_nonneg _)
  have hcard_le : (S.card : ℝ) ≤ d u :=
    (Nat.cast_le.mpr (Finset.card_le_card hS_sub_nb)).trans (card_closedNbhdIn_le Γ U u)
  have hrhs_nn : 0 ≤ P0 ^ ((1 : ℝ) / 3) * (d u) ^ ((2 : ℝ) / 3) *
      ∑ z ∈ A.filter (fun z => u ∈ closedNbhdIn Γ U z),
        (d z) ^ (-(5 : ℝ) / 3) * (r z) ^ 2 :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hP0 _) (Real.rpow_nonneg (le_of_lt (hd u)) _))
      (Finset.sum_nonneg fun z _ => mul_nonneg (Real.rpow_nonneg (le_of_lt (hd z)) _) (sq_nonneg _))
  by_cases hB3_zero : B3 = 0
  · have hzero : ∀ z ∈ S, (d z)⁻¹ * r z = 0 := by
      intro z hz
      have ht := (Finset.sum_eq_zero_iff_of_nonneg fun w _ =>
        mul_nonneg (Real.rpow_nonneg (le_of_lt (hd w)) _) (sq_nonneg _)).mp hB3_zero z hz
      have hrz : r z = 0 := by
        rcases mul_eq_zero.mp ht with hpow | hsq
        · exact absurd hpow (ne_of_gt (Real.rpow_pos_of_pos (hd z) _))
        · exact eq_zero_of_pow_eq_zero hsq
      simp [hrz]
    rw [Finset.sum_eq_zero hzero, zero_pow (by norm_num)]
    exact hrhs_nn
  · have hB3_pos : 0 < B3 := lt_of_le_of_ne hB3_nn (Ne.symm hB3_zero)
    have hS_ne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact hB3_zero (by simp [B3, hempty])
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS_ne
    have hB1_pos : 0 < B1 := by
      obtain ⟨z0, hz0⟩ := hS_ne
      exact Finset.sum_pos (fun z _ => inv_pos.mpr (hd z)) ⟨z0, hz0⟩
    have hterm : ∀ z ∈ S,
        ((d z)⁻¹ * r z) / (B1 ^ ((1 : ℝ) / 6) * (S.card : ℝ) ^ ((1 : ℝ) / 3) * B3 ^ ((1 : ℝ) / 2)) ≤
          (1 / 6 : ℝ) * ((d z)⁻¹ / B1) + (1 / 3 : ℝ) * (1 / (S.card : ℝ)) +
            (1 / 2 : ℝ) * (((d z) ^ (-(5 : ℝ) / 3) * (r z) ^ 2) / B3) := by
      intro z _
      have hgm := Real.geom_mean_le_arith_mean3_weighted
        (show (0 : ℝ) ≤ 1 / 6 by norm_num) (show (0 : ℝ) ≤ 1 / 3 by norm_num)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (div_nonneg (inv_nonneg.mpr (le_of_lt (hd z))) (le_of_lt hB1_pos))
        (div_nonneg zero_le_one (le_of_lt hcard_pos))
        (div_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt (hd z)) (-(5 : ℝ) / 3)) (sq_nonneg (r z)))
          (le_of_lt hB3_pos))
        (by norm_num)
      refine le_trans ?_ hgm
      rw [Real.div_rpow (inv_nonneg.mpr (le_of_lt (hd z))) (le_of_lt hB1_pos),
          Real.div_rpow zero_le_one (le_of_lt hcard_pos), Real.one_rpow,
          Real.div_rpow (mul_nonneg (Real.rpow_nonneg (le_of_lt (hd z)) _) (sq_nonneg _))
            (le_of_lt hB3_pos),
          Real.mul_rpow (Real.rpow_nonneg (le_of_lt (hd z)) _) (sq_nonneg _),
          ← Real.rpow_neg_one (d z), ← Real.rpow_mul (le_of_lt (hd z)),
          ← Real.rpow_mul (le_of_lt (hd z)),
          ← Real.rpow_natCast (r z) 2, ← Real.rpow_mul (hr z)]
      have he_r : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [he_r, Real.rpow_one]
      have hd_comb : (d z) ^ ((-1 : ℝ) * (1 / 6 : ℝ)) * (d z) ^ (-(5 : ℝ) / 3 * (1 / 2 : ℝ)) =
          (d z) ^ (-1 : ℝ) := by
        rw [← Real.rpow_add (hd z)]; congr 1; ring
      have hLHS :
          (d z) ^ ((-1 : ℝ) * (1 / 6 : ℝ)) / B1 ^ ((1 : ℝ) / 6) *
              (1 / (S.card : ℝ) ^ ((1 : ℝ) / 3)) *
              ((d z) ^ (-(5 : ℝ) / 3 * (1 / 2 : ℝ)) * r z / B3 ^ ((1 : ℝ) / 2)) =
            ((d z) ^ ((-1 : ℝ) * (1 / 6 : ℝ)) * (d z) ^ (-(5 : ℝ) / 3 * (1 / 2 : ℝ)) * r z) /
              (B1 ^ ((1 : ℝ) / 6) * (S.card : ℝ) ^ ((1 : ℝ) / 3) * B3 ^ ((1 : ℝ) / 2)) := by
        ring
      rw [hLHS, hd_comb]
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_div,
      div_self (ne_of_gt hB1_pos), mul_one_div_cancel (ne_of_gt hcard_pos),
      div_self (ne_of_gt hB3_pos)] at hsum
    have hdenom_pos : 0 < B1 ^ ((1 : ℝ) / 6) * (S.card : ℝ) ^ ((1 : ℝ) / 3) * B3 ^ ((1 : ℝ) / 2) :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos hB1_pos _) (Real.rpow_pos_of_pos hcard_pos _))
        (Real.rpow_pos_of_pos hB3_pos _)
    have hlin : ∑ z ∈ S, (d z)⁻¹ * r z ≤
        B1 ^ ((1 : ℝ) / 6) * (S.card : ℝ) ^ ((1 : ℝ) / 3) * B3 ^ ((1 : ℝ) / 2) := by
      have h1 : (∑ z ∈ S, (d z)⁻¹ * r z) /
          (B1 ^ ((1 : ℝ) / 6) * (S.card : ℝ) ^ ((1 : ℝ) / 3) * B3 ^ ((1 : ℝ) / 2)) ≤ 1 := by
        linarith
      simpa using (div_le_iff₀ hdenom_pos).mp h1
    have hsum_nn : 0 ≤ ∑ z ∈ S, (d z)⁻¹ * r z :=
      Finset.sum_nonneg fun z _ => mul_nonneg (inv_nonneg.mpr (le_of_lt (hd z))) (hr z)
    have hsq := pow_le_pow_left₀ hsum_nn hlin 2
    have hrpow_sq :
        (B1 ^ ((1 : ℝ) / 6) * (S.card : ℝ) ^ ((1 : ℝ) / 3) * B3 ^ ((1 : ℝ) / 2)) ^ 2 =
          B1 ^ ((1 : ℝ) / 3) * (S.card : ℝ) ^ ((2 : ℝ) / 3) * B3 := by
      rw [mul_pow, mul_pow,
        ← Real.rpow_natCast (B1 ^ _) 2, ← Real.rpow_mul (le_of_lt hB1_pos),
        ← Real.rpow_natCast ((S.card : ℝ) ^ _) 2, ← Real.rpow_mul (le_of_lt hcard_pos),
        ← Real.rpow_natCast (B3 ^ _) 2, ← Real.rpow_mul (le_of_lt hB3_pos)]
      have h1 : (1 : ℝ) / 6 * ((2 : ℕ) : ℝ) = 1 / 3 := by norm_num
      have h2 : (1 : ℝ) / 3 * ((2 : ℕ) : ℝ) = 2 / 3 := by norm_num
      have h3 : (1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = 1 := by norm_num
      rw [h1, h2, h3, Real.rpow_one]
    rw [hrpow_sq] at hsq
    calc (∑ z ∈ S, (d z)⁻¹ * r z) ^ 2
        ≤ B1 ^ ((1 : ℝ) / 3) * (S.card : ℝ) ^ ((2 : ℝ) / 3) * B3 := hsq
      _ ≤ P0 ^ ((1 : ℝ) / 3) * (d u) ^ ((2 : ℝ) / 3) *
            ∑ z ∈ A.filter (fun z => u ∈ closedNbhdIn Γ U z),
              (d z) ^ (-(5 : ℝ) / 3) * (r z) ^ 2 :=
          mul_le_mul
            (mul_le_mul (Real.rpow_le_rpow hB1_nn hply (by norm_num))
              (Real.rpow_le_rpow (le_of_lt hcard_pos) hcard_le (by norm_num))
              (Real.rpow_nonneg (le_of_lt hcard_pos) _) (Real.rpow_nonneg hP0 _))
            hB3_le_full hB3_nn
            (mul_nonneg (Real.rpow_nonneg hP0 _) (Real.rpow_nonneg (le_of_lt (hd u)) _))

/-- Vertex jump dual function for Lemma B. -/
noncomputable def jumpDual {k : ℕ} (Γ : SimpleGraph (Fin k)) [DecidableRel Γ.Adj]
    (U A : Finset (Fin k)) (r : Fin k → ℝ) (P0 : ℝ) (u : Fin k) : ℝ :=
  if u ∈ U then
    P0 ^ ((1 : ℝ) / 3) * (degPlusOneIn Γ U u) ^ ((2 : ℝ) / 3) *
      ∑ z ∈ A.filter (fun z => u ∈ closedNbhdIn Γ U z),
        (degPlusOneIn Γ U z) ^ (-(5 : ℝ) / 3) * (r z) ^ 2
  else 0

lemma jumpDual_nonneg {k : ℕ} (Γ : SimpleGraph (Fin k)) [DecidableRel Γ.Adj]
    (U A : Finset (Fin k)) (r : Fin k → ℝ) {P0 : ℝ} (hP0 : 0 ≤ P0) (u : Fin k) :
    0 ≤ jumpDual Γ U A r P0 u := by
  unfold jumpDual
  split_ifs
  · exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hP0 _)
        (Real.rpow_nonneg (le_of_lt (degPlusOneIn_pos Γ U u)) _))
      (Finset.sum_nonneg fun z _ =>
        mul_nonneg (Real.rpow_nonneg (le_of_lt (degPlusOneIn_pos Γ U z)) _) (sq_nonneg _))
  · exact le_rfl

/-- **Lemma B2 (Total Vertex-Weighted Dual Cost of `jumpDual`)**:
when `w_sub u ≤ 2 * (degPlusOneIn Γ U u)^(-2/3)` for all `u ∈ U`, the `(degPlusOneIn Γ U u)^(2/3)`
factor cancels and summing over `u` yields:
`∑ u, w_sub u * jumpDual Γ U A r P0 u ≤ 2 * P0^(1/3) * (∑_{z ∈ A} (degPlusOneIn Γ U z)⁻¹ * (r z)^3)^(2/3) * n^(1/3)`. -/
lemma holder3_jump_cost_le {k n : ℕ} (hkn : k ≤ n)
    (Γ : SimpleGraph (Fin k)) [DecidableRel Γ.Adj]
    (U A : Finset (Fin k)) {w_sub r : Fin k → ℝ}
    (hw_sub : ∀ u ∈ U, w_sub u ≤ 2 * (degPlusOneIn Γ U u) ^ (-(2 : ℝ) / 3))
    (hr : ∀ z, 0 ≤ r z) {P0 : ℝ} (hP0 : 0 ≤ P0) :
    ∑ u : Fin k, w_sub u * jumpDual Γ U A r P0 u ≤
      2 * P0 ^ ((1 : ℝ) / 3) *
        (∑ z ∈ A, (degPlusOneIn Γ U z)⁻¹ * (r z) ^ 3) ^ ((2 : ℝ) / 3) *
        (n : ℝ) ^ ((1 : ℝ) / 3) := by
  let d : Fin k → ℝ := degPlusOneIn Γ U
  have hd : ∀ z, 0 < d z := degPlusOneIn_pos Γ U
  have hsum_U : ∑ u : Fin k, w_sub u * jumpDual Γ U A r P0 u =
      ∑ u ∈ U, w_sub u * jumpDual Γ U A r P0 u := by
    symm
    refine Finset.sum_subset (Finset.subset_univ U) fun u _ hu => ?_
    simp [jumpDual, hu]
  rw [hsum_U]
  have hpw : ∀ u ∈ U, w_sub u * jumpDual Γ U A r P0 u ≤
      2 * P0 ^ ((1 : ℝ) / 3) *
        ∑ z ∈ A.filter (fun z => u ∈ closedNbhdIn Γ U z),
          (d z) ^ (-(5 : ℝ) / 3) * (r z) ^ 2 := by
    intro u hu
    have hjd_nn : 0 ≤ jumpDual Γ U A r P0 u := jumpDual_nonneg Γ U A r hP0 u
    have h1 := mul_le_mul_of_nonneg_right (hw_sub u hu) hjd_nn
    refine h1.trans_eq ?_
    unfold jumpDual
    rw [if_pos hu]
    have hcancel : (d u) ^ (-(2 : ℝ) / 3) * (d u) ^ ((2 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add (hd u), show -(2 : ℝ) / 3 + 2 / 3 = 0 by ring, Real.rpow_zero]
    calc 2 * (d u) ^ (-(2 : ℝ) / 3) *
            (P0 ^ ((1 : ℝ) / 3) * (d u) ^ ((2 : ℝ) / 3) *
              ∑ z ∈ A.filter (fun z => u ∈ closedNbhdIn Γ U z),
                (d z) ^ (-(5 : ℝ) / 3) * (r z) ^ 2)
        = 2 * P0 ^ ((1 : ℝ) / 3) * ((d u) ^ (-(2 : ℝ) / 3) * (d u) ^ ((2 : ℝ) / 3)) *
            ∑ z ∈ A.filter (fun z => u ∈ closedNbhdIn Γ U z),
              (d z) ^ (-(5 : ℝ) / 3) * (r z) ^ 2 := by ring
      _ = 2 * P0 ^ ((1 : ℝ) / 3) *
            ∑ z ∈ A.filter (fun z => u ∈ closedNbhdIn Γ U z),
              (d z) ^ (-(5 : ℝ) / 3) * (r z) ^ 2 := by rw [hcancel, mul_one]
  have hstep1 : ∑ u ∈ U, w_sub u * jumpDual Γ U A r P0 u ≤
      2 * P0 ^ ((1 : ℝ) / 3) *
        ∑ u ∈ U, ∑ z ∈ A.filter (fun z => u ∈ closedNbhdIn Γ U z),
          (d z) ^ (-(5 : ℝ) / 3) * (r z) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hpw
  have hswap :
      ∑ u ∈ U, ∑ z ∈ A.filter (fun z => u ∈ closedNbhdIn Γ U z),
          (d z) ^ (-(5 : ℝ) / 3) * (r z) ^ 2 =
        ∑ z ∈ A, ((closedNbhdIn Γ U z).card : ℝ) * ((d z) ^ (-(5 : ℝ) / 3) * (r z) ^ 2) := by
    trans ∑ u ∈ U, ∑ z ∈ A,
        if u ∈ closedNbhdIn Γ U z then (d z) ^ (-(5 : ℝ) / 3) * (r z) ^ 2 else 0
    · refine Finset.sum_congr rfl fun u _ => Finset.sum_filter _ _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.sum_filter]
      have hfilt : U.filter (fun u => u ∈ closedNbhdIn Γ U z) = closedNbhdIn Γ U z := by
        ext u; simp only [closedNbhdIn, Finset.mem_filter]; tauto
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  have hstep2 : ∑ z ∈ A, ((closedNbhdIn Γ U z).card : ℝ) * ((d z) ^ (-(5 : ℝ) / 3) * (r z) ^ 2) ≤
      ∑ z ∈ A, (d z) ^ (-(2 : ℝ) / 3) * (r z) ^ 2 := by
    refine Finset.sum_le_sum fun z _ => ?_
    have hle := card_closedNbhdIn_le Γ U z
    have hmul := mul_le_mul_of_nonneg_right hle
      (mul_nonneg (Real.rpow_nonneg (le_of_lt (hd z)) (-(5 : ℝ) / 3)) (sq_nonneg (r z)))
    refine hmul.trans_eq ?_
    have hpow : d z * (d z) ^ (-(5 : ℝ) / 3) = (d z) ^ (-(2 : ℝ) / 3) := by
      conv_lhs => lhs; rw [← Real.rpow_one (d z)]
      rw [← Real.rpow_add (hd z)]; congr 1; ring
    calc d z * ((d z) ^ (-(5 : ℝ) / 3) * (r z) ^ 2)
        = (d z * (d z) ^ (-(5 : ℝ) / 3)) * (r z) ^ 2 := by ring
      _ = (d z) ^ (-(2 : ℝ) / 3) * (r z) ^ 2 := by rw [hpow]
  have hstep3 := holder23_sum_le hkn A hd hr
  have hconst_nn : 0 ≤ 2 * P0 ^ ((1 : ℝ) / 3) := mul_nonneg (by norm_num) (Real.rpow_nonneg hP0 _)
  rw [hswap] at hstep1
  calc ∑ u ∈ U, w_sub u * jumpDual Γ U A r P0 u
      ≤ 2 * P0 ^ ((1 : ℝ) / 3) *
          ∑ z ∈ A, ((closedNbhdIn Γ U z).card : ℝ) * ((d z) ^ (-(5 : ℝ) / 3) * (r z) ^ 2) :=
        hstep1
    _ ≤ 2 * P0 ^ ((1 : ℝ) / 3) *
          ((∑ z ∈ A, (d z)⁻¹ * (r z) ^ 3) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left (hstep2.trans hstep3) hconst_nn
    _ = 2 * P0 ^ ((1 : ℝ) / 3) *
          (∑ z ∈ A, (d z)⁻¹ * (r z) ^ 3) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) := by ring

end LemmaB

/-! ## Section 4 (Lemma C): Outermost-First Water-Filling Embedding on `P_{small,top}` -/

section LemmaC

/-- Elementary 1-step water-filling Lipschitz inequality:
for `x, y ∈ [0, 1]` and `α, β ≥ 0`, letting `x' = min 1 (x + α)` and `y' = min 1 (y + β)`:
`|(x' - x) - (y' - y)| ≤ 2 * |α - β| + (|x - y| - |x' - y'|)`. -/
lemma waterfill_step_abs_le {x y α β : ℝ} (hx1 : x ≤ 1) (hy1 : y ≤ 1)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    |(min 1 (x + α) - x) - (min 1 (y + β) - y)| ≤
      2 * |α - β| + (|x - y| - |min 1 (x + α) - min 1 (y + β)|) := by
  -- First handle the equal-increment case `α = β`: exact equality `|(x'-x) - (y'-y)| = |x-y| - |x'-y'|`.
  have heq_inc : ∀ {a b c : ℝ}, a ≤ 1 → b ≤ 1 → 0 ≤ c →
      |(min 1 (a + c) - a) - (min 1 (b + c) - b)| = |a - b| - |min 1 (a + c) - min 1 (b + c)| := by
    intro a b c ha hb hc
    rcases le_total a b with hab | hba
    · have h1 : min 1 (a + c) ≤ min 1 (b + c) := min_le_min_left 1 (by linarith)
      have h2 : min 1 (b + c) - b ≤ min 1 (a + c) - a := by
        rcases min_cases 1 (a + c) with ⟨hmin_a, hle_a⟩ | ⟨hmin_a, hle_a⟩
        · rw [hmin_a]; have := min_le_left 1 (b + c); linarith
        · rw [hmin_a]; have := min_le_right 1 (b + c); linarith
      rw [abs_of_nonneg (by linarith : 0 ≤ (min 1 (a + c) - a) - (min 1 (b + c) - b)),
          abs_of_nonpos (by linarith : a - b ≤ 0),
          abs_of_nonpos (by linarith : min 1 (a + c) - min 1 (b + c) ≤ 0)]
      ring
    · have h1 : min 1 (b + c) ≤ min 1 (a + c) := min_le_min_left 1 (by linarith)
      have h2 : min 1 (a + c) - a ≤ min 1 (b + c) - b := by
        rcases min_cases 1 (b + c) with ⟨hmin_b, hle_b⟩ | ⟨hmin_b, hle_b⟩
        · rw [hmin_b]; have := min_le_left 1 (a + c); linarith
        · rw [hmin_b]; have := min_le_right 1 (a + c); linarith
      rw [abs_of_nonpos (by linarith : (min 1 (a + c) - a) - (min 1 (b + c) - b) ≤ 0),
          abs_of_nonneg (by linarith : 0 ≤ a - b),
          abs_of_nonneg (by linarith : 0 ≤ min 1 (a + c) - min 1 (b + c))]
      ring
  -- Compare `(y, min 1 (y + α))` vs `(y, min 1 (y + β))`.
  have hmin_lip : |min 1 (y + α) - min 1 (y + β)| ≤ |α - β| := by
    rcases le_total (y + α) 1 with hα1 | hα1 <;> rcases le_total (y + β) 1 with hβ1 | hβ1
    · rw [min_eq_right hα1, min_eq_right hβ1]
      have : (y + α) - (y + β) = α - β := by ring
      rw [this]
    · rw [min_eq_right hα1, min_eq_left hβ1, abs_le]
      constructor <;> linarith [le_abs_self (α - β), neg_abs_le (α - β), abs_nonneg (α - β)]
    · rw [min_eq_left hα1, min_eq_right hβ1, abs_le]
      constructor <;> linarith [le_abs_self (α - β), neg_abs_le (α - β), abs_nonneg (α - β)]
    · rw [min_eq_left hα1, min_eq_left hβ1, sub_self, abs_zero]
      exact abs_nonneg _
  have htri1 : |(min 1 (x + α) - x) - (min 1 (y + β) - y)| ≤
      |(min 1 (x + α) - x) - (min 1 (y + α) - y)| + |min 1 (y + α) - min 1 (y + β)| := by
    have hsplit : (min 1 (x + α) - x) - (min 1 (y + β) - y) =
        ((min 1 (x + α) - x) - (min 1 (y + α) - y)) + (min 1 (y + α) - min 1 (y + β)) := by ring
    rw [hsplit]; exact abs_add_le _ _
  have htri2 : |min 1 (x + α) - min 1 (y + β)| - |min 1 (x + α) - min 1 (y + α)| ≤
      |min 1 (y + α) - min 1 (y + β)| := by
    have hsplit : min 1 (x + α) - min 1 (y + β) =
        (min 1 (x + α) - min 1 (y + α)) + (min 1 (y + α) - min 1 (y + β)) := by ring
    have := abs_add_le (min 1 (x + α) - min 1 (y + α)) (min 1 (y + α) - min 1 (y + β))
    rw [← hsplit] at this; linarith
  rw [heq_inc hx1 hy1 hα] at htri1
  linarith

/-- Summation by parts for nonincreasing nonnegative weights `ρ : ℕ → ℝ` and nonnegative
`D : ℕ → ℝ` with `D 0 = 0`: `∑ j ∈ Finset.range M, (D j - D (j + 1)) * ρ j ≤ 0`. -/
lemma sum_by_parts_noninc_le : ∀ (M : ℕ) (D ρ : ℕ → ℝ),
    D 0 = 0 → (∀ j, 0 ≤ D j) → (∀ j, 0 ≤ ρ j) →
    (∀ j, j + 1 < M → ρ (j + 1) ≤ ρ j) →
    ∑ j ∈ Finset.range M, (D j - D (j + 1)) * ρ j ≤ 0 := by
  intro M
  induction M with
  | zero => intro _ _ _ _ _ _; simp
  | succ M ih =>
    intro D ρ hD0 hD hρ hmono
    by_cases hM0 : M = 0
    · subst hM0
      rw [Finset.sum_range_one, hD0, zero_sub, neg_mul, Left.neg_nonpos_iff]
      exact mul_nonneg (hD 1) (hρ 0)
    · have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
      -- Prove the sharper bound `∑_{j < M} (D j - D (j+1)) * ρ j ≤ - D M * ρ (M - 1)`.
      suffices hstrong : ∀ (m : ℕ), 0 < m →
          (∀ j, j + 1 < m → ρ (j + 1) ≤ ρ j) →
          ∑ j ∈ Finset.range m, (D j - D (j + 1)) * ρ j ≤ - D m * ρ (m - 1) by
        refine (hstrong (M + 1) (Nat.succ_pos M) hmono).trans ?_
        have : 0 ≤ D (M + 1) * ρ M := mul_nonneg (hD (M + 1)) (hρ M)
        simp only [Nat.add_sub_cancel]; linarith
      intro m
      induction m with
      | zero => intro h0; exact absurd h0 (lt_irrefl 0)
      | succ m ihm =>
        intro _ hmono_m
        by_cases hm0 : m = 0
        · subst hm0
          simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, hD0, zero_sub,
            neg_mul, Nat.sub_self]
          exact le_rfl
        · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
          rw [Finset.sum_range_succ]
          have hprev := ihm hm_pos fun j hj => hmono_m j (by omega)
          have hstep : ρ m ≤ ρ (m - 1) := by
            have := hmono_m (m - 1) (by omega)
            rwa [Nat.sub_add_cancel hm_pos] at this
          have hDM : 0 ≤ D m * (ρ (m - 1) - ρ m) := mul_nonneg (hD m) (by linarith)
          simp only [Nat.add_sub_cancel]
          linarith

/-- Light-cap strict interior of a sphere `z ∈ V''` inside `V''` under a `LightCapSetup`. -/
noncomputable def lightIn {k d : ℕ} {Γ : SimpleGraph (Fin k)} [DecidableRel Γ.Adj]
    {isBall : Fin k → Bool} {c : Fin k → EuclideanSpace ℝ (Fin d)} {r : Fin k → ℝ}
    {V'' : Finset (Fin k)} {μ : ProbMeasure k}
    (S : LightCapSetup Γ isBall c r V'' μ) (z : Fin k) : Finset (Fin k) :=
  V''.filter (fun u => u ≠ z ∧ ¬ Γ.Adj u z ∧ ‖S.f0 u - S.aL z‖ < S.ρL z)

/-- Edge separation for `lightIn`: if `u, v ∈ V''`, `Γ.Adj u v`, `u ∈ lightIn S z`, and
`v ∉ lightIn S z`, then `v ∈ closedNbhdIn Γ V'' z` (in fact `Γ.Adj v z`). -/
lemma lightIn_edge_boundary {k d : ℕ} {Γ : SimpleGraph (Fin k)} [DecidableRel Γ.Adj]
    {isBall : Fin k → Bool} {c : Fin k → EuclideanSpace ℝ (Fin d)} {r : Fin k → ℝ}
    (hadj : ∀ u v, Γ.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    {V'' : Finset (Fin k)} {μ : ProbMeasure k}
    (S : LightCapSetup Γ isBall c r V'' μ)
    {z u v : Fin k} (hz : z ∈ V'') (hz_sph : isBall z = false)
    (hu : u ∈ lightIn S z) (hv_mem : v ∈ V'') (hv_not : v ∉ lightIn S z) (huv : Γ.Adj u v) :
    v ∈ closedNbhdIn Γ V'' z := by
  simp only [lightIn, Finset.mem_filter] at hu hv_not
  simp only [closedNbhdIn, Finset.mem_filter]
  refine ⟨hv_mem, ?_⟩
  by_contra hnot
  push Not at hnot
  have hv_far : ¬ ‖S.f0 v - S.aL z‖ < S.ρL z := fun hlt =>
    hv_not ⟨hv_mem, hnot.1, hnot.2, hlt⟩
  obtain ⟨x0, hx0u, hx0v⟩ := ((hadj u v).mp huv).2
  have h1 := (S.side_strict z hz hz_sph u hu.1 hu.2.1 hu.2.2.1).1 hu.2.2.2 x0 hx0u
  have h2 := (S.side_strict z hz hz_sph v hv_mem hnot.1 hnot.2).2 hv_far x0 hx0v
  linarith

/-- Strict cap containment `S.ltCap z u` implies `u ∈ lightIn S z`. -/
lemma ltCap_mem_lightIn {k d : ℕ} {Γ : SimpleGraph (Fin k)} [DecidableRel Γ.Adj]
    {isBall : Fin k → Bool} {c : Fin k → EuclideanSpace ℝ (Fin d)} {r : Fin k → ℝ}
    (hadj : ∀ u v, Γ.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    {V'' : Finset (Fin k)} {μ : ProbMeasure k}
    (S : LightCapSetup Γ isBall c r V'' μ)
    (z u : {v : Fin k // v ∈ V'' ∧ isBall v = false}) (hzu : S.ltCap z u) :
    u.1 ∈ lightIn S z.1 := by
  simp only [lightIn, Finset.mem_filter]
  refine ⟨u.2.1, ?_, ?_, ?_⟩
  · intro heq
    have hsub : z = u := Subtype.ext heq.symm
    subst hsub; exact S.ltCap_irrefl z hzu
  · intro hadj_uz
    obtain ⟨x0, hx0u, hx0z⟩ := ((hadj u.1 z.1).mp hadj_uz).2
    let q := mobiusMap S.x (stereoProj x0)
    have hq_norm : ‖q‖ = 1 :=
      mobiusMap_norm_eq_one S.x_norm_lt (stereoProj_norm_eq_one x0)
    have hqu : ‖q - S.aL u.1‖ ≤ S.ρL u.1 := S.obj_subset_closedCap u.1 x0 hx0u
    have hqz_lt : ‖q - S.aL z.1‖ < S.ρL z.1 := (S.ltCap_def z u).mp hzu q hq_norm hqu
    have hx0z_sph : x0 ∈ Metric.sphere (c z.1) (r z.1) := by
      simpa [mixedObj, z.2.2] using hx0z
    have hqz_eq : ‖q - S.aL z.1‖ = S.ρL z.1 := S.sphere_on_bdry z.1 z.2.1 z.2.2 x0 hx0z_sph
    linarith
  · have hfu_on : ‖S.f0 u.1 - S.aL u.1‖ = S.ρL u.1 := by
      rw [S.f0_eq u.1]
      exact S.sphere_on_bdry u.1 u.2.1 u.2.2 (S.p u.1) (Metric.mem_sphere.mpr (S.p_sphere u.1))
    exact (S.ltCap_def z u).mp hzu (S.f0 u.1) (S.f0_norm u.1) (le_of_eq hfu_on)

open Classical in
/-- Helper: every `Finset` admits a duplicate-free list sorted in nonincreasing order of `f`. -/
private lemma exists_list_noninc {α : Type*} [DecidableEq α] (A : Finset α) (f : α → ℝ) :
    ∃ L : List α, L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ A) ∧ L.Pairwise (fun x y => f y ≤ f x) := by
  induction hcard : A.card generalizing A with
  | zero =>
    have hemp : A = ∅ := Finset.card_eq_zero.mp hcard
    exact ⟨[], List.nodup_nil, by simp [hemp], List.Pairwise.nil⟩
  | succ m ih =>
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x0, hx0_mem, hx0_max⟩ := A.exists_max_image f hne
    have hcard_er : (A.erase x0).card = m := by
      rw [Finset.card_erase_of_mem hx0_mem, hcard]; omega
    obtain ⟨L', hL'_nd, hL'_mem, hL'_pw⟩ := ih (A.erase x0) hcard_er
    refine ⟨x0 :: L', ?_, ?_, ?_⟩
    · refine List.nodup_cons.mpr ⟨fun hmem => ?_, hL'_nd⟩
      exact (Finset.mem_erase.mp ((hL'_mem x0).mp hmem)).1 rfl
    · intro x
      rw [List.mem_cons, hL'_mem]
      by_cases hx : x = x0
      · subst hx; simp [hx0_mem]
      · simp [Finset.mem_erase, hx]
    · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, hL'_pw⟩
      exact hx0_max y (Finset.mem_of_mem_erase ((hL'_mem y).mp hy))

/-- Helper: `6`-term Cauchy–Schwarz `(a + b + c + d + e + f)² ≤ 6 (a² + b² + c² + d² + e² + f²)`. -/
private lemma sq_sum6_le (a b c d e f : ℝ) :
    (a + b + c + d + e + f) ^ 2 ≤ 6 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (a - e), sq_nonneg (a - f), sq_nonneg (b - c), sq_nonneg (b - d),
    sq_nonneg (b - e), sq_nonneg (b - f), sq_nonneg (c - d), sq_nonneg (c - e),
    sq_nonneg (c - f), sq_nonneg (d - e), sq_nonneg (d - f), sq_nonneg (e - f)]

/-- Shared canonical `P_small`, `P_big`, and Lemma A top-set definitions on `LightCapSetup`
(avoids duplicate `Classical` filter instances). -/
private noncomputable def ms3Small {k : ℕ} {Γ : SimpleGraph (Fin k)}
    {isBall : Fin k → Bool} {c : Fin k → EuclideanSpace ℝ (Fin 3)} {r : Fin k → ℝ}
    {V'' : Finset (Fin k)} {μ : ProbMeasure k}
    (S : LightCapSetup Γ isBall c r V'' μ) : Finset (Fin k) := by
  classical
  exact V''.filter (fun z => isBall z = false ∧ S.ρL z ≤ 1 / 4)

private noncomputable def ms3Big {k : ℕ} {Γ : SimpleGraph (Fin k)}
    {isBall : Fin k → Bool} {c : Fin k → EuclideanSpace ℝ (Fin 3)} {r : Fin k → ℝ}
    {V'' : Finset (Fin k)} {μ : ProbMeasure k}
    (S : LightCapSetup Γ isBall c r V'' μ) : Finset (Fin k) := by
  classical
  exact V''.filter (fun z => isBall z = false ∧ 1 / 4 < S.ρL z)

private noncomputable def ms3LightTop {k : ℕ} {Γ : SimpleGraph (Fin k)} [DecidableRel Γ.Adj]
    {isBall : Fin k → Bool} {c : Fin k → EuclideanSpace ℝ (Fin 3)} {r : Fin k → ℝ}
    {V'' : Finset (Fin k)} {μ : ProbMeasure k}
    (S : LightCapSetup Γ isBall c r V'' μ) (P : Finset (Fin k)) : Finset (Fin k) := by
  classical
  exact P.filter (fun z =>
    ∑ w ∈ P.filter (fun w =>
      ∃ (hw : w ∈ V'' ∧ isBall w = false) (hz : z ∈ V'' ∧ isBall z = false),
        S.ltCap ⟨w, hw⟩ ⟨z, hz⟩), (degPlusOneIn Γ V'' w)⁻¹ < 1)

open Classical in
/-- **Lemma C (Outermost-First Water-Filling Embedding on `P_{small,top}`)**:
given `S : LightCapSetup Γ isBall c r V'' μ` (in `d = 3`), `P_small = ms3Small S`,
and `P_small_top = ms3LightTop S (ms3Small S)`,
there exist `g_small : Fin k → EuclideanSpace ℝ (Fin 4)` and `w0 : Fin k → ℝ` such that:
1. `∀ u, 0 ≤ w0 u ∧ w0 u ≤ 1`;
2. `∀ u ∈ V'', ‖g_small u‖ ≤ 1 ∧ ‖g_small u - S.f0 u‖ ≤ 1 / 4`;
3. `∀ u ∈ P_small, u ∉ P_small_top → w0 u = 0`;
4. for every edge `Γ.Adj u v` with `u ∈ V''` and `v ∈ V''`:
   `‖g_small u - g_small v‖ ≤ w0 u * (2 * S.ρL u) + w0 v * (2 * S.ρL v) +
     2 * ∑ z ∈ P_small_top.filter (fun z => u ∈ lightIn S z ∧ v ∉ lightIn S z), (degPlusOneIn Γ V'' z)⁻¹ * S.ρL z +
     2 * ∑ z ∈ P_small_top.filter (fun z => v ∈ lightIn S z ∧ u ∉ lightIn S z), (degPlusOneIn Γ V'' z)⁻¹ * S.ρL z`. -/
lemma waterfill_small_embed_exists {k : ℕ} {Γ : SimpleGraph (Fin k)} [DecidableRel Γ.Adj]
    {isBall : Fin k → Bool} {c : Fin k → EuclideanSpace ℝ (Fin 3)} {r : Fin k → ℝ}
    (hadj : ∀ u v, Γ.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    {V'' : Finset (Fin k)} {μ : ProbMeasure k}
    (S : LightCapSetup Γ isBall c r V'' μ) :
    let P_small : Finset (Fin k) := ms3Small S
    let a : Fin k → ℝ := fun z => (degPlusOneIn Γ V'' z)⁻¹
    let P_small_top : Finset (Fin k) := ms3LightTop S P_small
    ∃ (g_small : Fin k → EuclideanSpace ℝ (Fin 4)) (w0 : Fin k → ℝ),
      (∀ u, 0 ≤ w0 u ∧ w0 u ≤ 1) ∧
      (∀ u ∈ V'', ‖g_small u‖ ≤ 1 ∧ ‖g_small u - S.f0 u‖ ≤ 1 / 4) ∧
      (∀ u ∈ P_small, u ∉ P_small_top → w0 u = 0) ∧
      (∀ u ∈ V'', ∀ v ∈ V'', Γ.Adj u v →
        ‖g_small u - g_small v‖ ≤
          w0 u * (2 * S.ρL u) + w0 v * (2 * S.ρL v) +
          2 * (∑ z ∈ P_small_top.filter (fun z => u ∈ lightIn S z ∧ v ∉ lightIn S z),
                a z * S.ρL z) +
          2 * (∑ z ∈ P_small_top.filter (fun z => v ∈ lightIn S z ∧ u ∉ lightIn S z),
                a z * S.ρL z)) := by
  classical
  intro P_small a P_small_top
  -- Sort `P_small_top` in nonincreasing order of `S.ρL`.
  obtain ⟨L, hL_nodup, hL_mem, hL_sorted⟩ := exists_list_noninc P_small_top S.ρL
  let M : ℕ := L.length
  let zAt : Fin M → Fin k := fun j => L.get j
  have hzAt_inj : Function.Injective zAt := by
    intro i j hij
    exact (List.Nodup.get_inj_iff hL_nodup).mp hij
  have hzAt_mem : ∀ j : Fin M, zAt j ∈ P_small_top := fun j => (hL_mem _).mp (List.get_mem L j)
  have hzAt_rho_mono : ∀ (i j : Fin M), i ≤ j → S.ρL (zAt j) ≤ S.ρL (zAt i) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_get.mp hL_sorted i j hlt
  have hsum_zAt : ∀ (f : Fin k → ℝ),
      ∑ j : Fin M, f (zAt j) = ∑ z ∈ P_small_top, f z := by
    intro f
    have himg : Finset.univ.image zAt = P_small_top := by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩; exact hzAt_mem j
      · intro hz
        obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((hL_mem z).mpr hz)
        exact ⟨j, hj⟩
    rw [← himg, Finset.sum_image (fun i _ j _ h => hzAt_inj h)]
  -- Cumulative water-filling weights.
  let inc : Fin k → ℕ → ℝ := fun u j =>
    if h : j < M then (if u ∈ lightIn S (zAt ⟨j, h⟩) then a (zAt ⟨j, h⟩) else 0) else 0
  let C : Fin k → ℕ → ℝ := fun u i => ∑ j ∈ Finset.range i, inc u j
  let F : Fin k → ℕ → ℝ := fun u i => min 1 (C u i)
  let wt : Fin k → Fin M → ℝ := fun u j => F u (j.val + 1) - F u j.val
  let w0 : Fin k → ℝ := fun u => 1 - F u M
  let g_small : Fin k → EuclideanSpace ℝ (Fin 4) := fun u =>
    w0 u • S.f0 u + ∑ j : Fin M, wt u j • S.aL (zAt j)
  have ha_nn : ∀ z, 0 ≤ a z := fun z => inv_nonneg.mpr (le_of_lt (degPlusOneIn_pos Γ V'' z))
  have hinc_nn : ∀ u j, 0 ≤ inc u j := fun u j => by
    dsimp only [inc]; split_ifs <;> [exact ha_nn _; exact le_rfl; exact le_rfl]
  have hC_nn : ∀ u i, 0 ≤ C u i := fun u i => Finset.sum_nonneg fun j _ => hinc_nn u j
  have hF_bounds : ∀ u i, 0 ≤ F u i ∧ F u i ≤ 1 := fun u i =>
    ⟨le_min zero_le_one (hC_nn u i), min_le_left _ _⟩
  have hF_step : ∀ u j, F u (j + 1) = min 1 (F u j + inc u j) := fun u j => by
    dsimp only [F, C]
    rw [Finset.sum_range_succ]
    rcases le_total 1 (∑ x ∈ Finset.range j, inc u x) with h1 | h1
    · rw [min_eq_left h1, min_eq_left (by linarith [hinc_nn u j]),
        min_eq_left (by linarith [hinc_nn u j])]
    · rw [min_eq_right h1]
  have hwt_nn : ∀ u (j : Fin M), 0 ≤ wt u j := fun u j => by
    dsimp only [wt, F, C]
    rw [Finset.sum_range_succ]
    have hle : min 1 (∑ x ∈ Finset.range j.val, inc u x) ≤
        min 1 ((∑ x ∈ Finset.range j.val, inc u x) + inc u j.val) :=
      min_le_min_left 1 (by linarith [hinc_nn u j.val])
    linarith
  have hwt_zero_of_not_mem : ∀ u (j : Fin M), u ∉ lightIn S (zAt j) → wt u j = 0 := fun u j hnot => by
    dsimp only [wt, F, C]
    rw [Finset.sum_range_succ]
    have h0 : inc u j.val = 0 := by simp [inc, j.isLt, hnot]
    rw [h0, add_zero, sub_self]
  have hsum_wt : ∀ u, ∑ j : Fin M, wt u j = F u M := fun u => by
    have h1 : ∑ j : Fin M, wt u j = ∑ j ∈ Finset.range M, (F u (j + 1) - F u j) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => F u (j + 1) - F u j) M]
    rw [h1, Finset.sum_range_sub (F u) M]
    have hF0 : F u 0 = 0 := by simp [F, C]
    rw [hF0, sub_zero]
  have hsum_weights_one : ∀ u, w0 u + ∑ j : Fin M, wt u j = 1 := fun u => by
    rw [hsum_wt u]; dsimp only [w0]; ring
  refine ⟨g_small, w0, ?_, ?_, ?_, ?_⟩
  · -- (1) `0 ≤ w0 u ≤ 1`
    intro u
    have h := hF_bounds u M
    dsimp only [w0]; constructor <;> linarith
  · -- (2) `‖g_small u‖ ≤ 1` and `‖g_small u - S.f0 u‖ ≤ 1 / 4`
    intro u _
    have hw0_nn : 0 ≤ w0 u := by linarith [(hF_bounds u M).2]
    constructor
    · calc ‖g_small u‖
          ≤ ‖w0 u • S.f0 u‖ + ‖∑ j : Fin M, wt u j • S.aL (zAt j)‖ := norm_add_le _ _
        _ ≤ ‖w0 u • S.f0 u‖ + ∑ j : Fin M, ‖wt u j • S.aL (zAt j)‖ :=
            add_le_add le_rfl (norm_sum_le _ _)
        _ = w0 u + ∑ j : Fin M, wt u j := by
            rw [norm_smul, Real.norm_of_nonneg hw0_nn, S.f0_norm u, mul_one]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_smul, Real.norm_of_nonneg (hwt_nn u j), S.aL_norm (zAt j), mul_one]
        _ = 1 := hsum_weights_one u
    · have hsub : g_small u - S.f0 u = ∑ j : Fin M, wt u j • (S.aL (zAt j) - S.f0 u) := by
        have h1 : S.f0 u = (w0 u + ∑ j : Fin M, wt u j) • S.f0 u := by
          rw [hsum_weights_one u, one_smul]
        calc g_small u - S.f0 u
            = (w0 u • S.f0 u + ∑ j : Fin M, wt u j • S.aL (zAt j)) -
                (w0 u • S.f0 u + ∑ j : Fin M, wt u j • S.f0 u) := by
              conv_lhs => rhs; rw [h1, add_smul, Finset.sum_smul]
          _ = (∑ j : Fin M, wt u j • S.aL (zAt j)) - ∑ j : Fin M, wt u j • S.f0 u := by abel
          _ = ∑ j : Fin M, wt u j • (S.aL (zAt j) - S.f0 u) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => (smul_sub _ _ _).symm
      rw [hsub]
      calc ‖∑ j : Fin M, wt u j • (S.aL (zAt j) - S.f0 u)‖
          ≤ ∑ j : Fin M, ‖wt u j • (S.aL (zAt j) - S.f0 u)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin M, wt u j * (1 / 4 : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_smul, Real.norm_of_nonneg (hwt_nn u j)]
            by_cases hmem : u ∈ lightIn S (zAt j)
            · have hlt : ‖S.f0 u - S.aL (zAt j)‖ < S.ρL (zAt j) :=
                (Finset.mem_filter.mp hmem).2.2.2
              have hrho : S.ρL (zAt j) ≤ 1 / 4 :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (hzAt_mem j)).1).2.2
              rw [norm_sub_rev]
              exact mul_le_mul_of_nonneg_left (le_trans (le_of_lt hlt) hrho) (hwt_nn u j)
            · rw [hwt_zero_of_not_mem u j hmem]; simp
        _ = (∑ j : Fin M, wt u j) * (1 / 4 : ℝ) := (Finset.sum_mul ..).symm
        _ = F u M * (1 / 4 : ℝ) := by rw [hsum_wt u]
        _ ≤ 1 * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right (hF_bounds u M).2 (by norm_num)
        _ = 1 / 4 := one_mul _
  · -- (3) `u ∈ P_small \ P_small_top → w0 u = 0`
    intro u hu_sm hu_ntop
    -- Pick a minimal element `u0 ∈ P_small \ P_small_top` with `u0 ⪯ u` by maximizing `S.ρL u0`!
    let BadAnc : Finset (Fin k) :=
      (P_small \ P_small_top).filter (fun w =>
        w = u ∨ ∃ (hw : w ∈ V'' ∧ isBall w = false) (hu : u ∈ V'' ∧ isBall u = false),
          S.ltCap ⟨w, hw⟩ ⟨u, hu⟩)
    have hBad_ne : BadAnc.Nonempty :=
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hu_sm, hu_ntop⟩, Or.inl rfl⟩⟩
    obtain ⟨u0, hu0_mem, hu0_max⟩ := BadAnc.exists_max_image S.ρL hBad_ne
    have hu0_sm : u0 ∈ P_small := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu0_mem).1).1
    have hu0_ntop : u0 ∉ P_small_top := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu0_mem).1).2
    have hu0_rel : u0 = u ∨ ∃ (hw : u0 ∈ V'' ∧ isBall u0 = false) (hu : u ∈ V'' ∧ isBall u = false),
        S.ltCap ⟨u0, hw⟩ ⟨u, hu⟩ := (Finset.mem_filter.mp hu0_mem).2
    have hu0_v : u0 ∈ V'' ∧ isBall u0 = false :=
      ⟨(Finset.mem_filter.mp hu0_sm).1, (Finset.mem_filter.mp hu0_sm).2.1⟩
    have hu_v : u ∈ V'' ∧ isBall u = false :=
      ⟨(Finset.mem_filter.mp hu_sm).1, (Finset.mem_filter.mp hu_sm).2.1⟩
    -- Ancestors of `u0` in `P_small` have total weight ≥ 1.
    let Anc0 : Finset (Fin k) :=
      P_small.filter (fun w =>
        ∃ (hw : w ∈ V'' ∧ isBall w = false) (hz : u0 ∈ V'' ∧ isBall u0 = false),
          S.ltCap ⟨w, hw⟩ ⟨u0, hz⟩)
    have hAnc0_ge1 : 1 ≤ ∑ w ∈ Anc0, a w := by
      by_contra hlt; push Not at hlt
      exact hu0_ntop (Finset.mem_filter.mpr ⟨hu0_sm, hlt⟩)
    -- Every `w ∈ Anc0` belongs to `P_small_top` (by maximality of `S.ρL u0`) AND has `u ∈ lightIn S w`.
    have hAnc0_sub : Anc0 ⊆ P_small_top.filter (fun w => u ∈ lightIn S w) := by
      intro w hw_anc
      obtain ⟨hw_sm, ⟨hw_v, hu0_v', hlt_wu0⟩⟩ := Finset.mem_filter.mp hw_anc
      have hlt_wu : S.ltCap ⟨w, hw_v⟩ ⟨u, hu_v⟩ := by
        rcases hu0_rel with rfl | ⟨_, _, hlt_u0u⟩
        · exact hlt_wu0
        · exact S.ltCap_trans ⟨w, hw_v⟩ ⟨u0, hu0_v⟩ ⟨u, hu_v⟩ hlt_wu0 hlt_u0u
      have hw_top : w ∈ P_small_top := by
        by_contra hw_ntop
        have hw_bad : w ∈ BadAnc := Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hw_sm, hw_ntop⟩, Or.inr ⟨hw_v, hu_v, hlt_wu⟩⟩
        have hle := hu0_max w hw_bad
        have hgt := S.ltCap_radius_lt ⟨w, hw_v⟩ ⟨u0, hu0_v'⟩ hlt_wu0
        linarith
      exact Finset.mem_filter.mpr ⟨hw_top, ltCap_mem_lightIn hadj S ⟨w, hw_v⟩ ⟨u, hu_v⟩ hlt_wu⟩
    have hCM_eq : C u M = ∑ w ∈ P_small_top.filter (fun w => u ∈ lightIn S w), a w := by
      dsimp only [C]
      rw [← Fin.sum_univ_eq_sum_range (inc u) M]
      have hrew : ∑ j : Fin M, inc u j.val =
          ∑ j : Fin M, (if u ∈ lightIn S (zAt j) then a (zAt j) else 0) :=
        Finset.sum_congr rfl fun j _ => by simp [inc, j.isLt]
      rw [hrew, hsum_zAt (fun z => if u ∈ lightIn S z then a z else 0), ← Finset.sum_filter]
    have hCM_ge1 : 1 ≤ C u M := by
      rw [hCM_eq]
      exact hAnc0_ge1.trans (Finset.sum_le_sum_of_subset_of_nonneg hAnc0_sub fun w _ _ => ha_nn w)
    dsimp only [w0, F]
    rw [min_eq_left hCM_ge1, sub_self]
  · -- (4) Edge Lipschitz bound via anchor `q0` + Lemma C1/C2 summation by parts
    intro u hu v hv huv
    obtain ⟨x0, hx0u, hx0v⟩ := ((hadj u v).mp huv).2
    let q0 : EuclideanSpace ℝ (Fin 4) := mobiusMap S.x (stereoProj x0)
    have hdist_u : ‖S.f0 u - q0‖ ≤ 2 * S.ρL u := by
      have h1 : ‖S.f0 u - S.aL u‖ ≤ S.ρL u := by
        rw [S.f0_eq u]
        have hp_mem : S.p u ∈ mixedObj (isBall u) (c u) (r u) := by
          cases hb : isBall u
          · simp only [mixedObj, Bool.false_eq_true, ↓reduceIte, Metric.mem_sphere]
            exact S.p_sphere u
          · simp only [mixedObj, ↓reduceIte, Metric.mem_closedBall]
            exact le_of_eq (S.p_sphere u)
        exact S.obj_subset_closedCap u (S.p u) hp_mem
      have h2 : ‖q0 - S.aL u‖ ≤ S.ρL u := S.obj_subset_closedCap u x0 hx0u
      calc ‖S.f0 u - q0‖ = ‖(S.f0 u - S.aL u) - (q0 - S.aL u)‖ := by congr 1; abel
        _ ≤ ‖S.f0 u - S.aL u‖ + ‖q0 - S.aL u‖ := norm_sub_le _ _
        _ ≤ 2 * S.ρL u := by linarith
    have hdist_v : ‖S.f0 v - q0‖ ≤ 2 * S.ρL v := by
      have h1 : ‖S.f0 v - S.aL v‖ ≤ S.ρL v := by
        rw [S.f0_eq v]
        have hp_mem : S.p v ∈ mixedObj (isBall v) (c v) (r v) := by
          cases hb : isBall v
          · simp only [mixedObj, Bool.false_eq_true, ↓reduceIte, Metric.mem_sphere]
            exact S.p_sphere v
          · simp only [mixedObj, ↓reduceIte, Metric.mem_closedBall]
            exact le_of_eq (S.p_sphere v)
        exact S.obj_subset_closedCap v (S.p v) hp_mem
      have h2 : ‖q0 - S.aL v‖ ≤ S.ρL v := S.obj_subset_closedCap v x0 hx0v
      calc ‖S.f0 v - q0‖ = ‖(S.f0 v - S.aL v) - (q0 - S.aL v)‖ := by congr 1; abel
        _ ≤ ‖S.f0 v - S.aL v‖ + ‖q0 - S.aL v‖ := norm_sub_le _ _
        _ ≤ 2 * S.ρL v := by linarith
    have hanchor : g_small u - g_small v =
        w0 u • (S.f0 u - q0) - w0 v • (S.f0 v - q0) +
          ∑ j : Fin M, (wt u j - wt v j) • (S.aL (zAt j) - q0) := by
      have hgu : g_small u - q0 =
          w0 u • (S.f0 u - q0) + ∑ j : Fin M, wt u j • (S.aL (zAt j) - q0) := by
        have hq : q0 = w0 u • q0 + ∑ j : Fin M, wt u j • q0 := by
          rw [← Finset.sum_smul, ← add_smul, hsum_weights_one u, one_smul]
        calc g_small u - q0
            = (w0 u • S.f0 u + ∑ j : Fin M, wt u j • S.aL (zAt j)) -
                (w0 u • q0 + ∑ j : Fin M, wt u j • q0) := by conv_lhs => rhs; rw [hq]
          _ = (w0 u • S.f0 u - w0 u • q0) +
                ((∑ j : Fin M, wt u j • S.aL (zAt j)) - ∑ j : Fin M, wt u j • q0) := by abel
          _ = w0 u • (S.f0 u - q0) + ∑ j : Fin M, wt u j • (S.aL (zAt j) - q0) := by
              rw [← smul_sub, ← Finset.sum_sub_distrib]
              congr 1; exact Finset.sum_congr rfl fun j _ => (smul_sub _ _ _).symm
      have hgv : g_small v - q0 =
          w0 v • (S.f0 v - q0) + ∑ j : Fin M, wt v j • (S.aL (zAt j) - q0) := by
        have hq : q0 = w0 v • q0 + ∑ j : Fin M, wt v j • q0 := by
          rw [← Finset.sum_smul, ← add_smul, hsum_weights_one v, one_smul]
        calc g_small v - q0
            = (w0 v • S.f0 v + ∑ j : Fin M, wt v j • S.aL (zAt j)) -
                (w0 v • q0 + ∑ j : Fin M, wt v j • q0) := by conv_lhs => rhs; rw [hq]
          _ = (w0 v • S.f0 v - w0 v • q0) +
                ((∑ j : Fin M, wt v j • S.aL (zAt j)) - ∑ j : Fin M, wt v j • q0) := by abel
          _ = w0 v • (S.f0 v - q0) + ∑ j : Fin M, wt v j • (S.aL (zAt j) - q0) := by
              rw [← smul_sub, ← Finset.sum_sub_distrib]
              congr 1; exact Finset.sum_congr rfl fun j _ => (smul_sub _ _ _).symm
      calc g_small u - g_small v = (g_small u - q0) - (g_small v - q0) := by abel
        _ = (w0 u • (S.f0 u - q0) - w0 v • (S.f0 v - q0)) +
              ((∑ j : Fin M, wt u j • (S.aL (zAt j) - q0)) -
                ∑ j : Fin M, wt v j • (S.aL (zAt j) - q0)) := by rw [hgu, hgv]; abel
        _ = w0 u • (S.f0 u - q0) - w0 v • (S.f0 v - q0) +
              ∑ j : Fin M, (wt u j - wt v j) • (S.aL (zAt j) - q0) := by
            rw [← Finset.sum_sub_distrib]
            congr 1; exact Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
    have hw0u_nn : 0 ≤ w0 u := by linarith [(hF_bounds u M).2]
    have hw0v_nn : 0 ≤ w0 v := by linarith [(hF_bounds v M).2]
    have hterm_wt : ∀ j : Fin M,
        ‖(wt u j - wt v j) • (S.aL (zAt j) - q0)‖ ≤ |wt u j - wt v j| * S.ρL (zAt j) := by
      intro j
      rw [norm_smul, Real.norm_eq_abs]
      by_cases hmem_u : u ∈ lightIn S (zAt j)
      · have hz_m := Finset.mem_filter.mp (Finset.mem_filter.mp (hzAt_mem j)).1
        have hu_m := Finset.mem_filter.mp hmem_u
        have hlt := (S.side_strict (zAt j) hz_m.1 hz_m.2.1 u hu hu_m.2.1 hu_m.2.2.1).1
          hu_m.2.2.2 x0 hx0u
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_left (le_of_lt hlt) (abs_nonneg _)
      · by_cases hmem_v : v ∈ lightIn S (zAt j)
        · have hz_m := Finset.mem_filter.mp (Finset.mem_filter.mp (hzAt_mem j)).1
          have hv_m := Finset.mem_filter.mp hmem_v
          have hlt := (S.side_strict (zAt j) hz_m.1 hz_m.2.1 v hv hv_m.2.1 hv_m.2.2.1).1
            hv_m.2.2.2 x0 hx0v
          rw [norm_sub_rev]
          exact mul_le_mul_of_nonneg_left (le_of_lt hlt) (abs_nonneg _)
        · rw [hwt_zero_of_not_mem u j hmem_u, hwt_zero_of_not_mem v j hmem_v, sub_self, abs_zero]
          simp
    -- Summation by parts via `waterfill_step_abs_le` and `sum_by_parts_noninc_le`.
    let D : ℕ → ℝ := fun i => |F u i - F v i|
    let ρNat : ℕ → ℝ := fun j => if h : j < M then S.ρL (zAt ⟨j, h⟩) else 0
    have hstep_sum : ∑ j : Fin M, |wt u j - wt v j| * S.ρL (zAt j) ≤
        ∑ j ∈ Finset.range M, (2 * |inc u j - inc v j| + (D j - D (j + 1))) * ρNat j := by
      have hrew_l : ∑ j : Fin M, |wt u j - wt v j| * S.ρL (zAt j) =
          ∑ j ∈ Finset.range M,
            (if h : j < M then |wt u ⟨j, h⟩ - wt v ⟨j, h⟩| * S.ρL (zAt ⟨j, h⟩) else 0) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
      rw [hrew_l]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjM : j < M := Finset.mem_range.mp hj
      simp only [hjM, ↓reduceDIte, ρNat]
      refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (S.ρL_pos _))
      dsimp only [wt, D]
      rw [hF_step u j, hF_step v j]
      exact waterfill_step_abs_le (hF_bounds u j).2 (hF_bounds v j).2 (hinc_nn u j) (hinc_nn v j)
    have hsbp : ∑ j ∈ Finset.range M, (D j - D (j + 1)) * ρNat j ≤ 0 := by
      refine sum_by_parts_noninc_le M D ρNat ?_ (fun _ => abs_nonneg _) ?_ ?_
      · simp [D, F, C]
      · intro j; dsimp only [ρNat]; split_ifs with h
        · exact le_of_lt (S.ρL_pos _)
        · exact le_rfl
      · intro j hj
        have hj1 : j < M := by omega
        simp only [ρNat, hj, hj1, ↓reduceDIte]
        exact hzAt_rho_mono ⟨j, hj1⟩ ⟨j + 1, hj⟩ (Fin.mk_le_mk.mpr (Nat.le_succ j))
    have hsplit_sbp :
        ∑ j ∈ Finset.range M, (2 * |inc u j - inc v j| + (D j - D (j + 1))) * ρNat j =
          2 * (∑ j : Fin M, |inc u j.val - inc v j.val| * S.ρL (zAt j)) +
            ∑ j ∈ Finset.range M, (D j - D (j + 1)) * ρNat j := by
      have h1 : ∑ j ∈ Finset.range M, (2 * |inc u j - inc v j| + (D j - D (j + 1))) * ρNat j =
          (∑ j ∈ Finset.range M, 2 * (|inc u j - inc v j| * ρNat j)) +
            ∑ j ∈ Finset.range M, (D j - D (j + 1)) * ρNat j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, ← Finset.mul_sum]
      congr 2
      rw [← Fin.sum_univ_eq_sum_range (fun j => |inc u j - inc v j| * ρNat j) M]
      refine Finset.sum_congr rfl fun j _ => by simp [ρNat, j.isLt]
    have hdiff_sum :
        ∑ j : Fin M, |inc u j.val - inc v j.val| * S.ρL (zAt j) =
          (∑ z ∈ P_small_top.filter (fun z => u ∈ lightIn S z ∧ v ∉ lightIn S z), a z * S.ρL z) +
          (∑ z ∈ P_small_top.filter (fun z => v ∈ lightIn S z ∧ u ∉ lightIn S z), a z * S.ρL z) := by
      have hpw : ∀ j : Fin M, |inc u j.val - inc v j.val| * S.ρL (zAt j) =
          (if u ∈ lightIn S (zAt j) ∧ v ∉ lightIn S (zAt j) then a (zAt j) * S.ρL (zAt j) else 0) +
          (if v ∈ lightIn S (zAt j) ∧ u ∉ lightIn S (zAt j) then a (zAt j) * S.ρL (zAt j) else 0) := by
        intro j
        by_cases h1 : u ∈ lightIn S (zAt j) <;> by_cases h2 : v ∈ lightIn S (zAt j) <;>
          simp [inc, j.isLt, h1, h2, abs_of_nonneg (ha_nn _)]
      rw [Finset.sum_congr rfl (fun j _ => hpw j), Finset.sum_add_distrib,
        hsum_zAt (fun z => if u ∈ lightIn S z ∧ v ∉ lightIn S z then a z * S.ρL z else 0),
        hsum_zAt (fun z => if v ∈ lightIn S z ∧ u ∉ lightIn S z then a z * S.ρL z else 0),
        ← Finset.sum_filter, ← Finset.sum_filter]
    have hnorm_sum : ‖∑ j : Fin M, (wt u j - wt v j) • (S.aL (zAt j) - q0)‖ ≤
        2 * (∑ z ∈ P_small_top.filter (fun z => u ∈ lightIn S z ∧ v ∉ lightIn S z), a z * S.ρL z) +
        2 * (∑ z ∈ P_small_top.filter (fun z => v ∈ lightIn S z ∧ u ∉ lightIn S z), a z * S.ρL z) := by
      calc ‖∑ j : Fin M, (wt u j - wt v j) • (S.aL (zAt j) - q0)‖
          ≤ ∑ j : Fin M, ‖(wt u j - wt v j) • (S.aL (zAt j) - q0)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin M, |wt u j - wt v j| * S.ρL (zAt j) := Finset.sum_le_sum fun j _ => hterm_wt j
        _ ≤ 2 * (∑ j : Fin M, |inc u j.val - inc v j.val| * S.ρL (zAt j)) +
              ∑ j ∈ Finset.range M, (D j - D (j + 1)) * ρNat j := by
            rw [← hsplit_sbp]; exact hstep_sum
        _ ≤ 2 * (∑ j : Fin M, |inc u j.val - inc v j.val| * S.ρL (zAt j)) := by linarith
        _ = 2 * (∑ z ∈ P_small_top.filter (fun z => u ∈ lightIn S z ∧ v ∉ lightIn S z), a z * S.ρL z) +
            2 * (∑ z ∈ P_small_top.filter (fun z => v ∈ lightIn S z ∧ u ∉ lightIn S z), a z * S.ρL z) := by
            rw [hdiff_sum]; ring
    calc ‖g_small u - g_small v‖
        = ‖(w0 u • (S.f0 u - q0) - w0 v • (S.f0 v - q0)) +
            ∑ j : Fin M, (wt u j - wt v j) • (S.aL (zAt j) - q0)‖ := by rw [hanchor]
      _ ≤ ‖w0 u • (S.f0 u - q0) - w0 v • (S.f0 v - q0)‖ +
            ‖∑ j : Fin M, (wt u j - wt v j) • (S.aL (zAt j) - q0)‖ := norm_add_le _ _
      _ ≤ (‖w0 u • (S.f0 u - q0)‖ + ‖w0 v • (S.f0 v - q0)‖) +
            ‖∑ j : Fin M, (wt u j - wt v j) • (S.aL (zAt j) - q0)‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (w0 u * (2 * S.ρL u) + w0 v * (2 * S.ρL v)) +
            (2 * (∑ z ∈ P_small_top.filter (fun z => u ∈ lightIn S z ∧ v ∉ lightIn S z),
                  a z * S.ρL z) +
             2 * (∑ z ∈ P_small_top.filter (fun z => v ∈ lightIn S z ∧ u ∉ lightIn S z),
                  a z * S.ρL z)) := by
          refine add_le_add (add_le_add ?_ ?_) hnorm_sum
          · rw [norm_smul, Real.norm_of_nonneg hw0u_nn]
            exact mul_le_mul_of_nonneg_left hdist_u hw0u_nn
          · rw [norm_smul, Real.norm_of_nonneg hw0v_nn]
            exact mul_le_mul_of_nonneg_left hdist_v hw0v_nn
      _ = w0 u * (2 * S.ρL u) + w0 v * (2 * S.ρL v) +
          2 * (∑ z ∈ P_small_top.filter (fun z => u ∈ lightIn S z ∧ v ∉ lightIn S z),
                a z * S.ρL z) +
          2 * (∑ z ∈ P_small_top.filter (fun z => v ∈ lightIn S z ∧ u ∉ lightIn S z),
                a z * S.ρL z) := by ring

end LemmaC

/-! ## Section 5 (Lemma D): Elementary Half-Space `δ`-Packing in `ℝ⁴` (Radon + Sauer–Shelah) -/

section LemmaD

/-- **Radon's Theorem in `ℝ⁴` for open half-spaces**: for any 6 points `pts : Fin 6 → ℝ⁴`,
there exist disjoint `P, N : Finset (Fin 6)` such that no open half-space `{x | ⟨x, a⟩ < t}`
contains `P` while avoiding `N`. -/
lemma radon_openHalfSpace_fin6 (pts : Fin 6 → EuclideanSpace ℝ (Fin 4)) :
    ∃ (P N : Finset (Fin 6)), Disjoint P N ∧
      ∀ (a : EuclideanSpace ℝ (Fin 4)) (t : ℝ),
        ¬ ((∀ i ∈ P, inner ℝ (pts i) a < t) ∧ (∀ i ∈ N, t ≤ inner ℝ (pts i) a)) := by
  classical
  let v : Fin 6 → (Fin 5 → ℝ) := fun i j =>
    if h : j.val < 4 then (pts i).ofLp ⟨j.val, h⟩ else 1
  have hnot_li : ¬ LinearIndependent ℝ v := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Module.finrank_fin_fun, Fintype.card_fin] at hle
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_li
  obtain ⟨c, hsum0, i0, hi0⟩ := hnot_li
  let P : Finset (Fin 6) := Finset.univ.filter (fun i => 0 < c i)
  let N : Finset (Fin 6) := Finset.univ.filter (fun i => c i < 0)
  have hdisj : Disjoint P N := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
  have hcoord : ∀ j : Fin 5, ∑ i : Fin 6, c i * v i j = 0 := fun j => by
    have h := congrFun hsum0 j
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  have hsum_c : ∑ i : Fin 6, c i = 0 := by
    have h4 := hcoord ⟨4, by decide⟩
    simpa [v] using h4
  have hPN_sum : ∑ i ∈ P, c i = ∑ i ∈ N, (- c i) := by
    have hsplit : ∑ i : Fin 6, c i = (∑ i ∈ P, c i) + ∑ i ∈ N, c i := by
      have hsub : P ∪ N ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_union hdisj]
      symm
      refine Finset.sum_subset hsub fun i _ hi => ?_
      simp only [Finset.mem_union, P, N, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
      linarith
    rw [Finset.sum_neg_distrib]
    linarith
  have hS_pos : 0 < ∑ i ∈ P, c i := by
    rcases lt_or_gt_of_ne hi0 with hneg | hpos
    · rw [hPN_sum]
      exact Finset.sum_pos' (fun i hi => by linarith [(Finset.mem_filter.mp hi).2])
        ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩, by linarith⟩
    · exact Finset.sum_pos' (fun i hi => le_of_lt (Finset.mem_filter.mp hi).2)
        ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩, hpos⟩
  have hPN_vec : ∑ i ∈ P, c i • pts i = ∑ i ∈ N, (- c i) • pts i := by
    ext j
    have hL : (∑ i ∈ P, c i • pts i).ofLp j = ∑ i ∈ P, c i * (pts i).ofLp j := by
      have h := map_sum (EuclideanSpace.proj j) (fun i : Fin 6 => c i • pts i) P
      simpa [EuclideanSpace.proj, smul_eq_mul] using h
    have hR : (∑ i ∈ N, (- c i) • pts i).ofLp j = ∑ i ∈ N, (- c i) * (pts i).ofLp j := by
      have h := map_sum (EuclideanSpace.proj j) (fun i : Fin 6 => (- c i) • pts i) N
      simpa [EuclideanSpace.proj, smul_eq_mul] using h
    rw [hL, hR]
    simp only [neg_mul, Finset.sum_neg_distrib]
    have hj := hcoord ⟨j.val, by omega⟩
    have hj' : ∑ i : Fin 6, c i * (pts i).ofLp j = 0 := by
      simpa [v, j.isLt] using hj
    have hsplit : ∑ i : Fin 6, c i * (pts i).ofLp j =
        (∑ i ∈ P, c i * (pts i).ofLp j) + ∑ i ∈ N, c i * (pts i).ofLp j := by
      rw [← Finset.sum_union hdisj]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      simp only [Finset.mem_union, P, N, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
      have hci : c i = 0 := by linarith
      simp [hci]
    linarith
  refine ⟨P, N, hdisj, fun a t ⟨hP_lt, hN_ge⟩ => ?_⟩
  have hP_ne : P.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hS_pos
    exact lt_irrefl 0 hS_pos
  have hlt : ∑ i ∈ P, c i * inner ℝ (pts i) a < (∑ i ∈ P, c i) * t := by
    rw [Finset.sum_mul]
    exact Finset.sum_lt_sum_of_nonempty hP_ne fun i hi =>
      mul_lt_mul_of_pos_left (hP_lt i hi) (Finset.mem_filter.mp hi).2
  have hge : (∑ i ∈ N, (- c i)) * t ≤ ∑ i ∈ N, (- c i) * inner ℝ (pts i) a := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hN_ge i hi) (by linarith [(Finset.mem_filter.mp hi).2])
  have heq : ∑ i ∈ P, c i * inner ℝ (pts i) a = ∑ i ∈ N, (- c i) * inner ℝ (pts i) a := by
    have h1 : ∑ i ∈ P, c i * inner ℝ (pts i) a = inner ℝ (∑ i ∈ P, c i • pts i) a := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ => (real_inner_smul_left _ _ _).symm
    have h2 : ∑ i ∈ N, (- c i) * inner ℝ (pts i) a = inner ℝ (∑ i ∈ N, (- c i) • pts i) a := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ => (real_inner_smul_left _ _ _).symm
    rw [h1, h2, hPN_vec]
  rw [hPN_sum] at hlt
  linarith

/-- Sauer–Shelah trace bound for open half-spaces in `ℝ⁴`: any family `𝒜` of open half-space
traces on `m` points in `ℝ⁴` has `𝒜.card ≤ (m + 1) ^ 5`. -/
lemma openHalfSpace_trace_card_le {m : ℕ} (pts : Fin m → EuclideanSpace ℝ (Fin 4))
    (𝒜 : Finset (Finset (Fin m)))
    (h𝒜 : ∀ S ∈ 𝒜, ∃ (a : EuclideanSpace ℝ (Fin 4)) (t : ℝ),
      S = Finset.univ.filter (fun i : Fin m => inner ℝ (pts i) a < t)) :
    𝒜.card ≤ (m + 1) ^ 5 := by
  classical
  have hvc : 𝒜.vcDim ≤ 5 := by
    unfold Finset.vcDim
    refine Finset.sup_le fun s hs => ?_
    have hshat : 𝒜.Shatters s := Finset.mem_shatterer.mp hs
    by_contra hgt; push Not at hgt
    obtain ⟨s6, hs6_sub, hs6_card⟩ := Finset.exists_subset_card_eq (show 6 ≤ s.card by omega)
    let e : Fin 6 ≃ s6 := (Fintype.equivFinOfCardEq (by simpa using hs6_card)).symm
    let emb : Fin 6 → Fin m := fun i => (e i).1
    have hemb_inj : Function.Injective emb := fun i j h => e.injective (Subtype.ext h)
    have hemb_mem : ∀ i : Fin 6, emb i ∈ s := fun i => hs6_sub (e i).2
    obtain ⟨P, N, hdisj, hno⟩ := radon_openHalfSpace_fin6 (fun i => pts (emb i))
    have hP_sub : P.image emb ⊆ s := fun x hx => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hemb_mem i
    obtain ⟨u, hu_mem, hsu⟩ := hshat hP_sub
    obtain ⟨a, t, rfl⟩ := h𝒜 u hu_mem
    refine hno a t ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hmem : emb i ∈ s ∩ Finset.univ.filter (fun j : Fin m => inner ℝ (pts j) a < t) := by
        rw [hsu]; exact Finset.mem_image_of_mem emb hi
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp hmem).2).2
    · by_contra hlt; push Not at hlt
      have hmem : emb i ∈ s ∩ Finset.univ.filter (fun j : Fin m => inner ℝ (pts j) a < t) :=
        Finset.mem_inter.mpr ⟨hemb_mem i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      rw [hsu] at hmem
      obtain ⟨j, hjP, heq⟩ := Finset.mem_image.mp hmem
      have hij : j = i := hemb_inj heq
      subst hij
      exact Finset.disjoint_left.mp hdisj hjP hi
  have hss := (Finset.card_le_card_shatterer 𝒜).trans (Finset.card_shatterer_le_sum_vcDim (𝒜 := 𝒜))
  rw [Fintype.card_fin] at hss
  have hsum_le : ∑ j ∈ Finset.Iic 𝒜.vcDim, m.choose j ≤ ∑ j ∈ Finset.Iic 5, m.choose j :=
    Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hvc)
  have hchoose_le : ∀ j : ℕ, m.choose j ≤ m ^ j := fun j => by
    have h1 : m.descFactorial j = j.factorial * m.choose j :=
      Nat.descFactorial_eq_factorial_mul_choose m j
    have h2 : m.choose j ≤ j.factorial * m.choose j :=
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)
    exact (h2.trans_eq h1.symm).trans (Nat.descFactorial_le_pow m j)
  have hpoly : ∑ j ∈ Finset.Iic 5, m.choose j ≤ (m + 1) ^ 5 := by
    have hIic : Finset.Iic 5 = {0, 1, 2, 3, 4, 5} := by decide
    rw [hIic]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    have c0 := hchoose_le 0
    have c1 := hchoose_le 1
    have c2 := hchoose_le 2
    have c3 := hchoose_le 3
    have c4 := hchoose_le 4
    have c5 := hchoose_le 5
    have hexp : (m + 1) ^ 5 = m ^ 5 + 5 * m ^ 4 + 10 * m ^ 3 + 10 * m ^ 2 + 5 * m + 1 := by ring
    simp only [pow_zero, pow_one] at c0 c1
    omega
  exact (hss.trans hsum_le).trans hpoly

/-- Sample size for Lemma D half-space `δ`-packing. -/
noncomputable def halfSpacePackSample (δ : ℝ) : ℕ :=
  Nat.ceil ((20 / δ) * Real.log (200 / δ)) + 1

/-- Packing number upper bound `K_0(δ) = (m(δ) + 1)^5` for Lemma D. -/
noncomputable def halfSpacePackBound (δ : ℝ) : ℕ :=
  (halfSpacePackSample δ + 1) ^ 5

lemma halfSpacePackBound_pos (δ : ℝ) : 0 < halfSpacePackBound δ := by
  unfold halfSpacePackBound; positivity

/-- **Lemma D (Elementary Half-Space `δ`-Packing in `ℝ⁴`)**:
for any `0 < δ ≤ 1`, probability measure `μ : ProbMeasure k`, points `pts : Fin k → ℝ⁴`, and
open half-space family `H : Fin K → Finset (Fin k)` that is pairwise `δ`-separated
(`i ≠ j → δ < μ.measure (symmDiff (H i) (H j))`), we have `K ≤ halfSpacePackBound δ`. -/
lemma openHalfSpace_delta_packing_le {k K : ℕ} (μ : ProbMeasure k)
    (pts : Fin k → EuclideanSpace ℝ (Fin 4))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (a : Fin K → EuclideanSpace ℝ (Fin 4)) (t : Fin K → ℝ)
    (hsep : ∀ i j : Fin K, i ≠ j →
      δ < μ.measure (symmDiff
        (Finset.univ.filter (fun u : Fin k => inner ℝ (pts u) (a i) < t i))
        (Finset.univ.filter (fun u : Fin k => inner ℝ (pts u) (a j) < t j)))) :
    K ≤ halfSpacePackBound δ := by
  classical
  let H : Fin K → Finset (Fin k) := fun i =>
    Finset.univ.filter (fun u : Fin k => inner ℝ (pts u) (a i) < t i)
  set m : ℕ := halfSpacePackSample δ
  set K0 : ℕ := halfSpacePackBound δ
  by_contra hgt; push Not at hgt
  let N : ℕ := K0 + 1
  have hNK : N ≤ K := hgt
  let idx : Fin N → Fin K := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hNK⟩
  have hidx_inj : Function.Injective idx := fun i j h => by
    have hv : (idx i).val = (idx j).val := congrArg Fin.val h
    exact Fin.ext hv
  -- Product probability space `Fin m → Fin k` with weight `W f = ∏ r, μ (f r)`.
  let W : (Fin m → Fin k) → ℝ := fun f => ∏ r : Fin m, μ (f r)
  have hW_nn : ∀ f, 0 ≤ W f := fun f => Finset.prod_nonneg fun r _ => le_of_lt (μ.pos (f r))
  have hW_sum : ∑ f : Fin m → Fin k, W f = 1 := by
    have h := (Fintype.prod_sum (fun (_ : Fin m) (u : Fin k) => μ u)).symm
    simpa [W, μ.sum_eq_one] using h
  -- For any `i ≠ j`, the event `Bad i j` where `f` fails to separate `H (idx i)` and `H (idx j)`
  -- has weight `(1 - μ(H i Δ H j))^m ≤ exp (- δ * m)`.
  let Bad : Fin N → Fin N → Finset (Fin m → Fin k) := fun i j =>
    Finset.univ.filter (fun f : Fin m → Fin k => ∀ r : Fin m, f r ∈ H (idx i) ↔ f r ∈ H (idx j))
  have hBad_wt : ∀ i j : Fin N, i ≠ j →
      ∑ f ∈ Bad i j, W f ≤ Real.exp (- (δ * (m : ℝ))) := by
    intro i j hij
    let GoodSet : Finset (Fin k) := (symmDiff (H (idx i)) (H (idx j)))ᶜ
    have hBad_eq : ∑ f ∈ Bad i j, W f = (μ.measure GoodSet) ^ m := by
      have hfactor : (μ.measure GoodSet) ^ m =
          ∏ _r : Fin m, ∑ u : Fin k, (if u ∈ GoodSet then μ u else 0) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1; unfold ProbMeasure.measure
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hfactor, Fintype.prod_sum]
      trans ∑ f : Fin m → Fin k, (if f ∈ Bad i j then W f else 0)
      · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      · refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hf : f ∈ Bad i j
        · rw [if_pos hf]
          refine Finset.prod_congr rfl fun r _ => ?_
          have hmem : f r ∈ GoodSet := by
            have hr := (Finset.mem_filter.mp hf).2 r
            simp only [GoodSet, Finset.mem_compl, Finset.mem_symmDiff]
            tauto
          rw [if_pos hmem]
        · rw [if_neg hf]
          simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hf
          obtain ⟨r0, hr0⟩ := hf
          have hnot : f r0 ∉ GoodSet := by
            simp only [GoodSet, Finset.mem_compl, Finset.mem_symmDiff, not_not]
            tauto
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ r0) (if_neg hnot)
    rw [hBad_eq]
    have hdiff_lt : δ < μ.measure (symmDiff (H (idx i)) (H (idx j))) :=
      hsep (idx i) (idx j) (fun h => hij (hidx_inj h))
    have hcomp_le : μ.measure GoodSet ≤ 1 - δ := by
      have htot : μ.measure (symmDiff (H (idx i)) (H (idx j))) + μ.measure GoodSet = 1 := by
        unfold ProbMeasure.measure; dsimp only [GoodSet]
        rw [Finset.sum_add_sum_compl, μ.sum_eq_one]
      linarith
    have hcomp_nn : 0 ≤ μ.measure GoodSet := μ.measure_nonneg GoodSet
    have hexp1 : 1 - δ ≤ Real.exp (-δ) := by
      have := Real.add_one_le_exp (-δ); linarith
    calc (μ.measure GoodSet) ^ m
        ≤ (Real.exp (-δ)) ^ m := pow_le_pow_left₀ hcomp_nn (hcomp_le.trans hexp1) m
      _ = Real.exp (- (δ * (m : ℝ))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  -- Key numerical inequality: `N^2 * exp (- δ * m) < 1`.
  have hN2_lt : ((N : ℝ) ^ 2) * Real.exp (- (δ * (m : ℝ))) < 1 := by
    have hm_ge : (20 / δ) * Real.log (200 / δ) ≤ (m : ℝ) := by
      have h1 : (20 / δ) * Real.log (200 / δ) ≤ (Nat.ceil ((20 / δ) * Real.log (200 / δ)) : ℝ) :=
        Nat.le_ceil _
      dsimp only [m, halfSpacePackSample]; push_cast; linarith
    have hc_pos : 0 < 20 / δ := div_pos (by norm_num) hδ0
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlog_m1 : Real.log ((m : ℝ) + 1) ≤
        ((m : ℝ) + 1) / (20 / δ) - 1 + Real.log (20 / δ) := by
      have hmul : (m : ℝ) + 1 = (((m : ℝ) + 1) / (20 / δ)) * (20 / δ) := by
        field_simp [ne_of_gt hc_pos]
      conv_lhs => rw [hmul]
      rw [Real.log_mul (ne_of_gt (div_pos hm1_pos hc_pos)) (ne_of_gt hc_pos)]
      linarith [Real.log_le_sub_one_of_pos (div_pos hm1_pos hc_pos)]
    have hdiv_eq : ((m : ℝ) + 1) / (20 / δ) = (δ * (m : ℝ) + δ) / 20 := by
      field_simp [ne_of_gt hδ0]
    have hlog_cmp : Real.log (20 / δ) ≤ Real.log (200 / δ) :=
      Real.log_le_log hc_pos (div_le_div_of_nonneg_right (by norm_num) (le_of_lt hδ0))
    have h10log : 10 * Real.log (200 / δ) ≤ (1 / 2 : ℝ) * (δ * (m : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hm_ge (le_of_lt hδ0)
      have hlhs : δ * ((20 / δ) * Real.log (200 / δ)) = 20 * Real.log (200 / δ) := by
        field_simp [ne_of_gt hδ0]
      linarith
    have hlog4 : Real.log 4 < 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      have hlt2 := Real.log_two_lt_d9
      norm_num at hlt2 ⊢; linarith
    have hlog_lt : Real.log 4 + 10 * Real.log ((m : ℝ) + 1) < δ * (m : ℝ) := by
      rw [hdiv_eq] at hlog_m1
      linarith
    have hexp_lt : 4 * ((m : ℝ) + 1) ^ 10 < Real.exp (δ * (m : ℝ)) := by
      have h1 : 4 * ((m : ℝ) + 1) ^ 10 = Real.exp (Real.log 4 + 10 * Real.log ((m : ℝ) + 1)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num),
          show (10 : ℝ) * Real.log ((m : ℝ) + 1) = ((10 : ℕ) : ℝ) * Real.log ((m : ℝ) + 1) by norm_num,
          Real.exp_nat_mul, Real.exp_log hm1_pos]
      rw [h1]
      exact Real.exp_lt_exp.mpr hlog_lt
    have hN2_le : (N : ℝ) ^ 2 ≤ 4 * ((m : ℝ) + 1) ^ 10 := by
      have hK0_ge1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 5 :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
      have hN_cast : (N : ℝ) = ((m : ℝ) + 1) ^ 5 + 1 := by
        dsimp only [N, K0, halfSpacePackBound]; push_cast; rfl
      rw [hN_cast]
      have hN_le : ((m : ℝ) + 1) ^ 5 + 1 ≤ 2 * ((m : ℝ) + 1) ^ 5 := by linarith
      calc (((m : ℝ) + 1) ^ 5 + 1) ^ 2
          ≤ (2 * ((m : ℝ) + 1) ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) hN_le 2
        _ = 4 * ((m : ℝ) + 1) ^ 10 := by ring
    have hlt_exp : (N : ℝ) ^ 2 < Real.exp (δ * (m : ℝ)) := lt_of_le_of_lt hN2_le hexp_lt
    rw [Real.exp_neg]
    calc (N : ℝ) ^ 2 * (Real.exp (δ * (m : ℝ)))⁻¹
        < Real.exp (δ * (m : ℝ)) * (Real.exp (δ * (m : ℝ)))⁻¹ :=
          mul_lt_mul_of_pos_right hlt_exp (inv_pos.mpr (Real.exp_pos _))
      _ = 1 := mul_inv_cancel₀ (ne_of_gt (Real.exp_pos _))
  -- Union bound over all pairs `(i, j)` with `i ≠ j` leaves a separating sample `f`.
  let AllBad : Finset (Fin m → Fin k) :=
    (Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2)).biUnion (fun p => Bad p.1 p.2)
  have hAllBad_lt : ∑ f ∈ AllBad, W f < 1 := by
    have h1 : ∑ f ∈ AllBad, W f ≤
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2), ∑ f ∈ Bad p.1 p.2, W f := by
      dsimp only [AllBad]
      refine Finset.induction_on (Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2))
        (by simp) fun p s hp ih => ?_
      rw [Finset.biUnion_insert, Finset.sum_insert hp]
      have hun := Finset.sum_union_inter (f := W) (s₁ := Bad p.1 p.2) (s₂ := s.biUnion (fun q => Bad q.1 q.2))
      have hint_nn : 0 ≤ ∑ f ∈ Bad p.1 p.2 ∩ s.biUnion (fun q => Bad q.1 q.2), W f :=
        Finset.sum_nonneg fun f _ => hW_nn f
      linarith
    have h2 : ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2), ∑ f ∈ Bad p.1 p.2, W f ≤
        ((Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2)).card : ℝ) *
          Real.exp (- (δ * (m : ℝ))) := by
      calc _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2),
                Real.exp (- (δ * (m : ℝ))) :=
              Finset.sum_le_sum fun p hp => hBad_wt p.1 p.2 (Finset.mem_filter.mp hp).2
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2)).card : ℝ) ≤
        (N : ℝ) ^ 2 := by
      have hc : (Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2)).card ≤
          (Finset.univ : Finset (Fin N × Fin N)).card := Finset.card_filter_le _ _
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
      have hcast : ((Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2)).card : ℝ) ≤
          ((N * N : ℕ) : ℝ) := Nat.cast_le.mpr hc
      simpa [sq] using hcast
    calc ∑ f ∈ AllBad, W f
        ≤ ((Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2)).card : ℝ) *
            Real.exp (- (δ * (m : ℝ))) := h1.trans h2
      _ ≤ (N : ℝ) ^ 2 * Real.exp (- (δ * (m : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_le (le_of_lt (Real.exp_pos _))
      _ < 1 := hN2_lt
  have hex_good : ∃ f : Fin m → Fin k, f ∉ AllBad := by
    by_contra hall; push Not at hall
    have hAll : AllBad = Finset.univ := Finset.eq_univ_of_forall hall
    rw [hAll, hW_sum] at hAllBad_lt
    exact lt_irrefl 1 hAllBad_lt
  obtain ⟨f, hf_good⟩ := hex_good
  -- Trace family on `pts ∘ f` has cardinality `N = K0 + 1`, contradicting `openHalfSpace_trace_card_le`!
  let trace : Fin N → Finset (Fin m) := fun i =>
    Finset.univ.filter (fun r : Fin m => inner ℝ (pts (f r)) (a (idx i)) < t (idx i))
  have htrace_inj : Function.Injective trace := by
    intro i j htr
    by_contra hij
    have hf_bad : f ∈ Bad i j := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩
      have hmem : r ∈ trace i ↔ r ∈ trace j := by rw [htr]
      simpa only [trace, H, Finset.mem_filter, Finset.mem_univ, true_and] using hmem
    exact hf_good (Finset.mem_biUnion.mpr
      ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, hf_bad⟩)
  let 𝒜 : Finset (Finset (Fin m)) := Finset.univ.image trace
  have h𝒜_card : 𝒜.card = N := by
    rw [Finset.card_image_of_injective _ htrace_inj, Finset.card_univ, Fintype.card_fin]
  have h𝒜_hs : ∀ S ∈ 𝒜, ∃ (a' : EuclideanSpace ℝ (Fin 4)) (t' : ℝ),
      S = Finset.univ.filter (fun r : Fin m => inner ℝ (pts (f r)) a' < t') := by
    intro S hS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
    exact ⟨a (idx i), t (idx i), rfl⟩
  have hle := openHalfSpace_trace_card_le (fun r => pts (f r)) 𝒜 h𝒜_hs
  rw [h𝒜_card] at hle
  dsimp only [N, K0, halfSpacePackBound, m] at hle
  omega

/-- **Lemma D2 (Pigeonhole `δ`-Bucket Lemma)**:
given `P_heavy ⊆ Fin k`, open half-spaces `H(z) = {u | ⟨pts u, a z⟩ < t z}`, weights `w(z) ≥ 0`
with `0 < ∑_{z ∈ P_heavy} w(z)`, there exists a center `z_* ∈ P_heavy` whose `δ`-bucket
`B_* = {z ∈ P_heavy | μ(H(z) Δ H(z_*)) ≤ δ}` satisfies
`∑_{z ∈ B_*} w(z) ≥ (∑_{z ∈ P_heavy} w(z)) / halfSpacePackBound δ`. -/
lemma openHalfSpace_heavy_bucket_exists {k : ℕ} (μ : ProbMeasure k)
    (pts : Fin k → EuclideanSpace ℝ (Fin 4))
    (P_heavy : Finset (Fin k))
    (a : Fin k → EuclideanSpace ℝ (Fin 4)) (t : Fin k → ℝ)
    {w : Fin k → ℝ} (hw : ∀ z ∈ P_heavy, 0 ≤ w z)
    (hsum_pos : 0 < ∑ z ∈ P_heavy, w z)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let H : Fin k → Finset (Fin k) := fun z =>
      Finset.univ.filter (fun u : Fin k => inner ℝ (pts u) (a z) < t z)
    ∃ zStar ∈ P_heavy,
      (∑ z ∈ P_heavy, w z) / (halfSpacePackBound δ : ℝ) ≤
        ∑ z ∈ P_heavy.filter (fun z => μ.measure (symmDiff (H z) (H zStar)) ≤ δ), w z := by
  classical
  intro H
  -- Pick a maximum-cardinality `δ`-separated subset `C ⊆ P_heavy`.
  let ValidNets : Finset (Finset (Fin k)) :=
    P_heavy.powerset.filter (fun C =>
      ∀ z1 ∈ C, ∀ z2 ∈ C, z1 ≠ z2 → δ < μ.measure (symmDiff (H z1) (H z2)))
  have hempty_valid : ∅ ∈ ValidNets :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun _ h => absurd h (Finset.notMem_empty _)⟩
  obtain ⟨C, hC_mem, hC_max⟩ := ValidNets.exists_max_image Finset.card ⟨∅, hempty_valid⟩
  have hC_sub : C ⊆ P_heavy := Finset.mem_powerset.mp (Finset.mem_filter.mp hC_mem).1
  have hC_sep : ∀ z1 ∈ C, ∀ z2 ∈ C, z1 ≠ z2 → δ < μ.measure (symmDiff (H z1) (H z2)) :=
    (Finset.mem_filter.mp hC_mem).2
  -- Bound `C.card ≤ halfSpacePackBound δ` by Lemma D.
  have hC_card : C.card ≤ halfSpacePackBound δ := by
    let eC : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
    exact openHalfSpace_delta_packing_le μ pts hδ0 hδ1
      (fun i => a (eC i).1) (fun i => t (eC i).1)
      (fun i j hij => hC_sep (eC i).1 (eC i).2 (eC j).1 (eC j).2 fun h => hij (eC.injective (Subtype.ext h)))
  -- Every `z ∈ P_heavy` lies within `δ` of some `c ∈ C` (by maximality of `C`).
  have hcover : ∀ z ∈ P_heavy, ∃ c ∈ C, μ.measure (symmDiff (H z) (H c)) ≤ δ := by
    intro z hz
    by_cases hzC : z ∈ C
    · exact ⟨z, hzC, by simp [ProbMeasure.measure, le_of_lt hδ0]⟩
    · by_contra hfar; push Not at hfar
      have hins_valid : insert z C ∈ ValidNets := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hz hC_sub), ?_⟩
        intro z1 hz1 z2 hz2 hne
        rcases Finset.mem_insert.mp hz1 with rfl | h1 <;>
          rcases Finset.mem_insert.mp hz2 with rfl | h2
        · exact absurd rfl hne
        · exact hfar z2 h2
        · rw [symmDiff_comm]; exact hfar z1 h1
        · exact hC_sep z1 h1 z2 h2 hne
      have hle := hC_max (insert z C) hins_valid
      rw [Finset.card_insert_of_notMem hzC] at hle
      omega
  -- Cover `P_heavy` by the buckets `{B(c) : c ∈ C}` and apply pigeonhole.
  let B : Fin k → Finset (Fin k) := fun c =>
    P_heavy.filter (fun z => μ.measure (symmDiff (H z) (H c)) ≤ δ)
  have hsub_union : P_heavy ⊆ C.biUnion B := fun z hz => by
    obtain ⟨c, hc, hdist⟩ := hcover z hz
    exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨hz, hdist⟩⟩
  have hsum_le : ∑ z ∈ P_heavy, w z ≤ ∑ c ∈ C, ∑ z ∈ B c, w z := by
    calc ∑ z ∈ P_heavy, w z
        ≤ ∑ z ∈ C.biUnion B, w z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun z hz _ => by
            obtain ⟨c, _, hzB⟩ := Finset.mem_biUnion.mp hz
            exact hw z (Finset.mem_filter.mp hzB).1
      _ ≤ ∑ c ∈ C, ∑ z ∈ B c, w z := by
          refine Finset.induction_on C (by simp) fun c s hc ih => ?_
          rw [Finset.biUnion_insert, Finset.sum_insert hc]
          have hun := Finset.sum_union_inter (f := w) (s₁ := B c) (s₂ := s.biUnion B)
          have hint_nn : 0 ≤ ∑ z ∈ B c ∩ s.biUnion B, w z :=
            Finset.sum_nonneg fun z hz => hw z (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).1
          linarith
  have hC_ne : C.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_le
    linarith
  obtain ⟨zStar, hzStar_C, hzStar_max⟩ := C.exists_max_image (fun c => ∑ z ∈ B c, w z) hC_ne
  refine ⟨zStar, hC_sub hzStar_C, ?_⟩
  have hbound_sum : ∑ c ∈ C, ∑ z ∈ B c, w z ≤ (C.card : ℝ) * ∑ z ∈ B zStar, w z := by
    calc ∑ c ∈ C, ∑ z ∈ B c, w z
        ≤ ∑ _c ∈ C, ∑ z ∈ B zStar, w z := Finset.sum_le_sum fun c hc => hzStar_max c hc
      _ = (C.card : ℝ) * ∑ z ∈ B zStar, w z := by rw [Finset.sum_const, nsmul_eq_mul]
  have hK_pos : (0 : ℝ) < (halfSpacePackBound δ : ℝ) := by exact_mod_cast halfSpacePackBound_pos δ
  have hB_nn : 0 ≤ ∑ z ∈ B zStar, w z :=
    Finset.sum_nonneg fun z hz => hw z (Finset.mem_filter.mp hz).1
  have hmul : ∑ z ∈ P_heavy, w z ≤ (halfSpacePackBound δ : ℝ) * ∑ z ∈ B zStar, w z :=
    (hsum_le.trans hbound_sum).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hC_card) hB_nn)
  exact (div_le_iff₀ hK_pos).mpr (by linarith)

end LemmaD

/-! ## Section 6: Four Exhaustive Cases & Main Structural Theorem
(`mixedBallSphere3_unconditional_gamma_exact_le`) -/

section MainStructural

/-- Absolute constants for the exact zero-`L` 3D mixed ball–sphere theorem. -/
private noncomputable def ms3Cbig : ℝ := (2 : ℝ) ^ (24 : ℕ)
private noncomputable def ms3c0 : ℝ := 1 / (20 * ms3Cbig)
private noncomputable def ms3eps1 : ℝ := ms3c0 / 16
private noncomputable def ms3Kpack : ℕ := halfSpacePackBound (ms3c0 / 16)

/-- Hereditary `γ_∞` constant for `d = 3` mixed ball–sphere subgraphs (explicit, positive,
dimension-free, nesting-free). -/
noncomputable def mixedSphere3ExactSubConst : ℝ :=
  10000 * (ms3Kpack : ℝ) ^ 2 / ms3c0 *
    (32 * ms3eps1 ^ (-(2 : ℝ) / 3) + 24 * ms3Cbig ^ ((2 : ℝ) / 3) + 2000000)

/-- Exact zero-`L` balanced `γ_{5/3}` constant for ALL 3D mixed ball–sphere & hollow-sphere
graphs (`mixedSphere3ExactConst = 2 * mixedSphere3ExactSubConst`). -/
noncomputable def mixedSphere3ExactConst : ℝ := 2 * mixedSphere3ExactSubConst

lemma ms3Cbig_pos : 0 < ms3Cbig := by unfold ms3Cbig; positivity
lemma ms3c0_pos : 0 < ms3c0 := by unfold ms3c0 ms3Cbig; positivity
lemma ms3c0_lt : ms3c0 < 1 / 1000 := by unfold ms3c0 ms3Cbig; norm_num
lemma ms3eps1_pos : 0 < ms3eps1 := by unfold ms3eps1; linarith [ms3c0_pos]
lemma ms3Kpack_ge1 : (1 : ℝ) ≤ (ms3Kpack : ℝ) := by
  exact_mod_cast halfSpacePackBound_pos (ms3c0 / 16)

lemma mixedSphere3ExactSubConst_pos : 0 < mixedSphere3ExactSubConst := by
  unfold mixedSphere3ExactSubConst
  have hc0 := ms3c0_pos
  have he1 := ms3eps1_pos
  have hCb := ms3Cbig_pos
  have hK := ms3Kpack_ge1
  positivity

lemma mixedSphere3ExactConst_pos : 0 < mixedSphere3ExactConst := by
  unfold mixedSphere3ExactConst; linarith [mixedSphere3ExactSubConst_pos]

/-- Helper: `NestLT` implies strict radius inequality `r u < r v` (for `1 ≤ d`). -/
private lemma ms3_nestLT_radius_lt {k : ℕ}
    {isBall : Fin k → Bool} {c : Fin k → EuclideanSpace ℝ (Fin 3)} {r : Fin k → ℝ}
    (hr : ∀ v, 0 < r v) {u v : Fin k} (h : NestLT isBall c r u v) :
    r u < r v := by
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single ⟨0, by decide⟩ (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  let xp : EuclideanSpace ℝ (Fin 3) := c u + r u • e
  let xm : EuclideanSpace ℝ (Fin 3) := c u - r u • e
  have hxp_mem : xp ∈ Metric.closedBall (c u) (r u) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : xp - c u = r u • e := by dsimp only [xp]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (hr u), he_norm, mul_one]
  have hxm_mem : xm ∈ Metric.closedBall (c u) (r u) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : xm - c u = -(r u • e) := by dsimp only [xm]; abel
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (hr u), he_norm, mul_one]
  have hxp_lt : dist xp (c v) < r v := Metric.mem_ball.mp (h.2 hxp_mem)
  have hxm_lt : dist xm (c v) < r v := Metric.mem_ball.mp (h.2 hxm_mem)
  have hdist_pm : dist xp xm = 2 * r u := by
    rw [dist_eq_norm]
    have hsub : xp - xm = (2 * r u) • e := by dsimp only [xp, xm]; rw [two_mul, add_smul]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hr u]), he_norm, mul_one]
  have htri : dist xp xm ≤ dist xp (c v) + dist (c v) xm := dist_triangle xp (c v) xm
  rw [dist_comm (c v) xm] at htri
  linarith

/-- Helper: every `mixedObj` with `r u > 0` is nonempty. -/
private lemma ms3_mixedObj_nonempty {k : ℕ}
    {isBall : Fin k → Bool} {c : Fin k → EuclideanSpace ℝ (Fin 3)} {r : Fin k → ℝ}
    (hr : ∀ v, 0 < r v) (u : Fin k) :
    (mixedObj (isBall u) (c u) (r u)).Nonempty := by
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single ⟨0, by decide⟩ (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  let z : EuclideanSpace ℝ (Fin 3) := c u + r u • e
  have hz : dist z (c u) = r u := by
    rw [dist_eq_norm]
    have hsub : z - c u = r u • e := by dsimp only [z]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (hr u), he_norm, mul_one]
  refine ⟨z, ?_⟩
  cases hb : isBall u
  · simp only [mixedObj, Bool.false_eq_true, ↓reduceIte]; exact Metric.mem_sphere.mpr hz
  · simp only [mixedObj, ↓reduceIte]; exact Metric.mem_closedBall.mpr (le_of_eq hz)

/-- Helper: for non-adjacent `u ≠ z` with `isBall z = false`, Euclidean interior agrees with
`NestLT isBall c r u z`, and Euclidean exterior agrees with `¬ NestLT isBall c r u z`. -/
private lemma ms3_euclid_side_iff {k : ℕ} {Γ : SimpleGraph (Fin k)}
    {isBall : Fin k → Bool} {c : Fin k → EuclideanSpace ℝ (Fin 3)} {r : Fin k → ℝ}
    (hr : ∀ v, 0 < r v)
    (hadj : ∀ u v, Γ.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    {u z : Fin k} (hz_sph : isBall z = false) (hne : u ≠ z) (hnadj : ¬ Γ.Adj u z) :
    ((∃ x ∈ mixedObj (isBall u) (c u) (r u), dist x (c z) < r z) ↔ NestLT isBall c r u z) ∧
    ((∃ x ∈ mixedObj (isBall u) (c u) (r u), r z < dist x (c z)) ↔ ¬ NestLT isBall c r u z) := by
  have h1 : (∃ x ∈ mixedObj (isBall u) (c u) (r u), dist x (c z) < r z) ↔
      NestLT isBall c r u z := by
    constructor
    · rintro ⟨x, hxu, hx_lt⟩
      by_contra hnot
      have hnot_rev : ¬ NestLT isBall c r z u := by
        intro hzu
        have hu_sph : isBall u = false := hzu.1
        have hxu_sph : dist x (c u) = r u :=
          Metric.mem_sphere.mp (by simpa [mixedObj, hu_sph] using hxu)
        have hx_in_cz : x ∈ Metric.closedBall (c z) (r z) :=
          Metric.mem_closedBall.mpr (le_of_lt hx_lt)
        have hx_in_bu : dist x (c u) < r u := Metric.mem_ball.mp (hzu.2 hx_in_cz)
        linarith
      have hinter := mixedObj_inter_of_incomp (by decide : 2 ≤ 3) hr
        (mixedObj_subset_closedBall _ _ _ hxu) (Metric.mem_closedBall.mpr (le_of_lt hx_lt))
        hnot hnot_rev
      exact hnadj ((hadj u z).mpr ⟨hne, hinter⟩)
    · intro hnest
      obtain ⟨x, hxu⟩ := ms3_mixedObj_nonempty hr u
      exact ⟨x, hxu, Metric.mem_ball.mp (hnest.2 (mixedObj_subset_closedBall _ _ _ hxu))⟩
  refine ⟨h1, ?_⟩
  constructor
  · rintro ⟨x, hxu, hx_gt⟩ hnest
    have hx_lt : dist x (c z) < r z :=
      Metric.mem_ball.mp (hnest.2 (mixedObj_subset_closedBall _ _ _ hxu))
    linarith
  · intro hnot
    obtain ⟨x, hxu⟩ := ms3_mixedObj_nonempty hr u
    refine ⟨x, hxu, ?_⟩
    rcases lt_trichotomy (dist x (c z)) (r z) with hlt | heq | hgt
    · exact absurd (h1.mp ⟨x, hxu, hlt⟩) hnot
    · exfalso
      have hxz : x ∈ mixedObj (isBall z) (c z) (r z) := by
        simp only [mixedObj, hz_sph, Bool.false_eq_true, ↓reduceIte]
        exact Metric.mem_sphere.mpr heq
      exact hnadj ((hadj u z).mpr ⟨hne, ⟨x, hxu, hxz⟩⟩)
    · exact hgt

/-- Helper: `NestLT isBall c r u z` implies `u ≠ z` and `¬ Γ.Adj u z`. -/
private lemma ms3_nestLT_ne_and_not_adj {k : ℕ} {Γ : SimpleGraph (Fin k)}
    {isBall : Fin k → Bool} {c : Fin k → EuclideanSpace ℝ (Fin 3)} {r : Fin k → ℝ}
    (hr : ∀ v, 0 < r v)
    (hadj : ∀ u v, Γ.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    {u z : Fin k} (h : NestLT isBall c r u z) :
    u ≠ z ∧ ¬ Γ.Adj u z := by
  refine ⟨fun heq => by subst heq; exact nestLT_irrefl (by decide) hr u h, fun huv => ?_⟩
  obtain ⟨x, hxu, hxz⟩ := ((hadj u z).mp huv).2
  have hx_lt : dist x (c z) < r z :=
    Metric.mem_ball.mp (h.2 (mixedObj_subset_closedBall _ _ _ hxu))
  have hx_eq : dist x (c z) = r z :=
    Metric.mem_sphere.mp (by simpa [mixedObj, h.1] using hxz)
  linarith

open Classical in
/-- Helper: for any subset `P ⊆ V''_sph` under a `LightCapSetup` in `d = 3`, its Lemma A top set
`P_top` has pointwise cap ply `≤ 4`, sharp cap packing `≤ 32768`, and full cap packing `≤ 4194304`. -/
private lemma ms3_lightCap_top_bounds {k : ℕ} {Γ : SimpleGraph (Fin k)} [DecidableRel Γ.Adj]
    {isBall : Fin k → Bool} {c : Fin k → EuclideanSpace ℝ (Fin 3)} {r : Fin k → ℝ}
    {V'' : Finset (Fin k)} {μ : ProbMeasure k}
    (S : LightCapSetup Γ isBall c r V'' μ)
    (P : Finset (Fin k)) (hP : ∀ z ∈ P, z ∈ V'' ∧ isBall z = false) :
    let a : Fin k → ℝ := fun z => (degPlusOneIn Γ V'' z)⁻¹
    let P_top : Finset (Fin k) := ms3LightTop S P
    (∀ (q : EuclideanSpace ℝ (Fin 4)), ‖q‖ = 1 →
      ∀ (Q : Finset (Fin k)), Q ⊆ P_top → (∀ z ∈ Q, ‖q - S.aL z‖ < S.ρL z) →
        ∑ z ∈ Q, a z ≤ 4) ∧
    (∑ z ∈ P_top, a z * (min (S.ρL z) 1) ^ 3 ≤ 32768) ∧
    (∑ z ∈ P_top, a z * (S.ρL z) ^ 3 ≤ 4194304) := by
  classical
  intro a P_top
  have hPtop_eq : P_top = P.filter (fun z =>
      ∑ w ∈ P.filter (fun w =>
        ∃ (hw : w ∈ V'' ∧ isBall w = false) (hz : z ∈ V'' ∧ isBall z = false),
          S.ltCap ⟨w, hw⟩ ⟨z, hz⟩), a w < 1) := by
    ext z; simp only [P_top, ms3LightTop, a, Finset.mem_filter]
  let ltRel : Fin k → Fin k → Prop := fun w z =>
    ∃ (hw : w ∈ V'' ∧ isBall w = false) (hz : z ∈ V'' ∧ isBall z = false),
      S.ltCap ⟨w, hw⟩ ⟨z, hz⟩
  have ha_nn : ∀ z, 0 ≤ a z := fun z => inv_nonneg.mpr (le_of_lt (degPlusOneIn_pos Γ V'' z))
  have hply : ∀ (q : EuclideanSpace ℝ (Fin 4)), ‖q‖ = 1 →
      ∀ (Q : Finset (Fin k)), Q ⊆ P_top → (∀ z ∈ Q, ‖q - S.aL z‖ < S.ρL z) →
        ∑ z ∈ Q, a z ≤ 4 := by
    intro q hq Q hQP hqQ
    have hQP' : Q ⊆ P.filter (fun z => ∑ w ∈ P.filter (fun w => ltRel w z), a w < 1) := by
      rwa [hPtop_eq] at hQP
    have hQ_P : Q ⊆ P := hQP'.trans (Finset.filter_subset _ _)
    have h4 := poset_ancestor_cutoff_ply_le ltRel Q (fun z _ => ha_nn z)
      (fun v _ ⟨hv1, hv2, hlt⟩ => S.ltCap_irrefl ⟨v, hv1⟩ hlt)
      zero_le_one
      (fun v hv => by
        have hv_top := (Finset.mem_filter.mp (hQP' hv)).2
        have hsub : Q.filter (fun z => ltRel z v) ⊆ P.filter (fun z => ltRel z v) :=
          Finset.filter_subset_filter _ hQ_P
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => ha_nn z).trans (le_of_lt hv_top))
      (fun v hv => by
        have hI_sub : Q.filter (fun u => ¬ ltRel u v ∧ ¬ ltRel v u) ⊆ closedNbhdIn Γ V'' v := by
          intro u hu
          obtain ⟨huQ, hnuv, hnvu⟩ := Finset.mem_filter.mp hu
          have hu_v := hP u (hQ_P huQ)
          have hv_v := hP v (hQ_P hv)
          simp only [closedNbhdIn, Finset.mem_filter]
          refine ⟨hu_v.1, ?_⟩
          by_cases heq : u = v
          · exact Or.inl heq
          · refine Or.inr (S.incomp_adj q hq ⟨u, hu_v⟩ ⟨v, hv_v⟩ (fun h => heq (congrArg Subtype.val h))
              (hqQ u huQ) (hqQ v hv)
              (fun h => hnuv ⟨hu_v, hv_v, h⟩) (fun h => hnvu ⟨hv_v, hu_v, h⟩))
        have hcard_le : ((Q.filter (fun u => ¬ ltRel u v ∧ ¬ ltRel v u)).card : ℝ) ≤
            degPlusOneIn Γ V'' v :=
          (Nat.cast_le.mpr (Finset.card_le_card hI_sub)).trans (card_closedNbhdIn_le Γ V'' v)
        have hI_pos : (0 : ℝ) < ((Q.filter (fun u => ¬ ltRel u v ∧ ¬ ltRel v u)).card : ℝ) := by
          have hv_mem : v ∈ Q.filter (fun u => ¬ ltRel u v ∧ ¬ ltRel v u) :=
            Finset.mem_filter.mpr ⟨hv, fun ⟨h1, _, hlt⟩ => S.ltCap_irrefl ⟨v, h1⟩ hlt,
              fun ⟨h1, _, hlt⟩ => S.ltCap_irrefl ⟨v, h1⟩ hlt⟩
          exact_mod_cast Finset.card_pos.mpr ⟨v, hv_mem⟩
        dsimp only [a]
        rw [one_div]
        exact inv_anti₀ hI_pos hcard_le)
    linarith
  -- Transfer `hply` to `Fin P_top.card` for `radialCone_weighted_cap_bound_sharp` / `_full`.
  let eP : Fin P_top.card ≃ P_top := (Fintype.equivFinOfCardEq (Fintype.card_coe P_top)).symm
  have hply_fin : ∀ q : EuclideanSpace ℝ (Fin 4), ‖q‖ = 1 →
      (∑ i ∈ Finset.univ.filter (fun i : Fin P_top.card => ‖q - S.aL (eP i).1‖ < S.ρL (eP i).1),
        a (eP i).1) ≤ 4 := by
    intro q hq
    let Q : Finset (Fin k) :=
      (Finset.univ.filter (fun i : Fin P_top.card => ‖q - S.aL (eP i).1‖ < S.ρL (eP i).1)).image
        (fun i => (eP i).1)
    have hinj : Function.Injective (fun i : Fin P_top.card => (eP i).1) :=
      fun i j h => eP.injective (Subtype.ext h)
    have hsum_eq : ∑ z ∈ Q, a z =
        ∑ i ∈ Finset.univ.filter (fun i : Fin P_top.card => ‖q - S.aL (eP i).1‖ < S.ρL (eP i).1),
          a (eP i).1 :=
      Finset.sum_image (fun i _ j _ h => hinj h)
    rw [← hsum_eq]
    refine hply q hq Q ?_ ?_
    · intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact (eP i).2
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hi).2
  have hsharp := radialCone_weighted_cap_bound_sharp (d := 3)
    (a := fun i : Fin P_top.card => S.aL (eP i).1) (fun i => S.aL_norm _)
    (ρ := fun i : Fin P_top.card => S.ρL (eP i).1) (fun i => S.ρL_pos _)
    (w := fun i : Fin P_top.card => a (eP i).1) (fun i => ha_nn _)
    (P := 4) (by norm_num) hply_fin
  have hfull := radialCone_weighted_cap_bound_full (d := 3)
    (a := fun i : Fin P_top.card => S.aL (eP i).1) (fun i => S.aL_norm _)
    (ρ := fun i : Fin P_top.card => S.ρL (eP i).1) (fun i => S.ρL_pos _)
    (fun i => le_of_lt (S.ρL_lt2 _))
    (w := fun i : Fin P_top.card => a (eP i).1) (fun i => ha_nn _)
    (P := 4) (by norm_num) hply_fin
  have hsum_sharp : ∑ z ∈ P_top, a z * (min (S.ρL z) 1) ^ 3 =
      ∑ i : Fin P_top.card, a (eP i).1 * (min (S.ρL (eP i).1) 1) ^ 3 := by
    rw [← Finset.sum_coe_sort P_top]
    exact (Fintype.sum_equiv eP _ _ fun _ => rfl).symm
  have hsum_full : ∑ z ∈ P_top, a z * (S.ρL z) ^ 3 =
      ∑ i : Fin P_top.card, a (eP i).1 * (S.ρL (eP i).1) ^ 3 := by
    rw [← Finset.sum_coe_sort P_top]
    exact (Fintype.sum_equiv eP _ _ fun _ => rfl).symm
  refine ⟨hply, ?_, ?_⟩
  · rw [hsum_sharp]; linarith [show (16 : ℝ) * (8 : ℝ) ^ (3 : ℕ) * 4 = 32768 by norm_num]
  · rw [hsum_full]; linarith [show (32 : ℝ) * (32 : ℝ) ^ (3 : ℕ) * 4 = 4194304 by norm_num]

open Classical in
/-- **Case 2 (Eliminating Balanced Spheres)**:
given `V' ⊆ Fin k` with `11 / 12 < μ(V')`, `∀ u, μ u < 1/3`, `∀ z ∈ V', μ(N_{V'}[z]) ≤ 1/24`,
and `∑_{V'ᶜ} w_sub ≤ 2 * ms3eps1^(-2/3) * n^(1/3)`, EITHER:
- Subcase 2B directly proves `γ_∞(Γ', μ, w_sub) ≤ mixedSphere3ExactSubConst * n^(1/3)`, OR
- Subcase 2A produces `V'' ⊆ V'` with `∑_{V''ᶜ} w_sub ≤ (2 * ms3eps1^(-2/3) + 32) * n^(1/3)`
  AND (`μ(V'') ≤ 11 / 12` ∨ `Nonempty (LightCapSetup Γ' isBall c r V'' μ)`). -/
private lemma ms3_case2_bal_elim {k n : ℕ} (hn : 4 ≤ n) (hkn : k ≤ n)
    {Γ' : SimpleGraph (Fin k)} [DecidableRel Γ'.Adj]
    {isBall : Fin k → Bool} {c : Fin k → EuclideanSpace ℝ (Fin 3)} {r : Fin k → ℝ}
    (hr : ∀ v, 0 < r v)
    (hadj : ∀ u v, Γ'.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    {μ : ProbMeasure k} (hμ_small : ∀ i : Fin k, μ i < 1 / 3)
    {w_sub : Fin k → ℝ} (hw_sub : ∀ i, 0 < w_sub i)
    (hw_deg : ∀ (U : Finset (Fin k)) (u : Fin k), u ∈ U →
      w_sub u ≤ 2 * (degPlusOneIn Γ' U u) ^ (-(2 : ℝ) / 3))
    (V' : Finset (Fin k)) (hV'_mass : 11 / 12 < μ.measure V')
    (hV'_nb : ∀ z ∈ V', μ.measure (closedNbhdIn Γ' V' z) ≤ 1 / 24)
    (hV'_out : ∑ u ∈ V'ᶜ, w_sub u ≤ 2 * ms3eps1 ^ (-(2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) :
    gammaInfty (bidirectedDigraph Γ') μ (vertexCostCapacities _ w_sub hw_sub) ≤
        mixedSphere3ExactSubConst * (n : ℝ) ^ ((1 : ℝ) / 3) ∨
      ∃ V'' : Finset (Fin k), V'' ⊆ V' ∧
        (∑ u ∈ V''ᶜ, w_sub u ≤ (2 * ms3eps1 ^ (-(2 : ℝ) / 3) + 32) * (n : ℝ) ^ ((1 : ℝ) / 3)) ∧
        (μ.measure V'' ≤ 11 / 12 ∨ Nonempty (LightCapSetup Γ' isBall c r V'' μ)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn13_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
  let InE : Fin k → Finset (Fin k) := fun z => V'.filter (fun u => NestLT isBall c r u z)
  let OutE : Fin k → Finset (Fin k) := fun z =>
    V'.filter (fun u => u ≠ z ∧ ¬ Γ'.Adj u z ∧ ¬ NestLT isBall c r u z)
  let V'_sph : Finset (Fin k) := V'.filter (fun z => isBall z = false)
  let P_bal : Finset (Fin k) :=
    V'_sph.filter (fun z => μ.measure (InE z) ≤ 3 / 4 ∧ μ.measure (OutE z) ≤ 3 / 4)
  let a : Fin k → ℝ := fun z => (degPlusOneIn Γ' V' z)⁻¹
  have ha_nn : ∀ z, 0 ≤ a z := fun z => inv_nonneg.mpr (le_of_lt (degPlusOneIn_pos Γ' V' z))
  -- Strict partial order: `ltOut w z ↔ NestLT isBall c r z w` (`w` strictly encloses `z`).
  let ltOut : Fin k → Fin k → Prop := fun w z => NestLT isBall c r z w
  let P_bal_top : Finset (Fin k) :=
    P_bal.filter (fun z => ∑ w ∈ P_bal.filter (fun w => ltOut w z), a w < 1)
  -- For every `z ∈ P_bal`, `μ(InE z) ≥ 1/8`.
  have hInE_ge : ∀ z ∈ P_bal, (1 / 8 : ℝ) ≤ μ.measure (InE z) := by
    intro z hz
    have hz_v : z ∈ V' := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
    have hOut_le : μ.measure (OutE z) ≤ 3 / 4 := (Finset.mem_filter.mp hz).2.2
    have hNb_le : μ.measure (closedNbhdIn Γ' V' z) ≤ 1 / 24 := hV'_nb z hz_v
    have hcov : V' ⊆ InE z ∪ (OutE z ∪ closedNbhdIn Γ' V' z) := by
      intro u hu
      by_cases hnest : NestLT isBall c r u z
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hnest⟩)
      · by_cases hnb : u = z ∨ Γ'.Adj u z
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hu, hnb⟩))
        · push Not at hnb
          exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hu, hnb.1, hnb.2, hnest⟩))
    have hsum_cov : μ.measure V' ≤
        μ.measure (InE z) + μ.measure (OutE z) + μ.measure (closedNbhdIn Γ' V' z) := by
      unfold ProbMeasure.measure
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcov fun u _ _ => le_of_lt (μ.pos u)
      have h2 := Finset.sum_union_inter (f := fun u => μ u)
        (s₁ := InE z) (s₂ := OutE z ∪ closedNbhdIn Γ' V' z)
      have h3 := Finset.sum_union_inter (f := fun u => μ u)
        (s₁ := OutE z) (s₂ := closedNbhdIn Γ' V' z)
      have hnn1 : 0 ≤ ∑ u ∈ InE z ∩ (OutE z ∪ closedNbhdIn Γ' V' z), μ u :=
        Finset.sum_nonneg fun u _ => le_of_lt (μ.pos u)
      have hnn2 : 0 ≤ ∑ u ∈ OutE z ∩ closedNbhdIn Γ' V' z, μ u :=
        Finset.sum_nonneg fun u _ => le_of_lt (μ.pos u)
      linarith
    linarith
  -- Pointwise Lemma A ply: for every `u ∈ V'` and `Q ⊆ P_bal_top` with `∀ z ∈ Q, u ∈ InE z`, `∑_Q a ≤ 4`.
  have hply_bal : ∀ u ∈ V', ∀ Q : Finset (Fin k), Q ⊆ P_bal_top →
      (∀ z ∈ Q, u ∈ InE z) → ∑ z ∈ Q, a z ≤ 4 := by
    intro u _ Q hQ huQ
    have hQ_P : Q ⊆ P_bal := hQ.trans (Finset.filter_subset _ _)
    have h4 := poset_ancestor_cutoff_ply_le ltOut Q (fun z _ => ha_nn z)
      (fun v _ h => nestLT_irrefl (by decide) hr v h)
      zero_le_one
      (fun v hv => by
        have hv_top := (Finset.mem_filter.mp (hQ hv)).2
        have hsub : Q.filter (fun z => ltOut z v) ⊆ P_bal.filter (fun z => ltOut z v) :=
          Finset.filter_subset_filter _ hQ_P
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => ha_nn z).trans (le_of_lt hv_top))
      (fun v hv => by
        have hI_sub : Q.filter (fun w => ¬ ltOut w v ∧ ¬ ltOut v w) ⊆ closedNbhdIn Γ' V' v := by
          intro w hw
          obtain ⟨hwQ, hnwv, hnvw⟩ := Finset.mem_filter.mp hw
          have hw_v : w ∈ V' := (Finset.mem_filter.mp (Finset.mem_filter.mp (hQ_P hwQ)).1).1
          simp only [closedNbhdIn, Finset.mem_filter]
          refine ⟨hw_v, ?_⟩
          by_cases heq : w = v
          · exact Or.inl heq
          · refine Or.inr ((hadj w v).mpr ⟨heq, ?_⟩)
            have hcu_w : c u ∈ Metric.closedBall (c w) (r w) :=
              Metric.ball_subset_closedBall
                ((Finset.mem_filter.mp (huQ w hwQ)).2.2 (Metric.mem_closedBall_self (le_of_lt (hr u))))
            have hcu_v : c u ∈ Metric.closedBall (c v) (r v) :=
              Metric.ball_subset_closedBall
                ((Finset.mem_filter.mp (huQ v hv)).2.2 (Metric.mem_closedBall_self (le_of_lt (hr u))))
            exact mixedObj_inter_of_incomp (by decide : 2 ≤ 3) hr hcu_w hcu_v hnvw hnwv
        have hcard_le : ((Q.filter (fun w => ¬ ltOut w v ∧ ¬ ltOut v w)).card : ℝ) ≤
            degPlusOneIn Γ' V' v :=
          (Nat.cast_le.mpr (Finset.card_le_card hI_sub)).trans (card_closedNbhdIn_le Γ' V' v)
        have hI_pos : (0 : ℝ) < ((Q.filter (fun w => ¬ ltOut w v ∧ ¬ ltOut v w)).card : ℝ) := by
          have hv_mem : v ∈ Q.filter (fun w => ¬ ltOut w v ∧ ¬ ltOut v w) :=
            Finset.mem_filter.mpr ⟨hv, nestLT_irrefl (by decide) hr v, nestLT_irrefl (by decide) hr v⟩
          exact_mod_cast Finset.card_pos.mpr ⟨v, hv_mem⟩
        dsimp only [a]; rw [one_div]; exact inv_anti₀ hI_pos hcard_le)
    linarith
  -- Double-counting bound: `∑_{z ∈ P_bal_top} a z ≤ 32`.
  have hsum_top_le : ∑ z ∈ P_bal_top, a z ≤ 32 := by
    have hlow : (1 / 8 : ℝ) * ∑ z ∈ P_bal_top, a z ≤
        ∑ z ∈ P_bal_top, a z * μ.measure (InE z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      have h1 := hInE_ge z (Finset.mem_filter.mp hz).1
      have := mul_le_mul_of_nonneg_left h1 (ha_nn z)
      linarith
    have hswap : ∑ z ∈ P_bal_top, a z * μ.measure (InE z) =
        ∑ u ∈ V', μ u * ∑ z ∈ P_bal_top.filter (fun z => u ∈ InE z), a z := by
      trans ∑ z ∈ P_bal_top, ∑ u ∈ V', if u ∈ InE z then a z * μ u else 0
      · refine Finset.sum_congr rfl fun z _ => ?_
        unfold ProbMeasure.measure
        rw [Finset.mul_sum]
        have hsub : InE z ⊆ V' := Finset.filter_subset _ _
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext u; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => mul_comm _ _
    have hhigh : ∑ u ∈ V', μ u * ∑ z ∈ P_bal_top.filter (fun z => u ∈ InE z), a z ≤ 4 := by
      calc _ ≤ ∑ u ∈ V', μ u * 4 := Finset.sum_le_sum fun u hu =>
              mul_le_mul_of_nonneg_left
                (hply_bal u hu _ (Finset.filter_subset _ _) fun z hz => (Finset.mem_filter.mp hz).2)
                (le_of_lt (μ.pos u))
        _ = (∑ u ∈ V', μ u) * 4 := (Finset.sum_mul ..).symm
        _ ≤ 1 * 4 := mul_le_mul_of_nonneg_right (μ.measure_le_one V') (by norm_num)
        _ = 4 := one_mul 4
    linarith
  -- Split into Subcase 2B (`P_bal \ P_bal_top` nonempty) vs Subcase 2A (`P_bal = P_bal_top`).
  by_cases hdiff : (P_bal \ P_bal_top).Nonempty
  · -- **Subcase 2B**: pick `ltOut`-minimal `v0 ∈ P_bal \ P_bal_top` (maximizing `r v0`!).
    left
    obtain ⟨v0, hv0_mem, hv0_max⟩ := (P_bal \ P_bal_top).exists_max_image r hdiff
    have hv0_bal : v0 ∈ P_bal := (Finset.mem_sdiff.mp hv0_mem).1
    have hv0_ntop : v0 ∉ P_bal_top := (Finset.mem_sdiff.mp hv0_mem).2
    let A0 : Finset (Fin k) := P_bal.filter (fun z => ltOut z v0)
    have hA0_ge1 : 1 ≤ ∑ z ∈ A0, a z := by
      by_contra hlt; push Not at hlt
      exact hv0_ntop (Finset.mem_filter.mpr ⟨hv0_bal, hlt⟩)
    have hA0_top : A0 ⊆ P_bal_top := by
      intro z hz
      obtain ⟨hz_bal, hz_lt⟩ := Finset.mem_filter.mp hz
      by_contra hz_ntop
      have hle := hv0_max z (Finset.mem_sdiff.mpr ⟨hz_bal, hz_ntop⟩)
      have hgt := ms3_nestLT_radius_lt hr hz_lt
      linarith
    have hA0_V' : A0 ⊆ V' := fun z hz =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).1
    set W0 : ℝ := ∑ z ∈ A0, a z
    let f_bal : Fin k → ℝ := fun u =>
      if u ∈ V' then ∑ z ∈ A0.filter (fun z => u ∈ InE z), a z else 0
    have hf_bounds : ∀ u, 0 ≤ f_bal u ∧ f_bal u ≤ 4 := fun u => by
      dsimp only [f_bal]
      split_ifs with hu
      · refine ⟨Finset.sum_nonneg fun z _ => ha_nn z, ?_⟩
        exact hply_bal u hu _ ((Finset.filter_subset _ _).trans hA0_top)
          fun z hz => (Finset.mem_filter.mp hz).2
      · exact ⟨le_rfl, by norm_num⟩
    have hf_on_In0 : ∀ u ∈ InE v0, f_bal u = W0 := by
      intro u hu
      have huV' : u ∈ V' := (Finset.mem_filter.mp hu).1
      have hunest : NestLT isBall c r u v0 := (Finset.mem_filter.mp hu).2
      dsimp only [f_bal, W0]; rw [if_pos huV']
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext z; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hzA
      exact Finset.mem_filter.mpr ⟨huV', nestLT_trans hunest (Finset.mem_filter.mp hzA).2⟩
    have hmean_le : ∑ u : Fin k, μ u * f_bal u ≤ (3 / 4 : ℝ) * W0 := by
      have hsum_V' : ∑ u : Fin k, μ u * f_bal u = ∑ u ∈ V', μ u * f_bal u := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by simp [f_bal, hu]
      rw [hsum_V']
      have hswap : ∑ u ∈ V', μ u * f_bal u = ∑ z ∈ A0, a z * μ.measure (InE z) := by
        trans ∑ u ∈ V', ∑ z ∈ A0, if u ∈ InE z then a z * μ u else 0
        · refine Finset.sum_congr rfl fun u hu => ?_
          dsimp only [f_bal]; rw [if_pos hu, Finset.mul_sum, ← Finset.sum_filter]
          exact Finset.sum_congr rfl fun z _ => mul_comm _ _
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          unfold ProbMeasure.measure
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          have hsub : InE z ⊆ V' := Finset.filter_subset _ _
          ext u; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      have hz_bal : z ∈ P_bal := (Finset.mem_filter.mp hz).1
      have hle := (Finset.mem_filter.mp hz_bal).2.1
      have := mul_le_mul_of_nonneg_left hle (ha_nn z)
      linarith
    have hvar : (1 / 128 : ℝ) ≤
        ∑ u : Fin k, μ u * (f_bal u - ∑ v : Fin k, μ v * f_bal v) ^ 2 := by
      set mBar := ∑ v : Fin k, μ v * f_bal v
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun u => μ u * (f_bal u - mBar) ^ 2) (Finset.subset_univ (InE v0))
        (fun u _ _ => mul_nonneg (le_of_lt (μ.pos u)) (sq_nonneg _))
      have hlow : (1 / 16 : ℝ) * μ.measure (InE v0) ≤
          ∑ u ∈ InE v0, μ u * (f_bal u - mBar) ^ 2 := by
        unfold ProbMeasure.measure; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun u hu => ?_
        rw [hf_on_In0 u hu]
        have hdiff_ge : (1 / 4 : ℝ) ≤ W0 - mBar := by linarith
        have hsq : (1 / 16 : ℝ) ≤ (W0 - mBar) ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left hsq (le_of_lt (μ.pos u))
        linarith
      have hIn0_ge := hInE_ge v0 hv0_bal
      linarith
    -- Dual vertex function `y = y_out + 2 * jumpDual Γ' V' A0 1 4`.
    let y : Fin k → ℝ := fun u =>
      (if u ∉ V' then (16 : ℝ) else 0) + 2 * jumpDual Γ' V' A0 (fun _ => 1) 4 u
    have hy_nn : ∀ u, 0 ≤ y u := fun u =>
      add_nonneg (by split_ifs <;> norm_num)
        (mul_nonneg (by norm_num) (jumpDual_nonneg Γ' V' A0 _ (by norm_num) u))
    have hy_edge : ∀ u v, Γ'.Adj u v → (f_bal u - f_bal v) ^ 2 ≤ y u + y v := by
      intro u v huv
      by_cases huV : u ∈ V'
      · by_cases hvV : v ∈ V'
        · let Suv : Finset (Fin k) := A0.filter (fun z => u ∈ InE z ∧ v ∉ InE z)
          let Svu : Finset (Fin k) := A0.filter (fun z => v ∈ InE z ∧ u ∉ InE z)
          have hdiff_le : |f_bal u - f_bal v| ≤ (∑ z ∈ Suv, a z) + ∑ z ∈ Svu, a z := by
            dsimp only [f_bal]; rw [if_pos huV, if_pos hvV]
            have h1 : (∑ z ∈ A0.filter (fun z => u ∈ InE z), a z) -
                (∑ z ∈ A0.filter (fun z => v ∈ InE z), a z) =
                (∑ z ∈ Suv, a z) - ∑ z ∈ Svu, a z := by
              have hA : ∑ z ∈ A0.filter (fun z => u ∈ InE z), a z =
                  ∑ z ∈ A0, if u ∈ InE z then a z else 0 := Finset.sum_filter _ _
              have hB : ∑ z ∈ A0.filter (fun z => v ∈ InE z), a z =
                  ∑ z ∈ A0, if v ∈ InE z then a z else 0 := Finset.sum_filter _ _
              have hC : ∑ z ∈ Suv, a z =
                  ∑ z ∈ A0, if u ∈ InE z ∧ v ∉ InE z then a z else 0 := Finset.sum_filter _ _
              have hD : ∑ z ∈ Svu, a z =
                  ∑ z ∈ A0, if v ∈ InE z ∧ u ∉ InE z then a z else 0 := Finset.sum_filter _ _
              rw [hA, hB, hC, hD, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun z _ => ?_
              by_cases h1 : u ∈ InE z <;> by_cases h2 : v ∈ InE z <;> simp [h1, h2]
            rw [h1]
            exact (abs_sub _ _).trans (by
              rw [abs_of_nonneg (Finset.sum_nonneg fun z _ => ha_nn z),
                  abs_of_nonneg (Finset.sum_nonneg fun z _ => ha_nn z)])
          have hSuv_nb : ∀ z ∈ Suv, v ∈ closedNbhdIn Γ' V' z := by
            intro z hz
            obtain ⟨hzA, huIn, hvNot⟩ := Finset.mem_filter.mp hz
            have hz_sph : isBall z = false :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hzA).1).1).2
            simp only [closedNbhdIn, Finset.mem_filter]
            refine ⟨hvV, ?_⟩
            by_contra hnot; push Not at hnot
            have hv_nnest : ¬ NestLT isBall c r v z := fun hn =>
              hvNot (Finset.mem_filter.mpr ⟨hvV, hn⟩)
            exact sphere_closedNbhd_separates (by decide : 2 ≤ 3) hr hadj hz_sph
              (Finset.mem_filter.mp huIn).2 hnot.1 hnot.2 hv_nnest huv
          have hSvu_nb : ∀ z ∈ Svu, u ∈ closedNbhdIn Γ' V' z := by
            intro z hz
            obtain ⟨hzA, hvIn, huNot⟩ := Finset.mem_filter.mp hz
            have hz_sph : isBall z = false :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hzA).1).1).2
            simp only [closedNbhdIn, Finset.mem_filter]
            refine ⟨huV, ?_⟩
            by_contra hnot; push Not at hnot
            have hu_nnest : ¬ NestLT isBall c r u z := fun hn =>
              huNot (Finset.mem_filter.mpr ⟨huV, hn⟩)
            exact sphere_closedNbhd_separates (by decide : 2 ≤ 3) hr hadj hz_sph
              (Finset.mem_filter.mp hvIn).2 hnot.1 hnot.2 hu_nnest huv.symm
          have hsq1 : (∑ z ∈ Suv, a z) ^ 2 ≤ jumpDual Γ' V' A0 (fun _ => 1) 4 v := by
            have h := holder3_edge_sq_le Γ' V' A0 Suv v hA0_V' (fun _ => zero_le_one)
              (Finset.filter_subset _ _) hSuv_nb (by norm_num)
              (hply_bal u huV Suv ((Finset.filter_subset _ _).trans hA0_top)
                fun z hz => (Finset.mem_filter.mp hz).2.1)
            simpa [jumpDual, hvV, a] using h
          have hsq2 : (∑ z ∈ Svu, a z) ^ 2 ≤ jumpDual Γ' V' A0 (fun _ => 1) 4 u := by
            have h := holder3_edge_sq_le Γ' V' A0 Svu u hA0_V' (fun _ => zero_le_one)
              (Finset.filter_subset _ _) hSvu_nb (by norm_num)
              (hply_bal v hvV Svu ((Finset.filter_subset _ _).trans hA0_top)
                fun z hz => (Finset.mem_filter.mp hz).2.1)
            simpa [jumpDual, huV, a] using h
          have hcs2 : (f_bal u - f_bal v) ^ 2 ≤
              2 * (∑ z ∈ Suv, a z) ^ 2 + 2 * (∑ z ∈ Svu, a z) ^ 2 := by
            have h1 : (f_bal u - f_bal v) ^ 2 ≤ ((∑ z ∈ Suv, a z) + ∑ z ∈ Svu, a z) ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
            nlinarith [sq_nonneg ((∑ z ∈ Suv, a z) - ∑ z ∈ Svu, a z)]
          dsimp only [y]; rw [if_neg (not_not.mpr huV), if_neg (not_not.mpr hvV)]; linarith
        · have hfu := hf_bounds u; have hfv := hf_bounds v
          have hsq : (f_bal u - f_bal v) ^ 2 ≤ 16 := by nlinarith
          have hju := jumpDual_nonneg Γ' V' A0 (fun _ => 1) (by norm_num : (0 : ℝ) ≤ 4) u
          have hjv := jumpDual_nonneg Γ' V' A0 (fun _ => 1) (by norm_num : (0 : ℝ) ≤ 4) v
          dsimp only [y]; rw [if_pos hvV]; split_ifs <;> linarith
      · have hfu := hf_bounds u; have hfv := hf_bounds v
        have hsq : (f_bal u - f_bal v) ^ 2 ≤ 16 := by nlinarith
        have hju := jumpDual_nonneg Γ' V' A0 (fun _ => 1) (by norm_num : (0 : ℝ) ≤ 4) u
        have hjv := jumpDual_nonneg Γ' V' A0 (fun _ => 1) (by norm_num : (0 : ℝ) ≤ 4) v
        dsimp only [y]; rw [if_pos huV]; split_ifs <;> linarith
    have hcost_y : ∑ u : Fin k, w_sub u * y u ≤
        (32 * ms3eps1 ^ (-(2 : ℝ) / 3) + 128) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
      have hsplit : ∑ u : Fin k, w_sub u * y u =
          16 * (∑ u ∈ V'ᶜ, w_sub u) +
            2 * ∑ u : Fin k, w_sub u * jumpDual Γ' V' A0 (fun _ => 1) 4 u := by
        have h1 : ∑ u : Fin k, w_sub u * y u =
            (∑ u : Fin k, w_sub u * (if u ∉ V' then (16 : ℝ) else 0)) +
            2 * ∑ u : Fin k, w_sub u * jumpDual Γ' V' A0 (fun _ => 1) 4 u := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ => by dsimp only [y]; ring
        rw [h1]; congr 1
        have h2 : ∑ u : Fin k, w_sub u * (if u ∉ V' then (16 : ℝ) else 0) =
            ∑ u : Fin k, if u ∉ V' then 16 * w_sub u else 0 :=
          Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
        rw [h2, ← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext u; simp
      rw [hsplit]
      have hjd := holder3_jump_cost_le hkn Γ' V' A0 (hw_deg V') (fun _ => zero_le_one) (by norm_num : (0 : ℝ) ≤ 4)
      have hsumA0_le : ∑ z ∈ A0, (degPlusOneIn Γ' V' z)⁻¹ * (1 : ℝ) ^ 3 ≤ 32 := by
        calc ∑ z ∈ A0, (degPlusOneIn Γ' V' z)⁻¹ * (1 : ℝ) ^ 3
            = ∑ z ∈ A0, a z := Finset.sum_congr rfl fun z _ => by simp [a]
          _ ≤ ∑ z ∈ P_bal_top, a z := Finset.sum_le_sum_of_subset_of_nonneg hA0_top fun z _ _ => ha_nn z
          _ ≤ 32 := hsum_top_le
      have h4_13 : (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
        have : (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ (8 : ℝ) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        have h8 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num
        linarith
      have h32_23 : (32 : ℝ) ^ ((2 : ℝ) / 3) ≤ 16 := by
        have : (32 : ℝ) ^ ((2 : ℝ) / 3) ≤ (64 : ℝ) ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        have h64 : (64 : ℝ) ^ ((2 : ℝ) / 3) = 16 := by
          rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num
        linarith
      have hsumA0_nn : 0 ≤ ∑ z ∈ A0, (degPlusOneIn Γ' V' z)⁻¹ * (1 : ℝ) ^ 3 :=
        Finset.sum_nonneg fun z _ => mul_nonneg (inv_nonneg.mpr (le_of_lt (degPlusOneIn_pos Γ' V' z))) (by norm_num)
      have hA_rpow : (∑ z ∈ A0, (degPlusOneIn Γ' V' z)⁻¹ * (1 : ℝ) ^ 3) ^ ((2 : ℝ) / 3) ≤ 16 :=
        (Real.rpow_le_rpow hsumA0_nn hsumA0_le (by norm_num)).trans h32_23
      have hjd_num : 2 * (4 : ℝ) ^ ((1 : ℝ) / 3) *
          (∑ z ∈ A0, (degPlusOneIn Γ' V' z)⁻¹ * (1 : ℝ) ^ 3) ^ ((2 : ℝ) / 3) ≤ 64 := by
        have hnn1 : 0 ≤ (∑ z ∈ A0, (degPlusOneIn Γ' V' z)⁻¹ * (1 : ℝ) ^ 3) ^ ((2 : ℝ) / 3) :=
          Real.rpow_nonneg hsumA0_nn _
        nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 4 by norm_num) ((1 : ℝ) / 3)]
      have hjd_le : ∑ u : Fin k, w_sub u * jumpDual Γ' V' A0 (fun _ => 1) 4 u ≤
          64 * (n : ℝ) ^ ((1 : ℝ) / 3) :=
        hjd.trans (mul_le_mul_of_nonneg_right hjd_num (le_of_lt hn13_pos))
      linarith
    have hgam := gammaInfty_le_of_scalar_dualPair Γ' μ hw_sub f_bal y hy_nn hy_edge (by norm_num) hvar
    have hcoef_le : 256 * (32 * ms3eps1 ^ (-(2 : ℝ) / 3) + 128) ≤ mixedSphere3ExactSubConst := by
      unfold mixedSphere3ExactSubConst
      have hK := ms3Kpack_ge1
      have hc0_pos := ms3c0_pos
      have hc0_lt := ms3c0_lt
      have hfac : (256 : ℝ) ≤ 10000 * (ms3Kpack : ℝ) ^ 2 / ms3c0 := by
        rw [le_div_iff₀ hc0_pos]
        have hK2 : (1 : ℝ) ≤ (ms3Kpack : ℝ) ^ 2 := by nlinarith
        nlinarith
      have hinner : 32 * ms3eps1 ^ (-(2 : ℝ) / 3) + 128 ≤
          32 * ms3eps1 ^ (-(2 : ℝ) / 3) + 24 * ms3Cbig ^ ((2 : ℝ) / 3) + 2000000 := by
        have : 0 ≤ 24 * ms3Cbig ^ ((2 : ℝ) / 3) :=
          mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt ms3Cbig_pos) _)
        linarith
      have hnn : 0 ≤ 32 * ms3eps1 ^ (-(2 : ℝ) / 3) + 128 := by
        have : 0 ≤ ms3eps1 ^ (-(2 : ℝ) / 3) := Real.rpow_nonneg (le_of_lt ms3eps1_pos) _
        linarith
      exact mul_le_mul hfac hinner hnn (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (le_of_lt hc0_pos))
    have hdiv : (2 * ∑ u : Fin k, w_sub u * y u) / (1 / 128 : ℝ) ≤
        256 * (32 * ms3eps1 ^ (-(2 : ℝ) / 3) + 128) * (n : ℝ) ^ ((1 : ℝ) / 3) := by linarith
    exact hgam.trans (hdiv.trans (mul_le_mul_of_nonneg_right hcoef_le (le_of_lt hn13_pos)))
  · -- **Subcase 2A**: `P_bal = P_bal_top`, drop `P_bal` to form `V'' := V' \ P_bal`.
    right
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hdiff
    let V'' : Finset (Fin k) := V' \ P_bal
    have hV''_sub : V'' ⊆ V' := Finset.sdiff_subset
    have hPbal_V' : P_bal ⊆ V' := fun z hz => (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
    have hPbal_cost : ∑ u ∈ P_bal, w_sub u ≤ 32 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
      calc ∑ u ∈ P_bal, w_sub u
          ≤ ∑ u ∈ P_bal, 2 * ((degPlusOneIn Γ' V' u) ^ (-(2 : ℝ) / 3) * (1 : ℝ) ^ 2) :=
            Finset.sum_le_sum fun u hu => by simpa using hw_deg V' u (hPbal_V' hu)
        _ = 2 * ∑ u ∈ P_bal, (degPlusOneIn Γ' V' u) ^ (-(2 : ℝ) / 3) * (1 : ℝ) ^ 2 :=
            (Finset.mul_sum ..).symm
        _ ≤ 2 * ((∑ u ∈ P_bal, (degPlusOneIn Γ' V' u)⁻¹ * (1 : ℝ) ^ 3) ^ ((2 : ℝ) / 3) *
              (n : ℝ) ^ ((1 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left
              (holder23_sum_le hkn P_bal (degPlusOneIn_pos Γ' V') (fun _ => zero_le_one))
              (by norm_num)
        _ ≤ 2 * (16 * (n : ℝ) ^ ((1 : ℝ) / 3)) := by
            have hsum_le : ∑ u ∈ P_bal, (degPlusOneIn Γ' V' u)⁻¹ * (1 : ℝ) ^ 3 ≤ 32 := by
              calc ∑ u ∈ P_bal, (degPlusOneIn Γ' V' u)⁻¹ * (1 : ℝ) ^ 3
                  = ∑ u ∈ P_bal, a u := Finset.sum_congr rfl fun u _ => by simp [a]
                _ ≤ ∑ u ∈ P_bal_top, a u := Finset.sum_le_sum_of_subset_of_nonneg hdiff fun u _ _ => ha_nn u
                _ ≤ 32 := hsum_top_le
            have h32_23 : (32 : ℝ) ^ ((2 : ℝ) / 3) ≤ 16 := by
              have : (32 : ℝ) ^ ((2 : ℝ) / 3) ≤ (64 : ℝ) ^ ((2 : ℝ) / 3) :=
                Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
              have h64 : (64 : ℝ) ^ ((2 : ℝ) / 3) = 16 := by
                rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
                  ← Real.rpow_mul (by norm_num)]; norm_num
              linarith
            have hsum_nn : 0 ≤ ∑ u ∈ P_bal, (degPlusOneIn Γ' V' u)⁻¹ * (1 : ℝ) ^ 3 :=
              Finset.sum_nonneg fun u _ => mul_nonneg (inv_nonneg.mpr (le_of_lt (degPlusOneIn_pos Γ' V' u))) (by norm_num)
            have hrpow := (Real.rpow_le_rpow hsum_nn hsum_le (by norm_num)).trans h32_23
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrpow (le_of_lt hn13_pos))
              (by norm_num)
        _ = 32 * (n : ℝ) ^ ((1 : ℝ) / 3) := by ring
    have hV''_out : ∑ u ∈ V''ᶜ, w_sub u ≤
        (2 * ms3eps1 ^ (-(2 : ℝ) / 3) + 32) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
      have hcov : V''ᶜ ⊆ V'ᶜ ∪ P_bal := by
        intro u hu
        simp only [Finset.mem_compl, V'', Finset.mem_sdiff, not_and, not_not] at hu
        by_cases huV : u ∈ V'
        · exact Finset.mem_union_right _ (hu huV)
        · exact Finset.mem_union_left _ (Finset.mem_compl.mpr huV)
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcov fun u _ _ => le_of_lt (hw_sub u)
      have h2 := Finset.sum_union_inter (f := w_sub) (s₁ := V'ᶜ) (s₂ := P_bal)
      have hnn : 0 ≤ ∑ u ∈ V'ᶜ ∩ P_bal, w_sub u := Finset.sum_nonneg fun u _ => le_of_lt (hw_sub u)
      linarith
    refine ⟨V'', hV''_sub, hV''_out, ?_⟩
    by_cases hmass : μ.measure V'' ≤ 11 / 12
    · exact Or.inl hmass
    · push Not at hmass
      right
      have hPbal_mass : μ.measure P_bal < 1 / 12 := by
        have hdisj : Disjoint V'' P_bal := Finset.sdiff_disjoint
        have hunion : V'' ∪ P_bal = V' := Finset.sdiff_union_of_subset hPbal_V'
        have hadd : μ.measure V'' + μ.measure P_bal = μ.measure V' := by
          unfold ProbMeasure.measure
          rw [← Finset.sum_union hdisj, hunion]
        linarith [μ.measure_le_one V']
      refine exists_lightCapSetup (by decide : 2 ≤ 3) hr hadj
        (by unfold ProbMeasure.measure at hmass; linarith) (fun i _ => hμ_small i) ?_
      intro v hvV'' hv_sph
      have hvV' : v ∈ V' := hV''_sub hvV''
      have hv_nbal : v ∉ P_bal := (Finset.mem_sdiff.mp hvV'').2
      have hgt34 : 3 / 4 < μ.measure (InE v) ∨ 3 / 4 < μ.measure (OutE v) := by
        by_contra hnot; push Not at hnot
        exact hv_nbal (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvV', hv_sph⟩, hnot.1, hnot.2⟩)
      rcases hgt34 with hIn34 | hOut34
      · left
        let S1 : Finset (Fin k) := V''.filter (fun u => u ≠ v ∧ ¬ Γ'.Adj u v ∧
          ∃ z ∈ mixedObj (isBall u) (c u) (r u), dist z (c v) < r v)
        have hsub : InE v ⊆ S1 ∪ P_bal := by
          intro u hu
          obtain ⟨huV', hunest⟩ := Finset.mem_filter.mp hu
          by_cases huP : u ∈ P_bal
          · exact Finset.mem_union_right _ huP
          · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huV', huP⟩, ?_⟩)
            have ⟨hne, hnadj⟩ := ms3_nestLT_ne_and_not_adj hr hadj hunest
            exact ⟨hne, hnadj, (ms3_euclid_side_iff hr hadj hv_sph hne hnadj).1.mpr hunest⟩
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => le_of_lt (μ.pos u)
        have h2 := Finset.sum_union_inter (f := fun u => μ u) (s₁ := S1) (s₂ := P_bal)
        have hnn : 0 ≤ ∑ u ∈ S1 ∩ P_bal, μ u := Finset.sum_nonneg fun u _ => le_of_lt (μ.pos u)
        unfold ProbMeasure.measure at hIn34 hPbal_mass
        have hS1_gt : 2 / 3 < ∑ u ∈ S1, μ u := by linarith only [h1, h2, hnn, hIn34, hPbal_mass]
        exact hS1_gt.trans_eq (Finset.sum_congr (by ext u; simp [S1]) fun _ _ => rfl)
      · right
        let S2 : Finset (Fin k) := V''.filter (fun u => u ≠ v ∧ ¬ Γ'.Adj u v ∧
          ∃ z ∈ mixedObj (isBall u) (c u) (r u), r v < dist z (c v))
        have hsub : OutE v ⊆ S2 ∪ P_bal := by
          intro u hu
          obtain ⟨huV', hne, hnadj, hunnest⟩ := Finset.mem_filter.mp hu
          by_cases huP : u ∈ P_bal
          · exact Finset.mem_union_right _ huP
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨huV', huP⟩, hne, hnadj,
                (ms3_euclid_side_iff hr hadj hv_sph hne hnadj).2.mpr hunnest⟩)
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => le_of_lt (μ.pos u)
        have h2 := Finset.sum_union_inter (f := fun u => μ u) (s₁ := S2) (s₂ := P_bal)
        have hnn : 0 ≤ ∑ u ∈ S2 ∩ P_bal, μ u := Finset.sum_nonneg fun u _ => le_of_lt (μ.pos u)
        unfold ProbMeasure.measure at hOut34 hPbal_mass
        have hS2_gt : 2 / 3 < ∑ u ∈ S2, μ u := by linarith only [h1, h2, hnn, hOut34, hPbal_mass]
        exact hS2_gt.trans_eq (Finset.sum_congr (by ext u; simp [S2]) fun _ _ => rfl)

open Classical in
/-- Helper for Subcase 3A: `Var_μ(F) ≥ 9 / 25` via centered test vector `h0 = 1_{V''} S.f0`. -/
private lemma ms3_subcase3A_var {k : ℕ} {Γ' : SimpleGraph (Fin k)}
    {isBall : Fin k → Bool} {c : Fin k → EuclideanSpace ℝ (Fin 3)} {r : Fin k → ℝ}
    {V'' : Finset (Fin k)} {μ : ProbMeasure k}
    (S : LightCapSetup Γ' isBall c r V'' μ)
    (hV''_mass : 11 / 12 < μ.measure V'')
    (g_small : Fin k → EuclideanSpace ℝ (Fin 4))
    (hg_prop : ∀ u ∈ V'', ‖g_small u‖ ≤ 1 ∧ ‖g_small u - S.f0 u‖ ≤ 1 / 4)
    (ψ_big φ_big : Fin k → ℝ)
    (hφ_nn : ∀ u, 0 ≤ φ_big u)
    (hφ_ge : ∀ u ∈ V'', 1 - ψ_big u ≤ φ_big u)
    (hpsi_le : ∑ u ∈ V'', μ u * ψ_big u ≤ 1 / 10) :
    let F : Fin k → EuclideanSpace ℝ (Fin 4) := fun u =>
      if u ∈ V'' then φ_big u • g_small u else 0
    (9 / 25 : ℝ) ≤ ∑ i : Fin k, μ i * ‖F i - ∑ u : Fin k, μ u • F u‖ ^ 2 := by
  classical
  intro F
  let Fbar : EuclideanSpace ℝ (Fin 4) := ∑ u : Fin k, μ u • F u
  let h0 : Fin k → EuclideanSpace ℝ (Fin 4) := fun u => if u ∈ V'' then S.f0 u else 0
  have hh0_cent : ∑ u : Fin k, μ u • h0 u = 0 := by
    have h1 : ∑ u : Fin k, μ u • h0 u = ∑ u ∈ V'', μ u • S.f0 u := by
      symm
      calc ∑ u ∈ V'', μ u • S.f0 u
          = ∑ u ∈ V'', μ u • h0 u := Finset.sum_congr rfl fun u hu => by simp [h0, hu]
        _ = ∑ u : Fin k, μ u • h0 u :=
            Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by simp [h0, hu]
    rw [h1, S.f0_centered]
  have hh0_norm : ∑ u : Fin k, μ u * ‖h0 u‖ ^ 2 ≤ 1 := by
    calc ∑ u : Fin k, μ u * ‖h0 u‖ ^ 2
        = ∑ u ∈ V'', μ u := by
          symm
          calc ∑ u ∈ V'', μ u = ∑ u ∈ V'', μ u * ‖h0 u‖ ^ 2 :=
                Finset.sum_congr rfl fun u hu => by simp [h0, hu, S.f0_norm u]
            _ = ∑ u : Fin k, μ u * ‖h0 u‖ ^ 2 :=
                Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by simp [h0, hu]
      _ ≤ 1 := μ.measure_le_one V''
  have hcov_ge : (3 / 5 : ℝ) ≤ ∑ u : Fin k, μ u * inner ℝ (F u - Fbar) (h0 u) := by
    have hshift : ∑ u : Fin k, μ u * inner ℝ (F u - Fbar) (h0 u) =
        ∑ u : Fin k, μ u * inner ℝ (F u) (h0 u) := by
      have hzero : ∑ u : Fin k, μ u * inner ℝ Fbar (h0 u) = 0 := by
        have h1 : ∑ u : Fin k, μ u * inner ℝ Fbar (h0 u) =
            inner ℝ Fbar (∑ u : Fin k, μ u • h0 u) := by
          rw [inner_sum]
          exact Finset.sum_congr rfl fun u _ => (real_inner_smul_right _ _ _).symm
        rw [h1, hh0_cent, inner_zero_right]
      have hsub : ∑ u : Fin k, μ u * inner ℝ (F u - Fbar) (h0 u) =
          (∑ u : Fin k, μ u * inner ℝ (F u) (h0 u)) - ∑ u : Fin k, μ u * inner ℝ Fbar (h0 u) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [inner_sub_left]; ring
      linarith
    rw [hshift]
    have hsum_V'' : ∑ u : Fin k, μ u * inner ℝ (F u) (h0 u) =
        ∑ u ∈ V'', μ u * (φ_big u * inner ℝ (g_small u) (S.f0 u)) := by
      symm
      calc ∑ u ∈ V'', μ u * (φ_big u * inner ℝ (g_small u) (S.f0 u))
          = ∑ u ∈ V'', μ u * inner ℝ (F u) (h0 u) :=
            Finset.sum_congr rfl fun u hu => by
              dsimp only [F, h0]; rw [if_pos hu, if_pos hu, real_inner_smul_left]
        _ = ∑ u : Fin k, μ u * inner ℝ (F u) (h0 u) :=
            Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by simp [F, h0, hu]
    rw [hsum_V'']
    have hterm : ∀ u ∈ V'',
        (3 / 4 : ℝ) * (μ u * (1 - ψ_big u)) ≤
          μ u * (φ_big u * inner ℝ (g_small u) (S.f0 u)) := by
      intro u hu
      have hdot : (3 / 4 : ℝ) ≤ inner ℝ (g_small u) (S.f0 u) := by
        have hcs := abs_real_inner_le_norm (g_small u - S.f0 u) (S.f0 u)
        have hnorm_sub : ‖g_small u - S.f0 u‖ ≤ 1 / 4 := (hg_prop u hu).2
        have hnorm_f0 : ‖S.f0 u‖ = 1 := S.f0_norm u
        have hexp : inner ℝ (g_small u - S.f0 u) (S.f0 u) =
            inner ℝ (g_small u) (S.f0 u) - 1 := by
          rw [inner_sub_left, real_inner_self_eq_norm_sq, hnorm_f0]; ring
        rw [hexp, hnorm_f0, mul_one, abs_le] at hcs
        linarith
      have h1 : (3 / 4 : ℝ) * φ_big u ≤ φ_big u * inner ℝ (g_small u) (S.f0 u) := by
        nlinarith [hφ_nn u]
      have h2 := hφ_ge u hu
      nlinarith [μ.pos u]
    have hsum_ge := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum_ge
    have hdiff : ∑ u ∈ V'', μ u * (1 - ψ_big u) =
        μ.measure V'' - ∑ u ∈ V'', μ u * ψ_big u := by
      unfold ProbMeasure.measure
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [hdiff] at hsum_ge
    linarith
  have hcs_var := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
    (fun u => Real.sqrt (μ u) * ‖F u - Fbar‖) (fun u => Real.sqrt (μ u) * ‖h0 u‖)
  have hmid : (3 / 5 : ℝ) ≤ ∑ u : Fin k, (Real.sqrt (μ u) * ‖F u - Fbar‖) * (Real.sqrt (μ u) * ‖h0 u‖) := by
    refine hcov_ge.trans (Finset.sum_le_sum fun u _ => ?_)
    have h1 : inner ℝ (F u - Fbar) (h0 u) ≤ ‖F u - Fbar‖ * ‖h0 u‖ := real_inner_le_norm _ _
    have hsq : Real.sqrt (μ u) * Real.sqrt (μ u) = μ u := Real.mul_self_sqrt (le_of_lt (μ.pos u))
    calc μ u * inner ℝ (F u - Fbar) (h0 u)
        ≤ μ u * (‖F u - Fbar‖ * ‖h0 u‖) := mul_le_mul_of_nonneg_left h1 (le_of_lt (μ.pos u))
      _ = (Real.sqrt (μ u) * Real.sqrt (μ u)) * (‖F u - Fbar‖ * ‖h0 u‖) := by rw [hsq]
      _ = (Real.sqrt (μ u) * ‖F u - Fbar‖) * (Real.sqrt (μ u) * ‖h0 u‖) := by ring
  have hsq_var : (9 / 25 : ℝ) ≤
      (∑ u : Fin k, μ u * ‖F u - Fbar‖ ^ 2) * (∑ u : Fin k, μ u * ‖h0 u‖ ^ 2) := by
    have h1 : (9 / 25 : ℝ) ≤ (∑ u : Fin k, (Real.sqrt (μ u) * ‖F u - Fbar‖) * (Real.sqrt (μ u) * ‖h0 u‖)) ^ 2 := by
      nlinarith
    refine (h1.trans hcs_var).trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun u _ => by rw [mul_pow, Real.sq_sqrt (le_of_lt (μ.pos u))]
    · refine Finset.sum_congr rfl fun u _ => by rw [mul_pow, Real.sq_sqrt (le_of_lt (μ.pos u))]
  have hvar_nn : 0 ≤ ∑ u : Fin k, μ u * ‖F u - Fbar‖ ^ 2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (le_of_lt (μ.pos u)) (sq_nonneg _)
  nlinarith

open Classical in
/-- Helper for Subcase 3A: self-term dual cost on `V''_ball ∪ P_small_top ∪ P_big_top`. -/
private lemma ms3_subcase3A_selfCost {k n : ℕ} (hn : 4 ≤ n) (hkn : k ≤ n)
    {Γ' : SimpleGraph (Fin k)} [DecidableRel Γ'.Adj]
    {isBall : Fin k → Bool} {c : Fin k → EuclideanSpace ℝ (Fin 3)} {r : Fin k → ℝ}
    {V'' : Finset (Fin k)} {μ : ProbMeasure k}
    (S : LightCapSetup Γ' isBall c r V'' μ)
    {w_sub : Fin k → ℝ} (hw_sub : ∀ i, 0 < w_sub i)
    (hw_deg : ∀ u ∈ V'', w_sub u ≤ 2 * (degPlusOneIn Γ' V'' u) ^ (-(2 : ℝ) / 3))
    (hpack_sm_rho : ∑ z ∈ ms3LightTop S (ms3Small S), (degPlusOneIn Γ' V'' z)⁻¹ * (S.ρL z) ^ 3 ≤ 32768)
    (hpack_bg_full : ∑ z ∈ ms3LightTop S (ms3Big S), (degPlusOneIn Γ' V'' z)⁻¹ * (S.ρL z) ^ 3 ≤ 4194304) :
    let ActiveSelf : Finset (Fin k) :=
      V''.filter (fun u => isBall u = true) ∪ ms3LightTop S (ms3Small S) ∪ ms3LightTop S (ms3Big S)
    ∑ u : Fin k, w_sub u * (if u ∈ ActiveSelf then (2 * S.ρL u) ^ 2 else 0) ≤
      300000 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
  classical
  intro ActiveSelf
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn13_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
  let a : Fin k → ℝ := fun z => (degPlusOneIn Γ' V'' z)⁻¹
  let V''_ball : Finset (Fin k) := V''.filter (fun u => isBall u = true)
  let P_small_top : Finset (Fin k) := ms3LightTop S (ms3Small S)
  let P_big_top : Finset (Fin k) := ms3LightTop S (ms3Big S)
  have hpack_sub : ∀ (A : Finset (Fin k)) (B : ℝ), A ⊆ V'' →
      (∑ z ∈ A, a z * (S.ρL z) ^ 3 ≤ B) → 0 ≤ B →
      ∑ z ∈ A, w_sub z * (2 * S.ρL z) ^ 2 ≤ 8 * B ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    intro A B hAV hAB hB_nn
    calc ∑ z ∈ A, w_sub z * (2 * S.ρL z) ^ 2
        ≤ ∑ z ∈ A, 8 * ((degPlusOneIn Γ' V'' z) ^ (-(2 : ℝ) / 3) * (S.ρL z) ^ 2) :=
          Finset.sum_le_sum fun z hz => by
            have h := mul_le_mul_of_nonneg_right (hw_deg z (hAV hz)) (sq_nonneg (2 * S.ρL z))
            linarith [show 2 * (degPlusOneIn Γ' V'' z) ^ (-(2 : ℝ) / 3) * (2 * S.ρL z) ^ 2 =
              8 * ((degPlusOneIn Γ' V'' z) ^ (-(2 : ℝ) / 3) * (S.ρL z) ^ 2) by ring]
      _ = 8 * ∑ z ∈ A, (degPlusOneIn Γ' V'' z) ^ (-(2 : ℝ) / 3) * (S.ρL z) ^ 2 :=
          (Finset.mul_sum ..).symm
      _ ≤ 8 * ((∑ z ∈ A, (degPlusOneIn Γ' V'' z)⁻¹ * (S.ρL z) ^ 3) ^ ((2 : ℝ) / 3) *
            (n : ℝ) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left
            (holder23_sum_le hkn A (degPlusOneIn_pos Γ' V'') (fun z => le_of_lt (S.ρL_pos z)))
            (by norm_num)
      _ ≤ 8 * (B ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (Finset.sum_nonneg fun z _ =>
                mul_nonneg (inv_nonneg.mpr (le_of_lt (degPlusOneIn_pos Γ' V'' z)))
                  (pow_nonneg (le_of_lt (S.ρL_pos z)) 3)) hAB (by norm_num))
              (le_of_lt hn13_pos))
            (by norm_num)
      _ = 8 * B ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) := by ring
  have hball_pack3 : ∑ z ∈ V''_ball, a z * (S.ρL z) ^ 3 ≤ 65536 := by
    have h := S.ball_pack
    refine le_trans ?_ (h.trans_eq (by norm_num))
    refine le_of_eq (Finset.sum_congr (by ext i; simp [V''_ball]) fun i _ => ?_)
    dsimp only [a, degPlusOneIn]; rw [one_div]
    congr 2; congr 1; congr 1
    exact congrArg Finset.card (by ext j; simp)
  have h65536 : (65536 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2048 := by
    have h41 : (65536 : ℝ) ^ ((2 : ℝ) / 3) ≤ (68921 : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have h41e : (68921 : ℝ) ^ ((2 : ℝ) / 3) = 1681 := by
      rw [show (68921 : ℝ) = (41 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have h32768 : (32768 : ℝ) ^ ((2 : ℝ) / 3) = 1024 := by
    rw [show (32768 : ℝ) = (32 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have h4194304 : (4194304 : ℝ) ^ ((2 : ℝ) / 3) ≤ 32768 := by
    have : (4194304 : ℝ) ^ ((2 : ℝ) / 3) ≤ (4913000 : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have h170 : (4913000 : ℝ) ^ ((2 : ℝ) / 3) = 28900 := by
      rw [show (4913000 : ℝ) = (170 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hPsm_V'' : P_small_top ⊆ V'' := fun z hz => by
    have h1 : z ∈ ms3Small S := (Finset.filter_subset _ _) hz
    unfold ms3Small at h1; exact (Finset.mem_filter.mp h1).1
  have hPbg_V'' : P_big_top ⊆ V'' := fun z hz => by
    have h1 : z ∈ ms3Big S := (Finset.filter_subset _ _) hz
    unfold ms3Big at h1; exact (Finset.mem_filter.mp h1).1
  have hb1 := hpack_sub V''_ball 65536 (Finset.filter_subset _ _) hball_pack3 (by norm_num)
  have hb2 := hpack_sub P_small_top 32768 hPsm_V'' hpack_sm_rho (by norm_num)
  have hb3 := hpack_sub P_big_top 4194304 hPbg_V'' hpack_bg_full (by norm_num)
  have hsum_act : ∑ u : Fin k, w_sub u * (if u ∈ ActiveSelf then (2 * S.ρL u) ^ 2 else 0) =
      ∑ u ∈ ActiveSelf, w_sub u * (2 * S.ρL u) ^ 2 := by
    symm
    calc ∑ u ∈ ActiveSelf, w_sub u * (2 * S.ρL u) ^ 2
        = ∑ u ∈ ActiveSelf, w_sub u * (if u ∈ ActiveSelf then (2 * S.ρL u) ^ 2 else 0) :=
          Finset.sum_congr rfl fun u hu => by rw [if_pos hu]
      _ = ∑ u : Fin k, w_sub u * (if u ∈ ActiveSelf then (2 * S.ρL u) ^ 2 else 0) :=
          Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by rw [if_neg hu, mul_zero]
  rw [hsum_act]
  have hun1 := Finset.sum_union_inter (f := fun u => w_sub u * (2 * S.ρL u) ^ 2)
    (s₁ := V''_ball ∪ P_small_top) (s₂ := P_big_top)
  have hun2 := Finset.sum_union_inter (f := fun u => w_sub u * (2 * S.ρL u) ^ 2)
    (s₁ := V''_ball) (s₂ := P_small_top)
  have hnn1 : 0 ≤ ∑ u ∈ (V''_ball ∪ P_small_top) ∩ P_big_top, w_sub u * (2 * S.ρL u) ^ 2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (le_of_lt (hw_sub u)) (sq_nonneg _)
  have hnn2 : 0 ≤ ∑ u ∈ V''_ball ∩ P_small_top, w_sub u * (2 * S.ρL u) ^ 2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (le_of_lt (hw_sub u)) (sq_nonneg _)
  have htot : ∑ u ∈ ActiveSelf, w_sub u * (2 * S.ρL u) ^ 2 ≤
      (∑ u ∈ V''_ball, w_sub u * (2 * S.ρL u) ^ 2) +
      (∑ u ∈ P_small_top, w_sub u * (2 * S.ρL u) ^ 2) +
      (∑ u ∈ P_big_top, w_sub u * (2 * S.ρL u) ^ 2) := by
    change ∑ u ∈ V''_ball ∪ P_small_top ∪ P_big_top, _ ≤ _; linarith only [hun1, hun2, hnn1, hnn2]
  have hnum : (8 * (65536 : ℝ) ^ ((2 : ℝ) / 3) + 8 * (32768 : ℝ) ^ ((2 : ℝ) / 3) +
      8 * (4194304 : ℝ) ^ ((2 : ℝ) / 3)) ≤ 300000 := by linarith only [h65536, h32768, h4194304]
  have hmul := mul_le_mul_of_nonneg_right hnum (le_of_lt hn13_pos)
  linarith only [htot, hb1, hb2, hb3, hmul]

open Classical in
/-- **Subcase 3A (`∑_{u ∈ V''} μ u * ψ_big u ≤ 1 / 10`)**:
uses `F(u) = φ_big(u) • g_small(u)` with `Var_μ(F) ≥ 9/25` and Lemma C + Lemma B + `S.ball_pack`. -/
private lemma ms3_subcase3A {k n : ℕ} (hn : 4 ≤ n) (hkn : k ≤ n)
    {Γ' : SimpleGraph (Fin k)} [DecidableRel Γ'.Adj]
    {isBall : Fin k → Bool} {c : Fin k → EuclideanSpace ℝ (Fin 3)} {r : Fin k → ℝ}
    (hadj : ∀ u v, Γ'.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    {V'' : Finset (Fin k)} {μ : ProbMeasure k}
    (S : LightCapSetup Γ' isBall c r V'' μ)
    (hV''_mass : 11 / 12 < μ.measure V'')
    {w_sub : Fin k → ℝ} (hw_sub : ∀ i, 0 < w_sub i)
    (hw_deg : ∀ (U : Finset (Fin k)) (u : Fin k), u ∈ U →
      w_sub u ≤ 2 * (degPlusOneIn Γ' U u) ^ (-(2 : ℝ) / 3))
    (hV''_out : ∑ u ∈ V''ᶜ, w_sub u ≤ (2 * ms3eps1 ^ (-(2 : ℝ) / 3) + 32) * (n : ℝ) ^ ((1 : ℝ) / 3))
    (hpsi_small :
      let P_big : Finset (Fin k) := ms3Big S
      let a : Fin k → ℝ := fun z => (degPlusOneIn Γ' V'' z)⁻¹
      let P_big_top : Finset (Fin k) := ms3LightTop S P_big
      ∑ u ∈ V'', μ u * (∑ z ∈ P_big_top.filter (fun z => u ∈ lightIn S z), a z) ≤ 1 / 10) :
    gammaInfty (bidirectedDigraph Γ') μ (vertexCostCapacities _ w_sub hw_sub) ≤
      mixedSphere3ExactSubConst * (n : ℝ) ^ ((1 : ℝ) / 3) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn13_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
  let a : Fin k → ℝ := fun z => (degPlusOneIn Γ' V'' z)⁻¹
  have ha_nn : ∀ z, 0 ≤ a z := fun z => inv_nonneg.mpr (le_of_lt (degPlusOneIn_pos Γ' V'' z))
  let P_small : Finset (Fin k) := ms3Small S
  let P_small_top : Finset (Fin k) := ms3LightTop S P_small
  let P_big : Finset (Fin k) := ms3Big S
  let P_big_top : Finset (Fin k) := ms3LightTop S P_big
  have hPsm_sph : ∀ z ∈ P_small, z ∈ V'' ∧ isBall z = false := fun z hz => by
    unfold P_small ms3Small at hz
    exact ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.1⟩
  have hPbg_sph : ∀ z ∈ P_big, z ∈ V'' ∧ isBall z = false := fun z hz => by
    unfold P_big ms3Big at hz
    exact ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.1⟩
  obtain ⟨hply_sm, hpack_sm_sharp, _⟩ := ms3_lightCap_top_bounds S P_small hPsm_sph
  obtain ⟨hply_bg, hpack_bg_sharp, hpack_bg_full⟩ := ms3_lightCap_top_bounds S P_big hPbg_sph
  have hPsm_top_sub : P_small_top ⊆ P_small := Finset.filter_subset _ _
  have hPbg_top_sub : P_big_top ⊆ P_big := Finset.filter_subset _ _
  -- Packing bounds: `∑_{P_small_top} a ρ^3 ≤ 32768`, `∑_{P_big_top} a ≤ ms3Cbig`.
  have hpack_sm_rho : ∑ z ∈ P_small_top, a z * (S.ρL z) ^ 3 ≤ 32768 := by
    refine le_trans ?_ hpack_sm_sharp
    exact le_of_eq (Finset.sum_congr rfl fun z hz => by
      have hzsm := hPsm_top_sub hz
      unfold P_small ms3Small at hzsm
      have hrho : S.ρL z ≤ 1 / 4 := (Finset.mem_filter.mp hzsm).2.2
      rw [min_eq_left (by linarith)])
  have hsum_bg_le : ∑ z ∈ P_big_top, a z ≤ ms3Cbig := by
    have hlow : (1 / 64 : ℝ) * ∑ z ∈ P_big_top, a z ≤
        ∑ z ∈ P_big_top, a z * (min (S.ρL z) 1) ^ 3 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      have hzbg := hPbg_top_sub hz
      unfold P_big ms3Big at hzbg
      have hrho : 1 / 4 < S.ρL z := (Finset.mem_filter.mp hzbg).2.2
      have hmin : (1 / 4 : ℝ) ≤ min (S.ρL z) 1 := le_min (le_of_lt hrho) (by norm_num)
      have hpow : (1 / 64 : ℝ) ≤ (min (S.ρL z) 1) ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) hmin 3; norm_num at this; exact this
      have := mul_le_mul_of_nonneg_left hpow (ha_nn z); linarith
    unfold ms3Cbig; linarith
  -- Lemma C water-filling embedding on `P_small_top`.
  obtain ⟨g_small, w0, hw0_b, hg_prop, hw0_kill, hg_edge⟩ := waterfill_small_embed_exists hadj S
  -- Cutoff `φ_big` killing `P_big \ P_big_top`.
  let ψ_big : Fin k → ℝ := fun u =>
    if u ∈ V'' then ∑ z ∈ P_big_top.filter (fun z => u ∈ lightIn S z), a z else 0
  let φ_big : Fin k → ℝ := fun u => if u ∈ V'' then max 0 (1 - ψ_big u) else 0
  let F : Fin k → EuclideanSpace ℝ (Fin 4) := fun u =>
    if u ∈ V'' then φ_big u • g_small u else 0
  have hφ_bounds : ∀ u, 0 ≤ φ_big u ∧ φ_big u ≤ 1 := fun u => by
    dsimp only [φ_big]
    split_ifs with hu
    · have hpsi_nn : 0 ≤ ψ_big u := by
        dsimp only [ψ_big]; rw [if_pos hu]; exact Finset.sum_nonneg fun z _ => ha_nn z
      exact ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hF_norm : ∀ u, ‖F u‖ ≤ 1 := fun u => by
    dsimp only [F]; split_ifs with hu
    · rw [norm_smul, Real.norm_of_nonneg (hφ_bounds u).1]
      calc φ_big u * ‖g_small u‖ ≤ 1 * 1 :=
            mul_le_mul (hφ_bounds u).2 (hg_prop u hu).1 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · simp
  -- `u ∈ P_big \ P_big_top → φ_big u = 0` (same minimal-ancestor argument as Lemma C!).
  have hφ_kill_big : ∀ u ∈ P_big, u ∉ P_big_top → φ_big u = 0 := by
    intro u hu_bg hu_ntop
    let BadAnc : Finset (Fin k) :=
      (P_big \ P_big_top).filter (fun w =>
        w = u ∨ ∃ (hw : w ∈ V'' ∧ isBall w = false) (hu : u ∈ V'' ∧ isBall u = false),
          S.ltCap ⟨w, hw⟩ ⟨u, hu⟩)
    have hBad_ne : BadAnc.Nonempty :=
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hu_bg, hu_ntop⟩, Or.inl rfl⟩⟩
    obtain ⟨u0, hu0_mem, hu0_max⟩ := BadAnc.exists_max_image S.ρL hBad_ne
    have hu0_bg : u0 ∈ P_big := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu0_mem).1).1
    have hu0_ntop : u0 ∉ P_big_top := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu0_mem).1).2
    have hu0_rel := (Finset.mem_filter.mp hu0_mem).2
    have hu0_v : u0 ∈ V'' ∧ isBall u0 = false := hPbg_sph u0 hu0_bg
    have hu_v : u ∈ V'' ∧ isBall u = false := hPbg_sph u hu_bg
    let Anc0 : Finset (Fin k) :=
      P_big.filter (fun w =>
        ∃ (hw : w ∈ V'' ∧ isBall w = false) (hz : u0 ∈ V'' ∧ isBall u0 = false),
          S.ltCap ⟨w, hw⟩ ⟨u0, hz⟩)
    have hAnc0_ge1 : 1 ≤ ∑ w ∈ Anc0, a w := by
      by_contra hlt; push Not at hlt
      exact hu0_ntop (Finset.mem_filter.mpr ⟨hu0_bg, hlt⟩)
    have hAnc0_sub : Anc0 ⊆ P_big_top.filter (fun w => u ∈ lightIn S w) := by
      intro w hw_anc
      obtain ⟨hw_bg, ⟨hw_v, hu0_v', hlt_wu0⟩⟩ := Finset.mem_filter.mp hw_anc
      have hlt_wu : S.ltCap ⟨w, hw_v⟩ ⟨u, hu_v⟩ := by
        rcases hu0_rel with rfl | ⟨_, _, hlt_u0u⟩
        · exact hlt_wu0
        · exact S.ltCap_trans ⟨w, hw_v⟩ ⟨u0, hu0_v⟩ ⟨u, hu_v⟩ hlt_wu0 hlt_u0u
      have hw_top : w ∈ P_big_top := by
        by_contra hw_ntop
        have hw_bad : w ∈ BadAnc := Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hw_bg, hw_ntop⟩, Or.inr ⟨hw_v, hu_v, hlt_wu⟩⟩
        have hle := hu0_max w hw_bad
        have hgt := S.ltCap_radius_lt ⟨w, hw_v⟩ ⟨u0, hu0_v'⟩ hlt_wu0
        linarith
      exact Finset.mem_filter.mpr ⟨hw_top, ltCap_mem_lightIn hadj S ⟨w, hw_v⟩ ⟨u, hu_v⟩ hlt_wu⟩
    have hpsi_ge1 : 1 ≤ ψ_big u := by
      dsimp only [ψ_big]; rw [if_pos hu_v.1]
      exact hAnc0_ge1.trans (Finset.sum_le_sum_of_subset_of_nonneg hAnc0_sub fun w _ _ => ha_nn w)
    dsimp only [φ_big]; rw [if_pos hu_v.1, max_eq_left (by linarith)]
  -- Variance lower bound: `Var_μ(F) ≥ 9 / 25` via `ms3_subcase3A_var`.
  have hvar : (9 / 25 : ℝ) ≤ ∑ i : Fin k, μ i * ‖F i - ∑ u : Fin k, μ u • F u‖ ^ 2 :=
    ms3_subcase3A_var S hV''_mass g_small hg_prop ψ_big φ_big (fun u => (hφ_bounds u).1)
      (fun u hu => by dsimp only [φ_big]; rw [if_pos hu]; exact le_max_right _ _)
      (by
        calc ∑ u ∈ V'', μ u * ψ_big u
            = ∑ u ∈ V'', μ u * (∑ z ∈ P_big_top.filter (fun z => u ∈ lightIn S z), a z) :=
              Finset.sum_congr rfl fun u hu => by dsimp only [ψ_big]; rw [if_pos hu]
          _ ≤ 1 / 10 := hpsi_small)
  -- Dual vertex function `y3A` covering every edge of `Γ'`.
  let V''_ball : Finset (Fin k) := V''.filter (fun u => isBall u = true)
  let ActiveSelf : Finset (Fin k) := V''_ball ∪ P_small_top ∪ P_big_top
  let y_self : Fin k → ℝ := fun u => if u ∈ ActiveSelf then (2 * S.ρL u) ^ 2 else 0
  let y_big : Fin k → ℝ := jumpDual Γ' V'' P_big_top (fun _ => 1) 4
  let y_sm : Fin k → ℝ := jumpDual Γ' V'' P_small_top S.ρL 4
  let y3A : Fin k → ℝ := fun u =>
    (if u ∉ V'' then (4 : ℝ) else 0) + 6 * y_big u + 6 * y_self u + 24 * y_sm u
  have hy_nn : ∀ u, 0 ≤ y3A u := fun u => by
    have h1 : 0 ≤ (if u ∉ V'' then (4 : ℝ) else 0) := by split_ifs <;> norm_num
    have h2 : 0 ≤ y_big u := jumpDual_nonneg Γ' V'' P_big_top _ (by norm_num) u
    have h3 : 0 ≤ y_self u := by dsimp only [y_self]; split_ifs <;> positivity
    have h4 : 0 ≤ y_sm u := jumpDual_nonneg Γ' V'' P_small_top _ (by norm_num) u
    dsimp only [y3A]; linarith
  have hy_edge : ∀ u v, Γ'.Adj u v → ‖F u - F v‖ ^ 2 ≤ y3A u + y3A v := by
    intro u v huv
    have hnn_b_u : 0 ≤ y_big u := jumpDual_nonneg Γ' V'' P_big_top _ (by norm_num) u
    have hnn_b_v : 0 ≤ y_big v := jumpDual_nonneg Γ' V'' P_big_top _ (by norm_num) v
    have hnn_s_u : 0 ≤ y_self u := by dsimp only [y_self]; split_ifs <;> positivity
    have hnn_s_v : 0 ≤ y_self v := by dsimp only [y_self]; split_ifs <;> positivity
    have hnn_m_u : 0 ≤ y_sm u := jumpDual_nonneg Γ' V'' P_small_top _ (by norm_num) u
    have hnn_m_v : 0 ≤ y_sm v := jumpDual_nonneg Γ' V'' P_small_top _ (by norm_num) v
    by_cases huV : u ∈ V''
    · by_cases hvV : v ∈ V''
      · -- Both `u, v ∈ V''`: apply the `min (φ_big u) (φ_big v)` splitting identity!
        have hF_split : ‖F u - F v‖ ≤
            |φ_big u - φ_big v| + min (φ_big u) (φ_big v) * ‖g_small u - g_small v‖ := by
          dsimp only [F]; rw [if_pos huV, if_pos hvV]
          rcases le_total (φ_big u) (φ_big v) with hle | hle
          · rw [min_eq_left hle]
            have hid : φ_big u • g_small u - φ_big v • g_small v =
                (φ_big u - φ_big v) • g_small v + φ_big u • (g_small u - g_small v) := by
              rw [sub_smul, smul_sub]; abel
            rw [hid]
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul, Real.norm_eq_abs]
              calc |φ_big u - φ_big v| * ‖g_small v‖ ≤ |φ_big u - φ_big v| * 1 :=
                    mul_le_mul_of_nonneg_left (hg_prop v hvV).1 (abs_nonneg _)
                _ = |φ_big u - φ_big v| := mul_one _
            · rw [norm_smul, Real.norm_of_nonneg (hφ_bounds u).1]
          · rw [min_eq_right hle]
            have hid : φ_big u • g_small u - φ_big v • g_small v =
                (φ_big u - φ_big v) • g_small u + φ_big v • (g_small u - g_small v) := by
              rw [sub_smul, smul_sub]; abel
            rw [hid]
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul, Real.norm_eq_abs]
              calc |φ_big u - φ_big v| * ‖g_small u‖ ≤ |φ_big u - φ_big v| * 1 :=
                    mul_le_mul_of_nonneg_left (hg_prop u huV).1 (abs_nonneg _)
                _ = |φ_big u - φ_big v| := mul_one _
            · rw [norm_smul, Real.norm_of_nonneg (hφ_bounds v).1]
        -- Bound `|φ_big u - φ_big v| ≤ B_uv + B_vu`.
        let BuvSet : Finset (Fin k) := P_big_top.filter (fun z => u ∈ lightIn S z ∧ v ∉ lightIn S z)
        let BvuSet : Finset (Fin k) := P_big_top.filter (fun z => v ∈ lightIn S z ∧ u ∉ lightIn S z)
        set B_uv : ℝ := ∑ z ∈ BuvSet, a z
        set B_vu : ℝ := ∑ z ∈ BvuSet, a z
        have hφ_lip : |φ_big u - φ_big v| ≤ B_uv + B_vu := by
          have h1 : |φ_big u - φ_big v| ≤ |ψ_big u - ψ_big v| := by
            dsimp only [φ_big]; rw [if_pos huV, if_pos hvV]
            rcases le_total (1 - ψ_big u) 0 with hu0 | hu0 <;>
              rcases le_total (1 - ψ_big v) 0 with hv0 | hv0
            · rw [max_eq_left hu0, max_eq_left hv0, sub_self, abs_zero]; exact abs_nonneg _
            · rw [max_eq_left hu0, max_eq_right hv0, abs_le]
              constructor <;> linarith [le_abs_self (ψ_big u - ψ_big v), neg_abs_le (ψ_big u - ψ_big v)]
            · rw [max_eq_right hu0, max_eq_left hv0, abs_le]
              constructor <;> linarith [le_abs_self (ψ_big u - ψ_big v), neg_abs_le (ψ_big u - ψ_big v)]
            · rw [max_eq_right hu0, max_eq_right hv0]
              have : (1 - ψ_big u) - (1 - ψ_big v) = -(ψ_big u - ψ_big v) := by ring
              rw [this, abs_neg]
          refine h1.trans ?_
          dsimp only [ψ_big]; rw [if_pos huV, if_pos hvV]
          have hdiff : (∑ z ∈ P_big_top.filter (fun z => u ∈ lightIn S z), a z) -
              (∑ z ∈ P_big_top.filter (fun z => v ∈ lightIn S z), a z) = B_uv - B_vu := by
            have hA : ∑ z ∈ P_big_top.filter (fun z => u ∈ lightIn S z), a z =
                ∑ z ∈ P_big_top, if u ∈ lightIn S z then a z else 0 := Finset.sum_filter _ _
            have hB : ∑ z ∈ P_big_top.filter (fun z => v ∈ lightIn S z), a z =
                ∑ z ∈ P_big_top, if v ∈ lightIn S z then a z else 0 := Finset.sum_filter _ _
            have hC : B_uv = ∑ z ∈ P_big_top, if u ∈ lightIn S z ∧ v ∉ lightIn S z then a z else 0 :=
              Finset.sum_filter _ _
            have hD : B_vu = ∑ z ∈ P_big_top, if v ∈ lightIn S z ∧ u ∉ lightIn S z then a z else 0 :=
              Finset.sum_filter _ _
            rw [hA, hB, hC, hD, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases h1 : u ∈ lightIn S z <;> by_cases h2 : v ∈ lightIn S z <;> simp [h1, h2]
          rw [hdiff]
          exact (abs_sub _ _).trans (by
            rw [abs_of_nonneg (Finset.sum_nonneg fun z _ => ha_nn z),
                abs_of_nonneg (Finset.sum_nonneg fun z _ => ha_nn z)])
        -- Bound `B_uv^2 ≤ y_big v` and `B_vu^2 ≤ y_big u`.
        have hPbg_top_V'' : P_big_top ⊆ V'' := fun z hz => (hPbg_sph z (Finset.mem_filter.mp hz).1).1
        have hBuv_sq : B_uv ^ 2 ≤ y_big v := by
          have h := holder3_edge_sq_le Γ' V'' P_big_top BuvSet v hPbg_top_V'' (fun _ => zero_le_one)
            (Finset.filter_subset _ _)
            (fun z hz =>
              let hz_sph := hPbg_sph z (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
              lightIn_edge_boundary hadj S hz_sph.1 hz_sph.2 (Finset.mem_filter.mp hz).2.1
                hvV (Finset.mem_filter.mp hz).2.2 huv)
            (by norm_num)
            (hply_bg (S.f0 u) (S.f0_norm u) BuvSet (Finset.filter_subset _ _)
              fun z hz => (Finset.mem_filter.mp (Finset.mem_filter.mp hz).2.1).2.2.2)
          simpa [y_big, jumpDual, hvV, a, B_uv] using h
        have hBvu_sq : B_vu ^ 2 ≤ y_big u := by
          have h := holder3_edge_sq_le Γ' V'' P_big_top BvuSet u hPbg_top_V'' (fun _ => zero_le_one)
            (Finset.filter_subset _ _)
            (fun z hz =>
              let hz_sph := hPbg_sph z (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
              lightIn_edge_boundary hadj S hz_sph.1 hz_sph.2 (Finset.mem_filter.mp hz).2.1
                huV (Finset.mem_filter.mp hz).2.2 huv.symm)
            (by norm_num)
            (hply_bg (S.f0 v) (S.f0_norm v) BvuSet (Finset.filter_subset _ _)
              fun z hz => (Finset.mem_filter.mp (Finset.mem_filter.mp hz).2.1).2.2.2)
          simpa [y_big, jumpDual, huV, a, B_vu] using h
        -- Bound `min (φ_big u) (φ_big v) * ‖g_small u - g_small v‖`.
        let SuvSet : Finset (Fin k) := P_small_top.filter (fun z => u ∈ lightIn S z ∧ v ∉ lightIn S z)
        let SvuSet : Finset (Fin k) := P_small_top.filter (fun z => v ∈ lightIn S z ∧ u ∉ lightIn S z)
        set S_uv : ℝ := ∑ z ∈ SuvSet, a z * S.ρL z
        set S_vu : ℝ := ∑ z ∈ SvuSet, a z * S.ρL z
        have hPsm_top_V'' : P_small_top ⊆ V'' := fun z hz => (hPsm_sph z (Finset.mem_filter.mp hz).1).1
        have hSuv_sq : S_uv ^ 2 ≤ y_sm v := by
          have h := holder3_edge_sq_le Γ' V'' P_small_top SuvSet v hPsm_top_V''
            (fun z => le_of_lt (S.ρL_pos z)) (Finset.filter_subset _ _)
            (fun z hz =>
              let hz_sph := hPsm_sph z (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
              lightIn_edge_boundary hadj S hz_sph.1 hz_sph.2 (Finset.mem_filter.mp hz).2.1
                hvV (Finset.mem_filter.mp hz).2.2 huv)
            (by norm_num)
            (hply_sm (S.f0 u) (S.f0_norm u) SuvSet (Finset.filter_subset _ _)
              fun z hz => (Finset.mem_filter.mp (Finset.mem_filter.mp hz).2.1).2.2.2)
          simpa [y_sm, jumpDual, hvV, a, S_uv] using h
        have hSvu_sq : S_vu ^ 2 ≤ y_sm u := by
          have h := holder3_edge_sq_le Γ' V'' P_small_top SvuSet u hPsm_top_V''
            (fun z => le_of_lt (S.ρL_pos z)) (Finset.filter_subset _ _)
            (fun z hz =>
              let hz_sph := hPsm_sph z (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
              lightIn_edge_boundary hadj S hz_sph.1 hz_sph.2 (Finset.mem_filter.mp hz).2.1
                huV (Finset.mem_filter.mp hz).2.2 huv.symm)
            (by norm_num)
            (hply_sm (S.f0 v) (S.f0_norm v) SvuSet (Finset.filter_subset _ _)
              fun z hz => (Finset.mem_filter.mp (Finset.mem_filter.mp hz).2.1).2.2.2)
          simpa [y_sm, jumpDual, huV, a, S_vu] using h
        have hmin_term :
            min (φ_big u) (φ_big v) * ‖g_small u - g_small v‖ ≤
              (if u ∈ ActiveSelf then 2 * S.ρL u else 0) +
              (if v ∈ ActiveSelf then 2 * S.ρL v else 0) + 2 * S_uv + 2 * S_vu := by
          by_cases hkill : (u ∈ P_big ∧ u ∉ P_big_top) ∨ (v ∈ P_big ∧ v ∉ P_big_top)
          · have hmin0 : min (φ_big u) (φ_big v) = 0 := by
              rcases hkill with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [hφ_kill_big u h1 h2, min_eq_left (hφ_bounds v).1]
              · rw [hφ_kill_big v h1 h2, min_eq_right (hφ_bounds u).1]
            rw [hmin0, zero_mul]
            have h1 : 0 ≤ (if u ∈ ActiveSelf then 2 * S.ρL u else 0) := by
              split_ifs; linarith [S.ρL_pos u]; rfl
            have h2 : 0 ≤ (if v ∈ ActiveSelf then 2 * S.ρL v else 0) := by
              split_ifs; linarith [S.ρL_pos v]; rfl
            have h3 : 0 ≤ S_uv := Finset.sum_nonneg fun z _ => mul_nonneg (ha_nn z) (le_of_lt (S.ρL_pos z))
            have h4 : 0 ≤ S_vu := Finset.sum_nonneg fun z _ => mul_nonneg (ha_nn z) (le_of_lt (S.ρL_pos z))
            linarith
          · push Not at hkill
            have hmin_le1 : min (φ_big u) (φ_big v) ≤ 1 :=
              (min_le_left _ _).trans (hφ_bounds u).2
            have h1 : min (φ_big u) (φ_big v) * ‖g_small u - g_small v‖ ≤ ‖g_small u - g_small v‖ :=
              (mul_le_mul_of_nonneg_right hmin_le1 (norm_nonneg _)).trans_eq (one_mul _)
            have h2 := hg_edge u huV v hvV huv
            have hw_u : w0 u * (2 * S.ρL u) ≤ if u ∈ ActiveSelf then 2 * S.ρL u else 0 := by
              by_cases huA : u ∈ ActiveSelf
              · rw [if_pos huA]
                exact (mul_le_mul_of_nonneg_right (hw0_b u).2 (by linarith only [S.ρL_pos u])).trans_eq (one_mul _)
              · rw [if_neg huA]
                have hu_sph : isBall u = false := by
                  cases hb : isBall u
                  · rfl
                  · exfalso; exact huA (Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_filter.mpr ⟨huV, hb⟩)))
                have hu_sm : u ∈ P_small := by
                  unfold P_small ms3Small
                  refine Finset.mem_filter.mpr ⟨huV, hu_sph, ?_⟩
                  by_contra hgt; push Not at hgt
                  have hu_bg : u ∈ P_big := by
                    unfold P_big ms3Big; exact Finset.mem_filter.mpr ⟨huV, hu_sph, hgt⟩
                  exact huA (Finset.mem_union_right _ (hkill.1 hu_bg))
                have hu_ntop : u ∉ P_small_top := fun h =>
                  huA (Finset.mem_union_left _ (Finset.mem_union_right _ h))
                rw [hw0_kill u hu_sm hu_ntop, zero_mul]
            have hw_v : w0 v * (2 * S.ρL v) ≤ if v ∈ ActiveSelf then 2 * S.ρL v else 0 := by
              by_cases hvA : v ∈ ActiveSelf
              · rw [if_pos hvA]
                exact (mul_le_mul_of_nonneg_right (hw0_b v).2 (by linarith only [S.ρL_pos v])).trans_eq (one_mul _)
              · rw [if_neg hvA]
                have hv_sph : isBall v = false := by
                  cases hb : isBall v
                  · rfl
                  · exfalso; exact hvA (Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_filter.mpr ⟨hvV, hb⟩)))
                have hv_sm : v ∈ P_small := by
                  unfold P_small ms3Small
                  refine Finset.mem_filter.mpr ⟨hvV, hv_sph, ?_⟩
                  by_contra hgt; push Not at hgt
                  have hv_bg : v ∈ P_big := by
                    unfold P_big ms3Big; exact Finset.mem_filter.mpr ⟨hvV, hv_sph, hgt⟩
                  exact hvA (Finset.mem_union_right _ (hkill.2 hv_bg))
                have hv_ntop : v ∉ P_small_top := fun h =>
                  hvA (Finset.mem_union_left _ (Finset.mem_union_right _ h))
                rw [hw0_kill v hv_sm hv_ntop, zero_mul]
            linarith only [h1, h2, hw_u, hw_v]
        -- Combine 6 terms by 6-term Cauchy–Schwarz `(∑_{i=1}^6 t_i)^2 ≤ 6 ∑ t_i^2`.
        set t1 : ℝ := B_uv
        set t2 : ℝ := B_vu
        set t3 : ℝ := if u ∈ ActiveSelf then 2 * S.ρL u else 0
        set t4 : ℝ := if v ∈ ActiveSelf then 2 * S.ρL v else 0
        set t5 : ℝ := 2 * S_uv
        set t6 : ℝ := 2 * S_vu
        have hsum_le : ‖F u - F v‖ ≤ t1 + t2 + t3 + t4 + t5 + t6 := by
          linarith only [hF_split, hφ_lip, hmin_term]
        have hsq6 : (t1 + t2 + t3 + t4 + t5 + t6) ^ 2 ≤
            6 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2 + t4 ^ 2 + t5 ^ 2 + t6 ^ 2) :=
          sq_sum6_le t1 t2 t3 t4 t5 t6
        have ht3_sq : t3 ^ 2 = y_self u := by dsimp only [t3, y_self]; split_ifs <;> ring
        have ht4_sq : t4 ^ 2 = y_self v := by dsimp only [t4, y_self]; split_ifs <;> ring
        have hnorm_sq : ‖F u - F v‖ ^ 2 ≤ (t1 + t2 + t3 + t4 + t5 + t6) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
        have ht5_sq : t5 ^ 2 ≤ 4 * y_sm v := by dsimp only [t5]; linarith only [hSuv_sq]
        have ht6_sq : t6 ^ 2 ≤ 4 * y_sm u := by dsimp only [t6]; linarith only [hSvu_sq]
        dsimp only [y3A]
        rw [if_neg (not_not.mpr huV), if_neg (not_not.mpr hvV)]
        linarith only [hnorm_sq, hsq6, hBuv_sq, hBvu_sq, ht3_sq, ht4_sq, ht5_sq, ht6_sq]
      · have hnorm2 : ‖F u - F v‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith only [hF_norm u, hF_norm v])
        have hsq : ‖F u - F v‖ ^ 2 ≤ 4 :=
          (pow_le_pow_left₀ (norm_nonneg _) hnorm2 2).trans_eq (by norm_num)
        dsimp only [y3A]; rw [if_pos hvV]; split_ifs <;>
          linarith only [hsq, hnn_b_u, hnn_b_v, hnn_s_u, hnn_s_v, hnn_m_u, hnn_m_v]
    · have hnorm2 : ‖F u - F v‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith only [hF_norm u, hF_norm v])
      have hsq : ‖F u - F v‖ ^ 2 ≤ 4 :=
        (pow_le_pow_left₀ (norm_nonneg _) hnorm2 2).trans_eq (by norm_num)
      dsimp only [y3A]; rw [if_pos huV]; split_ifs <;>
        linarith only [hsq, hnn_b_u, hnn_b_v, hnn_s_u, hnn_s_v, hnn_m_u, hnn_m_v]
  -- Bound total vertex-weighted dual cost `∑ w_sub * y3A`.
  have h4_13 : (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
    have : (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ (8 : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have h8 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hcost_big : ∑ u : Fin k, w_sub u * y_big u ≤
      4 * ms3Cbig ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 := holder3_jump_cost_le hkn Γ' V'' P_big_top (hw_deg V'') (fun _ => zero_le_one) (by norm_num : (0 : ℝ) ≤ 4)
    have hsum : ∑ z ∈ P_big_top, (degPlusOneIn Γ' V'' z)⁻¹ * (1 : ℝ) ^ 3 ≤ ms3Cbig := by
      simpa [a] using hsum_bg_le
    have hbg_nn : 0 ≤ ∑ z ∈ P_big_top, (degPlusOneIn Γ' V'' z)⁻¹ * (1 : ℝ) ^ 3 :=
      Finset.sum_nonneg fun z _ => mul_nonneg (inv_nonneg.mpr (le_of_lt (degPlusOneIn_pos Γ' V'' z))) (by norm_num)
    have hrpow : (∑ z ∈ P_big_top, (degPlusOneIn Γ' V'' z)⁻¹ * (1 : ℝ) ^ 3) ^ ((2 : ℝ) / 3) ≤
        ms3Cbig ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow hbg_nn hsum (by norm_num)
    have hnn1 : 0 ≤ (∑ z ∈ P_big_top, (degPlusOneIn Γ' V'' z)⁻¹ * (1 : ℝ) ^ 3) ^ ((2 : ℝ) / 3) :=
      Real.rpow_nonneg hbg_nn _
    have hprod : 2 * (4 : ℝ) ^ ((1 : ℝ) / 3) *
        (∑ z ∈ P_big_top, (degPlusOneIn Γ' V'' z)⁻¹ * (1 : ℝ) ^ 3) ^ ((2 : ℝ) / 3) ≤
        4 * ms3Cbig ^ ((2 : ℝ) / 3) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left h4_13 (by norm_num)) hrpow hnn1 (by norm_num)).trans_eq
        (by ring)
    exact h1.trans (mul_le_mul_of_nonneg_right hprod (le_of_lt hn13_pos))
  have hcost_sm : ∑ u : Fin k, w_sub u * y_sm u ≤ 4096 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 := holder3_jump_cost_le hkn Γ' V'' P_small_top (hw_deg V'')
      (fun z => le_of_lt (S.ρL_pos z)) (by norm_num : (0 : ℝ) ≤ 4)
    have h32768 : (32768 : ℝ) ^ ((2 : ℝ) / 3) = 1024 := by
      rw [show (32768 : ℝ) = (32 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    have hsm_nn : 0 ≤ ∑ z ∈ P_small_top, (degPlusOneIn Γ' V'' z)⁻¹ * (S.ρL z) ^ 3 :=
      Finset.sum_nonneg fun z _ => mul_nonneg (inv_nonneg.mpr (le_of_lt (degPlusOneIn_pos Γ' V'' z)))
        (pow_nonneg (le_of_lt (S.ρL_pos z)) 3)
    have hrpow : (∑ z ∈ P_small_top, (degPlusOneIn Γ' V'' z)⁻¹ * (S.ρL z) ^ 3) ^ ((2 : ℝ) / 3) ≤ 1024 :=
      (Real.rpow_le_rpow hsm_nn hpack_sm_rho (by norm_num)).trans_eq h32768
    have hnn1 : 0 ≤ (∑ z ∈ P_small_top, (degPlusOneIn Γ' V'' z)⁻¹ * (S.ρL z) ^ 3) ^ ((2 : ℝ) / 3) :=
      Real.rpow_nonneg hsm_nn _
    have hprod : 2 * (4 : ℝ) ^ ((1 : ℝ) / 3) *
        (∑ z ∈ P_small_top, (degPlusOneIn Γ' V'' z)⁻¹ * (S.ρL z) ^ 3) ^ ((2 : ℝ) / 3) ≤ 4096 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left h4_13 (by norm_num)) hrpow hnn1 (by norm_num)).trans_eq
        (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right hprod (le_of_lt hn13_pos))
  have hcost_self : ∑ u : Fin k, w_sub u * y_self u ≤ 300000 * (n : ℝ) ^ ((1 : ℝ) / 3) :=
    ms3_subcase3A_selfCost hn hkn S hw_sub (hw_deg V'') hpack_sm_rho hpack_bg_full
  have hcost_tot : ∑ u : Fin k, w_sub u * y3A u ≤
      (32 * ms3eps1 ^ (-(2 : ℝ) / 3) + 24 * ms3Cbig ^ ((2 : ℝ) / 3) + 2000000) *
        (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have hsplit : ∑ u : Fin k, w_sub u * y3A u =
        4 * (∑ u ∈ V''ᶜ, w_sub u) +
        6 * (∑ u : Fin k, w_sub u * y_big u) +
        6 * (∑ u : Fin k, w_sub u * y_self u) +
        24 * (∑ u : Fin k, w_sub u * y_sm u) := by
      have h1 : ∑ u : Fin k, w_sub u * y3A u =
          (∑ u : Fin k, w_sub u * (if u ∉ V'' then (4 : ℝ) else 0)) +
          6 * (∑ u : Fin k, w_sub u * y_big u) +
          6 * (∑ u : Fin k, w_sub u * y_self u) +
          24 * (∑ u : Fin k, w_sub u * y_sm u) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => by dsimp only [y3A]; ring
      rw [h1]; congr 3
      have h2 : ∑ u : Fin k, w_sub u * (if u ∉ V'' then (4 : ℝ) else 0) =
          ∑ u : Fin k, if u ∉ V'' then 4 * w_sub u else 0 :=
        Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
      rw [h2, ← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u; simp
    rw [hsplit]
    have hnn_e : 0 ≤ ms3eps1 ^ (-(2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt ms3eps1_pos) _) (le_of_lt hn13_pos)
    linarith only [hV''_out, hcost_big, hcost_self, hcost_sm, hnn_e, hn13_pos]
  have hgam := gammaInfty_le_of_euc_dualPair Γ' μ hw_sub F y3A hy_nn hy_edge (by norm_num) hvar
  have hfac : (50 / 9 : ℝ) ≤ 10000 * (ms3Kpack : ℝ) ^ 2 / ms3c0 := by
    rw [le_div_iff₀ ms3c0_pos]
    have hK2 : (1 : ℝ) ≤ (ms3Kpack : ℝ) ^ 2 := by nlinarith [ms3Kpack_ge1]
    nlinarith [ms3c0_lt]
  have hinner_nn : 0 ≤ (32 * ms3eps1 ^ (-(2 : ℝ) / 3) + 24 * ms3Cbig ^ ((2 : ℝ) / 3) + 2000000) *
      (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have : 0 ≤ ms3eps1 ^ (-(2 : ℝ) / 3) := Real.rpow_nonneg (le_of_lt ms3eps1_pos) _
    have : 0 ≤ ms3Cbig ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (le_of_lt ms3Cbig_pos) _
    positivity
  have hstep : (2 * ∑ u : Fin k, w_sub u * y3A u) / (9 / 25 : ℝ) ≤
      (50 / 9 : ℝ) * ((32 * ms3eps1 ^ (-(2 : ℝ) / 3) + 24 * ms3Cbig ^ ((2 : ℝ) / 3) + 2000000) *
        (n : ℝ) ^ ((1 : ℝ) / 3)) := by linarith
  have hfinal := hstep.trans (mul_le_mul_of_nonneg_right hfac hinner_nn)
  refine hgam.trans (hfinal.trans_eq ?_)
  unfold mixedSphere3ExactSubConst; ring

open Classical in
/-- Helper for Subcase 3B: two-set variance lower bound `Var_μ(h) ≥ (3 / 32) * ms3c0 * W^2`. -/
private lemma ms3_subcase3B_var {k : ℕ} {Γ' : SimpleGraph (Fin k)} [DecidableRel Γ'.Adj]
    {isBall : Fin k → Bool} {c : Fin k → EuclideanSpace ℝ (Fin 3)} {r : Fin k → ℝ}
    {V'' : Finset (Fin k)} {μ : ProbMeasure k}
    (S : LightCapSetup Γ' isBall c r V'' μ)
    (Bstar : Finset (Fin k)) (zStar : Fin k)
    (hAstar_ge : ms3c0 ≤ μ.measure (lightIn S zStar))
    (hAstar_lt : μ.measure (lightIn S zStar) < 1 / 3)
    (hsymm_in : ∀ z ∈ Bstar, μ.measure (symmDiff (lightIn S z) (lightIn S zStar)) ≤ (5 / 16 : ℝ) * ms3c0) :
    let a : Fin k → ℝ := fun z => (degPlusOneIn Γ' V'' z)⁻¹
    let W : ℝ := ∑ z ∈ Bstar, a z
    let h : Fin k → ℝ := fun u =>
      if u ∈ V'' then ∑ z ∈ Bstar.filter (fun z => u ∈ lightIn S z), a z else 0
    (3 / 32 : ℝ) * ms3c0 * W ^ 2 ≤
      ∑ u : Fin k, μ u * (h u - ∑ v : Fin k, μ v * h v) ^ 2 := by
  classical
  intro a W h
  have ha_nn : ∀ z, 0 ≤ a z := fun z => inv_nonneg.mpr (le_of_lt (degPlusOneIn_pos Γ' V'' z))
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun z _ => ha_nn z
  let Astar : Finset (Fin k) := lightIn S zStar
  have hAstar_pos : 0 < μ.measure Astar := lt_of_lt_of_le ms3c0_pos hAstar_ge
  have hAstarc_ge : (2 / 3 : ℝ) ≤ μ.measure Astarᶜ := by
    have htot : μ.measure Astar + μ.measure Astarᶜ = 1 := by
      unfold ProbMeasure.measure; rw [Finset.sum_add_sum_compl, μ.sum_eq_one]
    linarith
  have hAstarc_pos : 0 < μ.measure Astarᶜ := by linarith
  have h2set := variance_ge_two_sets μ h Astar hAstar_pos hAstarc_pos
  dsimp only at h2set
  have hm1_ge : (11 / 16 : ℝ) * W ≤ (∑ u ∈ Astar, μ u * h u) / μ.measure Astar := by
    rw [le_div_iff₀ hAstar_pos]
    have hswap : ∑ u ∈ Astar, μ u * h u = ∑ z ∈ Bstar, a z * μ.measure (Astar ∩ lightIn S z) := by
      trans ∑ u ∈ Astar, ∑ z ∈ Bstar, if u ∈ lightIn S z then a z * μ u else 0
      · refine Finset.sum_congr rfl fun u hu => ?_
        have huV'' : u ∈ V'' := (Finset.mem_filter.mp hu).1
        dsimp only [h]; rw [if_pos huV'', Finset.mul_sum, ← Finset.sum_filter]
        exact Finset.sum_congr rfl fun z _ => mul_comm _ _
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        unfold ProbMeasure.measure
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext u; simp [Finset.mem_inter]
    rw [hswap]
    have hterm : ∀ z ∈ Bstar, (11 / 16 : ℝ) * μ.measure Astar ≤ μ.measure (Astar ∩ lightIn S z) := by
      intro z hz
      have hsub : Astar ⊆ (Astar ∩ lightIn S z) ∪ symmDiff (lightIn S z) Astar := by
        intro u hu
        by_cases huz : u ∈ lightIn S z
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huz⟩)
        · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inr ⟨hu, huz⟩))
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => le_of_lt (μ.pos u)
      have h2 := Finset.sum_union_inter (f := fun u => μ u)
        (s₁ := Astar ∩ lightIn S z) (s₂ := symmDiff (lightIn S z) Astar)
      have hnn : 0 ≤ ∑ u ∈ (Astar ∩ lightIn S z) ∩ symmDiff (lightIn S z) Astar, μ u :=
        Finset.sum_nonneg fun u _ => le_of_lt (μ.pos u)
      have hs := hsymm_in z hz
      unfold ProbMeasure.measure at hs hAstar_ge ⊢
      linarith
    calc (11 / 16 : ℝ) * W * μ.measure Astar
        = ∑ z ∈ Bstar, a z * ((11 / 16 : ℝ) * μ.measure Astar) := by
          dsimp only [W]; rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ ∑ z ∈ Bstar, a z * μ.measure (Astar ∩ lightIn S z) :=
          Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hterm z hz) (ha_nn z)
  have hm2_le : (∑ u ∈ Astarᶜ, μ u * h u) / μ.measure Astarᶜ ≤ (5 / 16 : ℝ) * W := by
    rw [div_le_iff₀ hAstarc_pos]
    have hswap : ∑ u ∈ Astarᶜ, μ u * h u = ∑ z ∈ Bstar, a z * μ.measure (lightIn S z \ Astar) := by
      trans ∑ u ∈ Astarᶜ, ∑ z ∈ Bstar, if u ∈ lightIn S z then a z * μ u else 0
      · refine Finset.sum_congr rfl fun u _ => ?_
        by_cases huV'' : u ∈ V''
        · dsimp only [h]; rw [if_pos huV'', Finset.mul_sum, ← Finset.sum_filter]
          exact Finset.sum_congr rfl fun z _ => mul_comm _ _
        · dsimp only [h]; rw [if_neg huV'', mul_zero]
          symm
          refine Finset.sum_eq_zero fun z _ => ?_
          have hnot : u ∉ lightIn S z := fun hm => huV'' (Finset.mem_filter.mp hm).1
          simp [hnot]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        unfold ProbMeasure.measure
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext u; simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_sdiff]; tauto
    rw [hswap]
    have hterm : ∀ z ∈ Bstar, μ.measure (lightIn S z \ Astar) ≤ (5 / 16 : ℝ) * μ.measure Astarᶜ := by
      intro z hz
      have hsub : lightIn S z \ Astar ⊆ symmDiff (lightIn S z) Astar := fun u hu =>
        Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hu))
      have h1 : μ.measure (lightIn S z \ Astar) ≤ μ.measure (symmDiff (lightIn S z) Astar) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => le_of_lt (μ.pos u)
      have hs := hsymm_in z hz
      have hc_lt : ms3c0 ≤ μ.measure Astarᶜ := by linarith [ms3c0_lt]
      linarith
    calc ∑ z ∈ Bstar, a z * μ.measure (lightIn S z \ Astar)
        ≤ ∑ z ∈ Bstar, a z * ((5 / 16 : ℝ) * μ.measure Astarᶜ) :=
          Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hterm z hz) (ha_nn z)
      _ = (5 / 16 : ℝ) * W * μ.measure Astarᶜ := by
          dsimp only [W]; rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ => by ring
  have hdiff_ge : (3 / 8 : ℝ) * W ≤
      (∑ u ∈ Astar, μ u * h u) / μ.measure Astar - (∑ u ∈ Astarᶜ, μ u * h u) / μ.measure Astarᶜ := by
    linarith
  have hsq : ((3 / 8 : ℝ) * W) ^ 2 ≤
      ((∑ u ∈ Astar, μ u * h u) / μ.measure Astar - (∑ u ∈ Astarᶜ, μ u * h u) / μ.measure Astarᶜ) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) hW_nn) hdiff_ge 2
  have hprod_ge : ms3c0 * (2 / 3 : ℝ) ≤ μ.measure Astar * μ.measure Astarᶜ :=
    mul_le_mul hAstar_ge hAstarc_ge (by norm_num) (le_of_lt hAstar_pos)
  have hstep := mul_le_mul hprod_ge hsq (sq_nonneg _) (mul_nonneg (le_of_lt hAstar_pos) (le_of_lt hAstarc_pos))
  linarith [show ms3c0 * (2 / 3 : ℝ) * ((3 / 8 : ℝ) * W) ^ 2 = (3 / 32 : ℝ) * ms3c0 * W ^ 2 by ring]

open Classical in
/-- **Subcase 3B (`1 / 10 < ∑_{u ∈ V''} μ u * ψ_big u`)**:
uses Lemma D (`openHalfSpace_heavy_bucket_exists`) to find a `δ`-bucket `B_* ⊆ P_heavy` with
`∑_{B_*} a ≥ 1 / (20 * ms3Kpack)`, then embeds via `h(u) = ∑_{z ∈ B_*, u ∈ lightIn S z} a z`
with `Var_μ(h) ≥ (3 / 32) * ms3c0 * W^2` and Lemma B dual cost `O(n^{1/3})`. -/
private lemma ms3_subcase3B {k n : ℕ} (hn : 4 ≤ n) (hkn : k ≤ n)
    {Γ' : SimpleGraph (Fin k)} [DecidableRel Γ'.Adj]
    {isBall : Fin k → Bool} {c : Fin k → EuclideanSpace ℝ (Fin 3)} {r : Fin k → ℝ}
    (hadj : ∀ u v, Γ'.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    {V'' : Finset (Fin k)} {μ : ProbMeasure k}
    (S : LightCapSetup Γ' isBall c r V'' μ)
    (hV''_nb : ∀ z ∈ V'', μ.measure (closedNbhdIn Γ' V'' z) ≤ ms3c0 / 8)
    {w_sub : Fin k → ℝ} (hw_sub : ∀ i, 0 < w_sub i)
    (hw_deg : ∀ (U : Finset (Fin k)) (u : Fin k), u ∈ U →
      w_sub u ≤ 2 * (degPlusOneIn Γ' U u) ^ (-(2 : ℝ) / 3))
    (hV''_out : ∑ u ∈ V''ᶜ, w_sub u ≤ (2 * ms3eps1 ^ (-(2 : ℝ) / 3) + 32) * (n : ℝ) ^ ((1 : ℝ) / 3))
    (hpsi_big :
      let P_big : Finset (Fin k) := ms3Big S
      let a : Fin k → ℝ := fun z => (degPlusOneIn Γ' V'' z)⁻¹
      let P_big_top : Finset (Fin k) := ms3LightTop S P_big
      1 / 10 < ∑ u ∈ V'', μ u * (∑ z ∈ P_big_top.filter (fun z => u ∈ lightIn S z), a z)) :
    gammaInfty (bidirectedDigraph Γ') μ (vertexCostCapacities _ w_sub hw_sub) ≤
      mixedSphere3ExactSubConst * (n : ℝ) ^ ((1 : ℝ) / 3) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn13_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
  let a : Fin k → ℝ := fun z => (degPlusOneIn Γ' V'' z)⁻¹
  have ha_nn : ∀ z, 0 ≤ a z := fun z => inv_nonneg.mpr (le_of_lt (degPlusOneIn_pos Γ' V'' z))
  let P_big : Finset (Fin k) := ms3Big S
  let P_big_top : Finset (Fin k) := ms3LightTop S P_big
  have hPbg_sph : ∀ z ∈ P_big, z ∈ V'' ∧ isBall z = false := fun z hz => by
    unfold P_big ms3Big at hz
    exact ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.1⟩
  obtain ⟨hply_bg, hpack_bg_sharp, _⟩ := ms3_lightCap_top_bounds S P_big hPbg_sph
  have hPbg_top_sub : P_big_top ⊆ P_big := Finset.filter_subset _ _
  have hsum_bg_le : ∑ z ∈ P_big_top, a z ≤ ms3Cbig := by
    have hlow : (1 / 64 : ℝ) * ∑ z ∈ P_big_top, a z ≤
        ∑ z ∈ P_big_top, a z * (min (S.ρL z) 1) ^ 3 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      have hzbg := hPbg_top_sub hz
      unfold P_big ms3Big at hzbg
      have hrho : 1 / 4 < S.ρL z := (Finset.mem_filter.mp hzbg).2.2
      have hmin : (1 / 4 : ℝ) ≤ min (S.ρL z) 1 := le_min (le_of_lt hrho) (by norm_num)
      have hpow : (1 / 64 : ℝ) ≤ (min (S.ρL z) 1) ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) hmin 3; norm_num at this; exact this
      have := mul_le_mul_of_nonneg_left hpow (ha_nn z); linarith
    unfold ms3Cbig; linarith
  -- Heavy big spheres `P_heavy := {z ∈ P_big_top : ms3c0 ≤ μ(lightIn S z)}` have `∑_{P_heavy} a ≥ 1/20`.
  let P_heavy : Finset (Fin k) := P_big_top.filter (fun z => ms3c0 ≤ μ.measure (lightIn S z))
  have hheavy_ge : (1 / 20 : ℝ) ≤ ∑ z ∈ P_heavy, a z := by
    have hswap : ∑ u ∈ V'', μ u * (∑ z ∈ P_big_top.filter (fun z => u ∈ lightIn S z), a z) =
        ∑ z ∈ P_big_top, a z * μ.measure (lightIn S z) := by
      trans ∑ u ∈ V'', ∑ z ∈ P_big_top, if u ∈ lightIn S z then a z * μ u else 0
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        exact Finset.sum_congr rfl fun z _ => mul_comm _ _
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        unfold ProbMeasure.measure
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        have hsub : lightIn S z ⊆ V'' := Finset.filter_subset _ _
        ext u; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    have hsplit : ∑ z ∈ P_big_top, a z * μ.measure (lightIn S z) =
        (∑ z ∈ P_heavy, a z * μ.measure (lightIn S z)) +
        (∑ z ∈ P_big_top.filter (fun z => ¬ ms3c0 ≤ μ.measure (lightIn S z)),
          a z * μ.measure (lightIn S z)) :=
      (Finset.sum_filter_add_sum_filter_not P_big_top _ _).symm
    have hlight : ∑ z ∈ P_big_top.filter (fun z => ¬ ms3c0 ≤ μ.measure (lightIn S z)),
        a z * μ.measure (lightIn S z) ≤ 1 / 20 := by
      calc _ ≤ ∑ z ∈ P_big_top.filter (fun z => ¬ ms3c0 ≤ μ.measure (lightIn S z)), a z * ms3c0 :=
            Finset.sum_le_sum fun z hz =>
              mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp (Finset.mem_filter.mp hz).2)) (ha_nn z)
        _ ≤ ∑ z ∈ P_big_top, a z * ms3c0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun z _ _ => mul_nonneg (ha_nn z) (le_of_lt ms3c0_pos)
        _ = (∑ z ∈ P_big_top, a z) * ms3c0 := (Finset.sum_mul ..).symm
        _ ≤ ms3Cbig * ms3c0 := mul_le_mul_of_nonneg_right hsum_bg_le (le_of_lt ms3c0_pos)
        _ = 1 / 20 := by unfold ms3c0; field_simp [ne_of_gt ms3Cbig_pos]
    have hheavy_ub : ∑ z ∈ P_heavy, a z * μ.measure (lightIn S z) ≤ ∑ z ∈ P_heavy, a z :=
      Finset.sum_le_sum fun z _ =>
        (mul_le_mul_of_nonneg_left (μ.measure_le_one _) (ha_nn z)).trans_eq (mul_one _)
    linarith
  -- Apply Lemma D2 to open half-spaces `H(z) = {u | ⟨S.f0 u, -S.aL z⟩ < (S.ρL z)^2 / 2 - 1}`!
  let δ : ℝ := ms3c0 / 16
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith [ms3c0_pos]
  have hδ1 : δ ≤ 1 := by dsimp only [δ]; linarith [ms3c0_lt]
  let H : Fin k → Finset (Fin k) := fun z =>
    Finset.univ.filter (fun u : Fin k => inner ℝ (S.f0 u) (- S.aL z) < (S.ρL z) ^ 2 / 2 - 1)
  have hH_iff : ∀ u z : Fin k, u ∈ H z ↔ ‖S.f0 u - S.aL z‖ < S.ρL z := by
    intro u z
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsq : ‖S.f0 u - S.aL z‖ ^ 2 = 2 - 2 * inner ℝ (S.f0 u) (S.aL z) := by
      rw [norm_sub_sq_real, S.f0_norm u, S.aL_norm z]; ring
    rw [inner_neg_right]
    constructor
    · intro hlt
      have hsq_lt : ‖S.f0 u - S.aL z‖ ^ 2 < (S.ρL z) ^ 2 := by linarith
      nlinarith [norm_nonneg (S.f0 u - S.aL z), S.ρL_pos z]
    · intro hlt
      have hsq_lt : ‖S.f0 u - S.aL z‖ ^ 2 < (S.ρL z) ^ 2 :=
        pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide)
      linarith
  obtain ⟨zStar, hzStar_heavy, hbucket_ge⟩ := openHalfSpace_heavy_bucket_exists μ S.f0 P_heavy
    (fun z => - S.aL z) (fun z => (S.ρL z) ^ 2 / 2 - 1)
    (fun z _ => ha_nn z) (by linarith) hδ0 hδ1
  let Bstar : Finset (Fin k) := P_heavy.filter (fun z => μ.measure (symmDiff (H z) (H zStar)) ≤ δ)
  set W : ℝ := ∑ z ∈ Bstar, a z
  have hW_ge : 1 / (20 * (ms3Kpack : ℝ)) ≤ W := by
    have hK_pos : (0 : ℝ) < (ms3Kpack : ℝ) := by linarith [ms3Kpack_ge1]
    have h1 : (1 / 20 : ℝ) / (ms3Kpack : ℝ) ≤ (∑ z ∈ P_heavy, a z) / (ms3Kpack : ℝ) :=
      div_le_div_of_nonneg_right hheavy_ge (le_of_lt hK_pos)
    have h2 : (1 / 20 : ℝ) / (ms3Kpack : ℝ) = 1 / (20 * (ms3Kpack : ℝ)) := by ring
    change (∑ z ∈ P_heavy, a z) / (ms3Kpack : ℝ) ≤ W at hbucket_ge
    linarith
  have hW_pos : 0 < W :=
    lt_of_lt_of_le (div_pos one_pos (mul_pos (by norm_num) (by linarith [ms3Kpack_ge1]))) hW_ge
  -- Compare `lightIn S z` and `H z ∩ V''`: difference lies in `closedNbhdIn Γ' V'' z` (mass `≤ ms3c0 / 8`).
  have hsymm_in : ∀ z ∈ Bstar, μ.measure (symmDiff (lightIn S z) (lightIn S zStar)) ≤ (5 / 16 : ℝ) * ms3c0 := by
    intro z hz
    have hz_h : z ∈ P_heavy := (Finset.mem_filter.mp hz).1
    have hz_V'' : z ∈ V'' := (hPbg_sph z (Finset.mem_filter.mp (Finset.mem_filter.mp hz_h).1).1).1
    have hzS_V'' : zStar ∈ V'' := (hPbg_sph zStar (Finset.mem_filter.mp (Finset.mem_filter.mp hzStar_heavy).1).1).1
    have hsub : symmDiff (lightIn S z) (lightIn S zStar) ⊆
        symmDiff (H z) (H zStar) ∪ (closedNbhdIn Γ' V'' z ∪ closedNbhdIn Γ' V'' zStar) := by
      intro u hu
      rcases Finset.mem_symmDiff.mp hu with ⟨huz, hunzS⟩ | ⟨huzS, hunz⟩
      · have huV'' : u ∈ V'' := (Finset.mem_filter.mp huz).1
        have huHz : u ∈ H z := (hH_iff u z).mpr (Finset.mem_filter.mp huz).2.2.2
        by_cases huHzS : u ∈ H zStar
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
          simp only [closedNbhdIn, Finset.mem_filter]
          refine ⟨huV'', ?_⟩
          by_contra hnot; push Not at hnot
          exact hunzS (Finset.mem_filter.mpr ⟨huV'', hnot.1, hnot.2, (hH_iff u zStar).mp huHzS⟩)
        · exact Finset.mem_union_left _ (Finset.mem_symmDiff.mpr (Or.inl ⟨huHz, huHzS⟩))
      · have huV'' : u ∈ V'' := (Finset.mem_filter.mp huzS).1
        have huHzS : u ∈ H zStar := (hH_iff u zStar).mpr (Finset.mem_filter.mp huzS).2.2.2
        by_cases huHz : u ∈ H z
        · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
          simp only [closedNbhdIn, Finset.mem_filter]
          refine ⟨huV'', ?_⟩
          by_contra hnot; push Not at hnot
          exact hunz (Finset.mem_filter.mpr ⟨huV'', hnot.1, hnot.2, (hH_iff u z).mp huHz⟩)
        · exact Finset.mem_union_left _ (Finset.mem_symmDiff.mpr (Or.inr ⟨huHzS, huHz⟩))
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => le_of_lt (μ.pos u)
    have h2 := Finset.sum_union_inter (f := fun u => μ u)
      (s₁ := symmDiff (H z) (H zStar)) (s₂ := closedNbhdIn Γ' V'' z ∪ closedNbhdIn Γ' V'' zStar)
    have h3 := Finset.sum_union_inter (f := fun u => μ u)
      (s₁ := closedNbhdIn Γ' V'' z) (s₂ := closedNbhdIn Γ' V'' zStar)
    have hnn1 : 0 ≤ ∑ u ∈ symmDiff (H z) (H zStar) ∩ (closedNbhdIn Γ' V'' z ∪ closedNbhdIn Γ' V'' zStar), μ u :=
      Finset.sum_nonneg fun u _ => le_of_lt (μ.pos u)
    have hnn2 : 0 ≤ ∑ u ∈ closedNbhdIn Γ' V'' z ∩ closedNbhdIn Γ' V'' zStar, μ u :=
      Finset.sum_nonneg fun u _ => le_of_lt (μ.pos u)
    have hH_le : μ.measure (symmDiff (H z) (H zStar)) ≤ δ := (Finset.mem_filter.mp hz).2
    have hnb1 := hV''_nb z hz_V''
    have hnb2 := hV''_nb zStar hzS_V''
    unfold ProbMeasure.measure at hH_le hnb1 hnb2 ⊢
    dsimp only [δ] at hH_le
    linarith
  -- Scalar embedding `h(u) = ∑_{z ∈ Bstar, u ∈ lightIn S z} a z` on `V''`, `0` outside.
  let h : Fin k → ℝ := fun u =>
    if u ∈ V'' then ∑ z ∈ Bstar.filter (fun z => u ∈ lightIn S z), a z else 0
  have hBstar_top : Bstar ⊆ P_big_top :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hBstar_V'' : Bstar ⊆ V'' := fun z hz => (hPbg_sph z (Finset.mem_filter.mp (hBstar_top hz)).1).1
  have hh_bounds : ∀ u, 0 ≤ h u ∧ h u ≤ 4 := fun u => by
    dsimp only [h]; split_ifs with hu
    · refine ⟨Finset.sum_nonneg fun z _ => ha_nn z, ?_⟩
      exact hply_bg (S.f0 u) (S.f0_norm u) _ ((Finset.filter_subset _ _).trans hBstar_top)
        fun z hz => (Finset.mem_filter.mp (Finset.mem_filter.mp hz).2).2.2.2
    · exact ⟨le_rfl, by norm_num⟩
  -- Two-set variance lower bound on `lightIn S zStar` via `ms3_subcase3B_var`.
  have hAstar_ge : ms3c0 ≤ μ.measure (lightIn S zStar) := (Finset.mem_filter.mp hzStar_heavy).2
  have hAstar_lt : μ.measure (lightIn S zStar) < 1 / 3 := by
    have hzS_sph := hPbg_sph zStar (hPbg_top_sub (Finset.mem_filter.mp hzStar_heavy).1)
    have hlt := S.light_mass_lt zStar hzS_sph.1 hzS_sph.2
    unfold ProbMeasure.measure lightIn
    exact (Finset.sum_congr (by ext u; simp) fun _ _ => rfl).trans_lt hlt
  have hvar : (3 / 32 : ℝ) * ms3c0 * W ^ 2 ≤
      ∑ u : Fin k, μ u * (h u - ∑ v : Fin k, μ v * h v) ^ 2 :=
    ms3_subcase3B_var S Bstar zStar hAstar_ge hAstar_lt hsymm_in
  -- Dual vertex function `y3B = (if u ∉ V'' then 16 else 0) + 2 * jumpDual Γ' V'' Bstar 1 4`.
  let y3B : Fin k → ℝ := fun u =>
    (if u ∉ V'' then (16 : ℝ) else 0) + 2 * jumpDual Γ' V'' Bstar (fun _ => 1) 4 u
  have hy_nn : ∀ u, 0 ≤ y3B u := fun u =>
    add_nonneg (by split_ifs <;> norm_num)
      (mul_nonneg (by norm_num) (jumpDual_nonneg Γ' V'' Bstar _ (by norm_num) u))
  have hy_edge : ∀ u v, Γ'.Adj u v → (h u - h v) ^ 2 ≤ y3B u + y3B v := by
    intro u v huv
    have hju := jumpDual_nonneg Γ' V'' Bstar (fun _ => 1) (by norm_num : (0 : ℝ) ≤ 4) u
    have hjv := jumpDual_nonneg Γ' V'' Bstar (fun _ => 1) (by norm_num : (0 : ℝ) ≤ 4) v
    by_cases huV : u ∈ V''
    · by_cases hvV : v ∈ V''
      · let Suv : Finset (Fin k) := Bstar.filter (fun z => u ∈ lightIn S z ∧ v ∉ lightIn S z)
        let Svu : Finset (Fin k) := Bstar.filter (fun z => v ∈ lightIn S z ∧ u ∉ lightIn S z)
        have hdiff_le : |h u - h v| ≤ (∑ z ∈ Suv, a z) + ∑ z ∈ Svu, a z := by
          dsimp only [h]; rw [if_pos huV, if_pos hvV]
          have h1 : (∑ z ∈ Bstar.filter (fun z => u ∈ lightIn S z), a z) -
              (∑ z ∈ Bstar.filter (fun z => v ∈ lightIn S z), a z) =
              (∑ z ∈ Suv, a z) - ∑ z ∈ Svu, a z := by
            have hA : ∑ z ∈ Bstar.filter (fun z => u ∈ lightIn S z), a z =
                ∑ z ∈ Bstar, if u ∈ lightIn S z then a z else 0 := Finset.sum_filter _ _
            have hB : ∑ z ∈ Bstar.filter (fun z => v ∈ lightIn S z), a z =
                ∑ z ∈ Bstar, if v ∈ lightIn S z then a z else 0 := Finset.sum_filter _ _
            have hC : ∑ z ∈ Suv, a z =
                ∑ z ∈ Bstar, if u ∈ lightIn S z ∧ v ∉ lightIn S z then a z else 0 := Finset.sum_filter _ _
            have hD : ∑ z ∈ Svu, a z =
                ∑ z ∈ Bstar, if v ∈ lightIn S z ∧ u ∉ lightIn S z then a z else 0 := Finset.sum_filter _ _
            rw [hA, hB, hC, hD, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases h1 : u ∈ lightIn S z <;> by_cases h2 : v ∈ lightIn S z <;> simp [h1, h2]
          rw [h1]
          exact (abs_sub _ _).trans (by
            rw [abs_of_nonneg (Finset.sum_nonneg fun z _ => ha_nn z),
                abs_of_nonneg (Finset.sum_nonneg fun z _ => ha_nn z)])
        have hsq1 : (∑ z ∈ Suv, a z) ^ 2 ≤ jumpDual Γ' V'' Bstar (fun _ => 1) 4 v := by
          have h := holder3_edge_sq_le Γ' V'' Bstar Suv v hBstar_V'' (fun _ => zero_le_one)
            (Finset.filter_subset _ _)
            (fun z hz =>
              let hz_sph := hPbg_sph z (Finset.mem_filter.mp (hBstar_top (Finset.mem_filter.mp hz).1)).1
              lightIn_edge_boundary hadj S hz_sph.1 hz_sph.2 (Finset.mem_filter.mp hz).2.1
                hvV (Finset.mem_filter.mp hz).2.2 huv)
            (by norm_num)
            (hply_bg (S.f0 u) (S.f0_norm u) Suv ((Finset.filter_subset _ _).trans hBstar_top)
              fun z hz => (Finset.mem_filter.mp (Finset.mem_filter.mp hz).2.1).2.2.2)
          simpa [jumpDual, hvV, a] using h
        have hsq2 : (∑ z ∈ Svu, a z) ^ 2 ≤ jumpDual Γ' V'' Bstar (fun _ => 1) 4 u := by
          have h := holder3_edge_sq_le Γ' V'' Bstar Svu u hBstar_V'' (fun _ => zero_le_one)
            (Finset.filter_subset _ _)
            (fun z hz =>
              let hz_sph := hPbg_sph z (Finset.mem_filter.mp (hBstar_top (Finset.mem_filter.mp hz).1)).1
              lightIn_edge_boundary hadj S hz_sph.1 hz_sph.2 (Finset.mem_filter.mp hz).2.1
                huV (Finset.mem_filter.mp hz).2.2 huv.symm)
            (by norm_num)
            (hply_bg (S.f0 v) (S.f0_norm v) Svu ((Finset.filter_subset _ _).trans hBstar_top)
              fun z hz => (Finset.mem_filter.mp (Finset.mem_filter.mp hz).2.1).2.2.2)
          simpa [jumpDual, huV, a] using h
        have hcs2 : (h u - h v) ^ 2 ≤ 2 * (∑ z ∈ Suv, a z) ^ 2 + 2 * (∑ z ∈ Svu, a z) ^ 2 := by
          have h1 : (h u - h v) ^ 2 ≤ ((∑ z ∈ Suv, a z) + ∑ z ∈ Svu, a z) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
          nlinarith [sq_nonneg ((∑ z ∈ Suv, a z) - ∑ z ∈ Svu, a z)]
        dsimp only [y3B]; rw [if_neg (not_not.mpr huV), if_neg (not_not.mpr hvV)]; linarith
      · have hhu := hh_bounds u; have hhv := hh_bounds v
        have hsq : (h u - h v) ^ 2 ≤ 16 := by nlinarith
        dsimp only [y3B]; rw [if_pos hvV]; split_ifs <;> linarith
    · have hhu := hh_bounds u; have hhv := hh_bounds v
      have hsq : (h u - h v) ^ 2 ≤ 16 := by nlinarith
      dsimp only [y3B]; rw [if_pos huV]; split_ifs <;> linarith
  -- Dual cost bound.
  have hcost_tot : ∑ u : Fin k, w_sub u * y3B u ≤
      (32 * ms3eps1 ^ (-(2 : ℝ) / 3) + 24 * ms3Cbig ^ ((2 : ℝ) / 3) + 2000000) *
        (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have hsplit : ∑ u : Fin k, w_sub u * y3B u =
        16 * (∑ u ∈ V''ᶜ, w_sub u) +
        2 * ∑ u : Fin k, w_sub u * jumpDual Γ' V'' Bstar (fun _ => 1) 4 u := by
      have h1 : ∑ u : Fin k, w_sub u * y3B u =
          (∑ u : Fin k, w_sub u * (if u ∉ V'' then (16 : ℝ) else 0)) +
          2 * ∑ u : Fin k, w_sub u * jumpDual Γ' V'' Bstar (fun _ => 1) 4 u := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => by dsimp only [y3B]; ring
      rw [h1]; congr 1
      have h2 : ∑ u : Fin k, w_sub u * (if u ∉ V'' then (16 : ℝ) else 0) =
          ∑ u : Fin k, if u ∉ V'' then 16 * w_sub u else 0 :=
        Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
      rw [h2, ← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u; simp
    rw [hsplit]
    have hjd := holder3_jump_cost_le hkn Γ' V'' Bstar (hw_deg V'') (fun _ => zero_le_one) (by norm_num : (0 : ℝ) ≤ 4)
    have hsumB : ∑ z ∈ Bstar, (degPlusOneIn Γ' V'' z)⁻¹ * (1 : ℝ) ^ 3 ≤ ms3Cbig := by
      calc ∑ z ∈ Bstar, (degPlusOneIn Γ' V'' z)⁻¹ * (1 : ℝ) ^ 3
          = ∑ z ∈ Bstar, a z := Finset.sum_congr rfl fun z _ => by simp [a]
        _ ≤ ∑ z ∈ P_big_top, a z := Finset.sum_le_sum_of_subset_of_nonneg hBstar_top fun z _ _ => ha_nn z
        _ ≤ ms3Cbig := hsum_bg_le
    have h4_13 : (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
      have : (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ (8 : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      have h8 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have hsumB_nn : 0 ≤ ∑ z ∈ Bstar, (degPlusOneIn Γ' V'' z)⁻¹ * (1 : ℝ) ^ 3 :=
      Finset.sum_nonneg fun z _ => mul_nonneg (inv_nonneg.mpr (le_of_lt (degPlusOneIn_pos Γ' V'' z))) (by norm_num)
    have hrpow : (∑ z ∈ Bstar, (degPlusOneIn Γ' V'' z)⁻¹ * (1 : ℝ) ^ 3) ^ ((2 : ℝ) / 3) ≤
        ms3Cbig ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow hsumB_nn hsumB (by norm_num)
    have hnn1 : 0 ≤ (∑ z ∈ Bstar, (degPlusOneIn Γ' V'' z)⁻¹ * (1 : ℝ) ^ 3) ^ ((2 : ℝ) / 3) :=
      Real.rpow_nonneg hsumB_nn _
    have hprod : 2 * (4 : ℝ) ^ ((1 : ℝ) / 3) *
        (∑ z ∈ Bstar, (degPlusOneIn Γ' V'' z)⁻¹ * (1 : ℝ) ^ 3) ^ ((2 : ℝ) / 3) ≤
        4 * ms3Cbig ^ ((2 : ℝ) / 3) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left h4_13 (by norm_num)) hrpow hnn1 (by norm_num)).trans_eq
        (by ring)
    have hjd_le : ∑ u : Fin k, w_sub u * jumpDual Γ' V'' Bstar (fun _ => 1) 4 u ≤
        4 * ms3Cbig ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) :=
      hjd.trans (mul_le_mul_of_nonneg_right hprod (le_of_lt hn13_pos))
    have hCb_nn : 0 ≤ ms3Cbig ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt ms3Cbig_pos) _) (le_of_lt hn13_pos)
    calc 16 * (∑ u ∈ V''ᶜ, w_sub u) +
            2 * ∑ u : Fin k, w_sub u * jumpDual Γ' V'' Bstar (fun _ => 1) 4 u
        ≤ 16 * ((2 * ms3eps1 ^ (-(2 : ℝ) / 3) + 32) * (n : ℝ) ^ ((1 : ℝ) / 3)) +
            2 * (4 * ms3Cbig ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) :=
          add_le_add (mul_le_mul_of_nonneg_left hV''_out (by norm_num))
            (mul_le_mul_of_nonneg_left hjd_le (by norm_num))
      _ ≤ (32 * ms3eps1 ^ (-(2 : ℝ) / 3) + 24 * ms3Cbig ^ ((2 : ℝ) / 3) + 2000000) *
            (n : ℝ) ^ ((1 : ℝ) / 3) := by linarith only [hCb_nn, hn13_pos]
  have hV_pos : 0 < (3 / 32 : ℝ) * ms3c0 * W ^ 2 :=
    mul_pos (mul_pos (by norm_num) ms3c0_pos) (sq_pos_of_pos hW_pos)
  have hgam := gammaInfty_le_of_scalar_dualPair Γ' μ hw_sub h y3B hy_nn hy_edge hV_pos hvar
  have hW2_ge : 1 / (400 * (ms3Kpack : ℝ) ^ 2) ≤ W ^ 2 := by
    have h := pow_le_pow_left₀
      (div_nonneg zero_le_one (mul_nonneg (by norm_num) (by linarith only [ms3Kpack_ge1]))) hW_ge 2
    refine le_trans ?_ h
    ring_nf; exact le_rfl
  have hV_lb : (3 / 32 : ℝ) * ms3c0 / (400 * (ms3Kpack : ℝ) ^ 2) ≤ (3 / 32 : ℝ) * ms3c0 * W ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hW2_ge (by linarith only [ms3c0_pos] : 0 ≤ (3 / 32 : ℝ) * ms3c0)
    linarith only [h, show (3 / 32 : ℝ) * ms3c0 * (1 / (400 * (ms3Kpack : ℝ) ^ 2)) =
      (3 / 32 : ℝ) * ms3c0 / (400 * (ms3Kpack : ℝ) ^ 2) by ring]
  have hV_lb_pos : 0 < (3 / 32 : ℝ) * ms3c0 / (400 * (ms3Kpack : ℝ) ^ 2) :=
    div_pos (mul_pos (by norm_num) ms3c0_pos)
      (mul_pos (by norm_num) (sq_pos_of_pos (by linarith only [ms3Kpack_ge1])))
  have hnum_nn : 0 ≤ 2 * ∑ u : Fin k, w_sub u * y3B u :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => mul_nonneg (le_of_lt (hw_sub u)) (hy_nn u))
  have hstep1 : (2 * ∑ u : Fin k, w_sub u * y3B u) / ((3 / 32 : ℝ) * ms3c0 * W ^ 2) ≤
      (2 * ∑ u : Fin k, w_sub u * y3B u) / ((3 / 32 : ℝ) * ms3c0 / (400 * (ms3Kpack : ℝ) ^ 2)) :=
    div_le_div_of_nonneg_left hnum_nn hV_lb_pos hV_lb
  have hstep2 :
      (2 * ∑ u : Fin k, w_sub u * y3B u) / ((3 / 32 : ℝ) * ms3c0 / (400 * (ms3Kpack : ℝ) ^ 2)) =
        ((25600 / 3 : ℝ) * (ms3Kpack : ℝ) ^ 2 / ms3c0) * (∑ u : Fin k, w_sub u * y3B u) := by
    have hc0_ne : ms3c0 ≠ 0 := ne_of_gt ms3c0_pos
    field_simp [hc0_ne]; ring
  have hfac_le : (25600 / 3 : ℝ) * (ms3Kpack : ℝ) ^ 2 / ms3c0 ≤
      10000 * (ms3Kpack : ℝ) ^ 2 / ms3c0 :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) (le_of_lt ms3c0_pos)
  have hsum_nn : 0 ≤ ∑ u : Fin k, w_sub u * y3B u :=
    Finset.sum_nonneg fun u _ => mul_nonneg (le_of_lt (hw_sub u)) (hy_nn u)
  have hfac_nn : 0 ≤ 10000 * (ms3Kpack : ℝ) ^ 2 / ms3c0 :=
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (le_of_lt ms3c0_pos)
  have hfinal : ((25600 / 3 : ℝ) * (ms3Kpack : ℝ) ^ 2 / ms3c0) * (∑ u : Fin k, w_sub u * y3B u) ≤
      mixedSphere3ExactSubConst * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    calc _ ≤ (10000 * (ms3Kpack : ℝ) ^ 2 / ms3c0) * (∑ u : Fin k, w_sub u * y3B u) :=
          mul_le_mul_of_nonneg_right hfac_le hsum_nn
      _ ≤ (10000 * (ms3Kpack : ℝ) ^ 2 / ms3c0) *
            ((32 * ms3eps1 ^ (-(2 : ℝ) / 3) + 24 * ms3Cbig ^ ((2 : ℝ) / 3) + 2000000) *
              (n : ℝ) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hcost_tot hfac_nn
      _ = mixedSphere3ExactSubConst * (n : ℝ) ^ ((1 : ℝ) / 3) := by
          unfold mixedSphere3ExactSubConst; ring
  exact hgam.trans (hstep1.trans (hstep2.le.trans hfinal))

open Classical in
/-- **Main Structural Theorem (`mixedBallSphere3_unconditional_gamma_exact_le`)**:
for EVERY 3D mixed ball–sphere (or hollow-sphere) graph `Γ` (`IsMixedBallSphereGraph 3 Γ`, `4 ≤ n`),
bidirected realization `G`, and uniform measure `π(v) = 1 / n`:
`γ_{5/3}(G, π, (deg + 1)^{-2/3}) ≤ mixedSphere3ExactConst * n^{1/3}`
(ZERO nesting height `L`, ZERO ply, ZERO log factors!). -/
theorem mixedBallSphere3_unconditional_gamma_exact_le {n m : ℕ} (hn : 4 ≤ n)
    {G : Digraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (hmix : IsMixedBallSphereGraph 3 Γ)
    {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) :
    let w : Fin n → ℝ := fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / 3)
    have hw : ∀ v : Fin n, 0 < w v := fun v => Real.rpow_pos_of_pos (by positivity) _
    gammaKappa G π (vertexCostCapacities G w hw) (5 / 3) ≤
      mixedSphere3ExactConst * (n : ℝ) ^ ((1 : ℝ) / 3) := by
  classical
  intro w hw
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn13_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
  have hn13_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hpi_half : ∀ v : Fin n, π v ≤ 1 / 2 := fun v => by
    rw [hπ v]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
  have hhered : ∀ (k : ℕ) (ι : Fin k ↪ Fin n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * π (ι i)) →
      gammaInfty (bidirectedDigraph (Γ.comap ι)) μ
        (vertexCostCapacities _
          (fun i => w (ι i) * μ i / π (ι i))
          (fun i => div_pos (mul_pos (hw (ι i)) (μ.pos i)) (π.pos (ι i)))) ≤
        mixedSphere3ExactSubConst * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    intro k ι μ hμ
    have hkn : k ≤ n := by
      have := Fintype.card_le_of_injective ι ι.injective; simpa using this
    have hμ_le_2n : ∀ i : Fin k, μ i ≤ 2 / (n : ℝ) := fun i => by
      have h1 := hμ i; rw [hπ (ι i), mul_one_div] at h1; exact h1
    have hμ_half : ∀ i : Fin k, μ i ≤ 1 / 2 := fun i => (hμ_le_2n i).trans <| by
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    obtain ⟨_, isBall, c, r, hr, hadj⟩ := hmix.comap ι
    let Γ' := Γ.comap ι
    let w_sub : Fin k → ℝ := fun i => w (ι i) * μ i / π (ι i)
    have hw_sub : ∀ i : Fin k, 0 < w_sub i :=
      fun i => div_pos (mul_pos (hw (ι i)) (μ.pos i)) (π.pos (ι i))
    have hdeg_le : ∀ i : Fin k, deg Γ' i ≤ deg Γ (ι i) := fun i => by
      unfold deg
      have hsub : (Finset.univ.filter (fun j => Γ'.Adj i j)).image ι ⊆
          Finset.univ.filter (fun u => Γ.Adj (ι i) u) := by
        intro u hu
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      have h1 := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ ι.injective] at h1
    have hw_sub_le : ∀ i : Fin k, w_sub i ≤ 2 * ((deg Γ (ι i) : ℝ) + 1) ^ (-(2 : ℝ) / 3) := fun i => by
      dsimp only [w_sub, w]
      have h1 : μ i / π (ι i) ≤ 2 := (div_le_iff₀ (π.pos (ι i))).mpr (hμ i)
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (hw (ι i)))
      dsimp only [w] at h2
      linarith [show ((deg Γ (ι i) : ℝ) + 1) ^ (-(2 : ℝ) / 3) * μ i / π (ι i) =
        ((deg Γ (ι i) : ℝ) + 1) ^ (-(2 : ℝ) / 3) * (μ i / π (ι i)) by ring]
    have hw_sub_le2 : ∀ i : Fin k, w_sub i ≤ 2 := fun i => by
      refine (hw_sub_le i).trans ?_
      have hle1 : ((deg Γ (ι i) : ℝ) + 1) ^ (-(2 : ℝ) / 3) ≤ 1 := by
        rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg (by positivity)]
        exact inv_le_one_of_one_le₀
          (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (deg Γ (ι i))]) (by norm_num))
      linarith
    have hw_deg : ∀ (U : Finset (Fin k)) (u : Fin k), u ∈ U →
        w_sub u ≤ 2 * (degPlusOneIn Γ' U u) ^ (-(2 : ℝ) / 3) := fun U u _ => by
      refine (hw_sub_le u).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have hd_le : degPlusOneIn Γ' U u ≤ (deg Γ (ι u) : ℝ) + 1 := by
        unfold degPlusOneIn
        have h1 : (U.filter (fun j => Γ'.Adj u j)).card ≤ deg Γ' u :=
          Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        exact_mod_cast Nat.add_le_add_right (h1.trans (hdeg_le u)) 1
      rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg (by positivity),
        Real.rpow_neg (le_of_lt (degPlusOneIn_pos Γ' U u))]
      exact inv_anti₀ (Real.rpow_pos_of_pos (degPlusOneIn_pos Γ' U u) _)
        (Real.rpow_le_rpow (le_of_lt (degPlusOneIn_pos Γ' U u)) hd_le (by norm_num))
    -- **Case 0**: `∃ v0, 1 / 3 ≤ μ v0`.
    by_cases hcase0 : ∃ v0 : Fin k, 1 / 3 ≤ μ v0
    · obtain ⟨v0, hv0⟩ := hcase0
      let g0 : Fin k → ℝ := fun u => if u = v0 then 1 else 0
      let y0 : Fin k → ℝ := fun u => if u = v0 then 1 else 0
      have hy0_nn : ∀ u, 0 ≤ y0 u := fun u => by dsimp only [y0]; split_ifs <;> norm_num
      have hy0_edge : ∀ u v, Γ'.Adj u v → (g0 u - g0 v) ^ 2 ≤ y0 u + y0 v := fun u v _ => by
        dsimp only [g0, y0]; by_cases hu : u = v0 <;> by_cases hv : v = v0 <;> simp [hu, hv]
      have hvar0 : (1 / 6 : ℝ) ≤ ∑ i : Fin k, μ i * (g0 i - ∑ u : Fin k, μ u * g0 u) ^ 2 := by
        have hmean : ∑ u : Fin k, μ u * g0 u = μ v0 := by
          rw [Finset.sum_eq_single v0]
          · simp [g0]
          · intro u _ huv; simp [g0, huv]
          · intro h; exact absurd (Finset.mem_univ v0) h
        rw [hmean]
        have hsplit : ∑ i : Fin k, μ i * (g0 i - μ v0) ^ 2 =
            μ v0 * (1 - μ v0) ^ 2 + ∑ i ∈ Finset.univ.erase v0, μ i * (0 - μ v0) ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0)]
          congr 1
          · simp [g0]
          · refine Finset.sum_congr rfl fun i hi => by simp [g0, (Finset.mem_erase.mp hi).1]
        have herase : ∑ i ∈ Finset.univ.erase v0, μ i = 1 - μ v0 := by
          have := Finset.add_sum_erase Finset.univ (fun i => μ i) (Finset.mem_univ v0)
          linarith [μ.sum_eq_one]
        have htail : ∑ i ∈ Finset.univ.erase v0, μ i * (0 - μ v0) ^ 2 = (1 - μ v0) * (μ v0) ^ 2 := by
          rw [← Finset.sum_mul, herase]; ring
        rw [hsplit, htail]
        nlinarith [hμ_half v0]
      have hgam0 := gammaInfty_le_of_scalar_dualPair Γ' μ hw_sub g0 y0 hy0_nn hy0_edge (by norm_num) hvar0
      have hsum0 : ∑ i : Fin k, w_sub i * y0 i = w_sub v0 := by
        rw [Finset.sum_eq_single v0]
        · simp [y0]
        · intro u _ huv; simp [y0, huv]
        · intro h; exact absurd (Finset.mem_univ v0) h
      rw [hsum0] at hgam0
      have h24 : (2 * w_sub v0) / (1 / 6 : ℝ) ≤ 24 := by linarith [hw_sub_le2 v0]
      have hconst24 : (24 : ℝ) ≤ mixedSphere3ExactSubConst := by
        unfold mixedSphere3ExactSubConst
        have hK2 : (1 : ℝ) ≤ (ms3Kpack : ℝ) ^ 2 := by nlinarith [ms3Kpack_ge1]
        have hfac : (1 : ℝ) ≤ 10000 * (ms3Kpack : ℝ) ^ 2 / ms3c0 := by
          rw [le_div_iff₀ ms3c0_pos]; nlinarith [ms3c0_lt]
        have h1 : 0 ≤ ms3eps1 ^ (-(2 : ℝ) / 3) := Real.rpow_nonneg (le_of_lt ms3eps1_pos) _
        have h2 : 0 ≤ ms3Cbig ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (le_of_lt ms3Cbig_pos) _
        nlinarith
      exact hgam0.trans (h24.trans (hconst24.trans (by nlinarith [mixedSphere3ExactSubConst_pos])))
    · push Not at hcase0
      -- Degree cutoff `V' = {u : (deg Γ' u : ℝ) + 1 ≤ ms3eps1 * n}`.
      let V' : Finset (Fin k) := Finset.univ.filter (fun u => ((deg Γ' u : ℝ) + 1) ≤ ms3eps1 * (n : ℝ))
      have hV'_out : ∑ u ∈ V'ᶜ, w_sub u ≤ 2 * ms3eps1 ^ (-(2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
        have hpw : ∀ u ∈ V'ᶜ, w_sub u ≤ 2 * (ms3eps1 * (n : ℝ)) ^ (-(2 : ℝ) / 3) := by
          intro u hu
          have hgt : ms3eps1 * (n : ℝ) < (deg Γ' u : ℝ) + 1 := by
            have := Finset.mem_compl.mp hu
            simp only [V', Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
            exact this
          have hdeg_ge : ms3eps1 * (n : ℝ) ≤ (deg Γ (ι u) : ℝ) + 1 :=
            (le_of_lt hgt).trans (by exact_mod_cast Nat.add_le_add_right (hdeg_le u) 1)
          refine (hw_sub_le u).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg (by positivity),
            Real.rpow_neg (mul_nonneg (le_of_lt ms3eps1_pos) (le_of_lt hn_pos))]
          exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos ms3eps1_pos hn_pos) _)
            (Real.rpow_le_rpow (mul_nonneg (le_of_lt ms3eps1_pos) (le_of_lt hn_pos)) hdeg_ge (by norm_num))
        calc ∑ u ∈ V'ᶜ, w_sub u
            ≤ ∑ _u ∈ V'ᶜ, 2 * (ms3eps1 * (n : ℝ)) ^ (-(2 : ℝ) / 3) := Finset.sum_le_sum hpw
          _ = ((V'ᶜ).card : ℝ) * (2 * (ms3eps1 * (n : ℝ)) ^ (-(2 : ℝ) / 3)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) * (2 * (ms3eps1 * (n : ℝ)) ^ (-(2 : ℝ) / 3)) := by
              have hc : ((V'ᶜ).card : ℝ) ≤ (n : ℝ) := by
                have h1 : (V'ᶜ).card ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
                exact_mod_cast h1.trans hkn
              exact mul_le_mul_of_nonneg_right hc
                (mul_nonneg (by norm_num) (Real.rpow_nonneg (mul_nonneg (le_of_lt ms3eps1_pos) (le_of_lt hn_pos)) _))
          _ = 2 * ms3eps1 ^ (-(2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
              rw [Real.mul_rpow (le_of_lt ms3eps1_pos) (le_of_lt hn_pos)]
              have hnp : (n : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / 3) = (n : ℝ) ^ ((1 : ℝ) / 3) := by
                conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
                rw [← Real.rpow_add hn_pos]; congr 1; ring
              calc (n : ℝ) * (2 * (ms3eps1 ^ (-(2 : ℝ) / 3) * (n : ℝ) ^ (-(2 : ℝ) / 3)))
                  = 2 * ms3eps1 ^ (-(2 : ℝ) / 3) * ((n : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / 3)) := by ring
                _ = 2 * ms3eps1 ^ (-(2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) := by rw [hnp]
      -- **Case 1**: `μ(V') ≤ 11 / 12`.
      by_cases hcase1 : μ.measure V' ≤ 11 / 12
      · have h1 := gammaInfty_le_of_complement_mass Γ' μ hμ_half hw_sub V' hcase1
        have h2 : 48 * ∑ u ∈ V'ᶜ, w_sub u ≤
            96 * ms3eps1 ^ (-(2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) := by linarith
        have hcoef : 96 * ms3eps1 ^ (-(2 : ℝ) / 3) ≤ mixedSphere3ExactSubConst := by
          unfold mixedSphere3ExactSubConst
          have hK2 : (1 : ℝ) ≤ (ms3Kpack : ℝ) ^ 2 := by nlinarith [ms3Kpack_ge1]
          have hfac : (3 : ℝ) ≤ 10000 * (ms3Kpack : ℝ) ^ 2 / ms3c0 := by
            rw [le_div_iff₀ ms3c0_pos]; nlinarith [ms3c0_lt]
          have he : 0 ≤ ms3eps1 ^ (-(2 : ℝ) / 3) := Real.rpow_nonneg (le_of_lt ms3eps1_pos) _
          have hCb : 0 ≤ ms3Cbig ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (le_of_lt ms3Cbig_pos) _
          nlinarith
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hcoef (le_of_lt hn13_pos)))
      · push Not at hcase1
        have hnb_sub : ∀ (U : Finset (Fin k)), U ⊆ V' → ∀ z ∈ U,
            μ.measure (closedNbhdIn Γ' U z) ≤ ms3c0 / 8 := by
          intro U hUV z hz
          have hz_deg : (deg Γ' z : ℝ) + 1 ≤ ms3eps1 * (n : ℝ) :=
            (Finset.mem_filter.mp (hUV hz)).2
          have hcard : ((closedNbhdIn Γ' U z).card : ℝ) ≤ (deg Γ' z : ℝ) + 1 := by
            have h1 := card_closedNbhdIn_le Γ' U z
            have h2 : degPlusOneIn Γ' U z ≤ (deg Γ' z : ℝ) + 1 := by
              unfold degPlusOneIn deg
              exact_mod_cast Nat.add_le_add_right
                (Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩) 1
            exact h1.trans h2
          calc μ.measure (closedNbhdIn Γ' U z)
              ≤ ∑ _u ∈ closedNbhdIn Γ' U z, (2 / (n : ℝ)) :=
                Finset.sum_le_sum fun u _ => hμ_le_2n u
            _ = ((closedNbhdIn Γ' U z).card : ℝ) * (2 / (n : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (ms3eps1 * (n : ℝ)) * (2 / (n : ℝ)) :=
                mul_le_mul_of_nonneg_right (hcard.trans hz_deg) (by positivity)
            _ = 2 * ms3eps1 := by field_simp [ne_of_gt hn_pos]
            _ = ms3c0 / 8 := by unfold ms3eps1; ring
        have hV'_nb24 : ∀ z ∈ V', μ.measure (closedNbhdIn Γ' V' z) ≤ 1 / 24 := fun z hz =>
          (hnb_sub V' Finset.Subset.rfl z hz).trans (by linarith [ms3c0_lt])
        -- **Case 2**: eliminate balanced spheres.
        rcases ms3_case2_bal_elim hn hkn hr hadj hcase0 hw_sub hw_deg V' hcase1 hV'_nb24 hV'_out with
          hdone2 | ⟨V'', hV''_sub, hV''_out, hV''_res⟩
        · exact hdone2
        · rcases hV''_res with hV''_small | hS_ne
          · -- Small `V''` (`μ(V'') ≤ 11/12`): complement-mass basis embedding.
            have h1 := gammaInfty_le_of_complement_mass Γ' μ hμ_half hw_sub V'' hV''_small
            have h2 : 48 * ∑ u ∈ V''ᶜ, w_sub u ≤
                (96 * ms3eps1 ^ (-(2 : ℝ) / 3) + 1536) * (n : ℝ) ^ ((1 : ℝ) / 3) := by linarith
            have hcoef : 96 * ms3eps1 ^ (-(2 : ℝ) / 3) + 1536 ≤ mixedSphere3ExactSubConst := by
              unfold mixedSphere3ExactSubConst
              have hK2 : (1 : ℝ) ≤ (ms3Kpack : ℝ) ^ 2 := by nlinarith [ms3Kpack_ge1]
              have hfac : (3 : ℝ) ≤ 10000 * (ms3Kpack : ℝ) ^ 2 / ms3c0 := by
                rw [le_div_iff₀ ms3c0_pos]; nlinarith [ms3c0_lt]
              have he : 0 ≤ ms3eps1 ^ (-(2 : ℝ) / 3) := Real.rpow_nonneg (le_of_lt ms3eps1_pos) _
              have hCb : 0 ≤ ms3Cbig ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (le_of_lt ms3Cbig_pos) _
              nlinarith
            exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hcoef (le_of_lt hn13_pos)))
          · -- **Case 3**: `LightCapSetup S` on `V''` with `11 / 12 < μ(V'')`!
            obtain ⟨S⟩ := hS_ne
            by_cases hV''_m : μ.measure V'' ≤ 11 / 12
            · have h1 := gammaInfty_le_of_complement_mass Γ' μ hμ_half hw_sub V'' hV''_m
              have h2 : 48 * ∑ u ∈ V''ᶜ, w_sub u ≤
                  (96 * ms3eps1 ^ (-(2 : ℝ) / 3) + 1536) * (n : ℝ) ^ ((1 : ℝ) / 3) := by linarith
              have hcoef : 96 * ms3eps1 ^ (-(2 : ℝ) / 3) + 1536 ≤ mixedSphere3ExactSubConst := by
                unfold mixedSphere3ExactSubConst
                have hK2 : (1 : ℝ) ≤ (ms3Kpack : ℝ) ^ 2 := by nlinarith [ms3Kpack_ge1]
                have hfac : (3 : ℝ) ≤ 10000 * (ms3Kpack : ℝ) ^ 2 / ms3c0 := by
                  rw [le_div_iff₀ ms3c0_pos]; nlinarith [ms3c0_lt]
                have he : 0 ≤ ms3eps1 ^ (-(2 : ℝ) / 3) := Real.rpow_nonneg (le_of_lt ms3eps1_pos) _
                have hCb : 0 ≤ ms3Cbig ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (le_of_lt ms3Cbig_pos) _
                nlinarith
              exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hcoef (le_of_lt hn13_pos)))
            · push Not at hV''_m
              let P_big : Finset (Fin k) := ms3Big S
              let a : Fin k → ℝ := fun z => (degPlusOneIn Γ' V'' z)⁻¹
              let P_big_top : Finset (Fin k) := ms3LightTop S P_big
              by_cases h3A : ∑ u ∈ V'', μ u * (∑ z ∈ P_big_top.filter (fun z => u ∈ lightIn S z), a z) ≤ 1 / 10
              · exact ms3_subcase3A hn hkn hadj S hV''_m hw_sub hw_deg hV''_out h3A
              · push Not at h3A
                exact ms3_subcase3B hn hkn hadj S (hnb_sub V'' hV''_sub) hw_sub hw_deg hV''_out h3A
  have hbal := gamma_balanced_le_two_of_hereditary_gammaInfty hbi π hpi_half hw
    (mul_nonneg (le_of_lt mixedSphere3ExactSubConst_pos) (le_of_lt hn13_pos)) hhered
  refine hbal.trans_eq ?_
  unfold mixedSphere3ExactConst; ring

end MainStructural

/-! ## Section 7: Exact Zero-`L`, Zero-`√(log m)` Separator, Word-RAM & All-`d ≥ 2` Corollaries -/

section Corollaries

open Classical in
/-- **Exact Zero-`L`, Zero-`√(log m)` 3D Mixed Ball–Sphere Balanced Separator Theorem**:
from `IsMixedBallSphereGraph 3 Γ` (`4 ≤ n`, NO nesting bound `L`, NO ply bound!) ALONE,
there exists a constant-fraction balanced vertex cut `S` (`3 / (5 * 33554432) ≤ min (π S) (π Sᶜ)`)
of out-boundary size
`≤ (1179648 * Real.sqrt mixedSphere3ExactConst) · D^{1/3} · n^{1/3} · √(log(8 D / n))`
where `D = ∑ u, (deg Γ u + 1) = 2m + n` (eliminating `m^{25/48} n^{1/6}` completely!). -/
theorem mixedBallSphere3_exact_degreeSign_separator_exists {n m : ℕ} (hn : 4 ≤ n)
    {G : Digraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (hmix : IsMixedBallSphereGraph 3 Γ)
    {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) :
    let D : ℝ := ∑ u : Fin n, ((deg Γ u : ℝ) + 1)
    ∃ S : Finset (Fin n),
      3 / (5 * 33554432 : ℝ) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      ((Finset.univ.filter (fun v : Fin n => v ∈ Sᶜ ∧ ∃ u ∈ S, Γ.Adj u v)).card : ℝ) ≤
        (1179648 * Real.sqrt mixedSphere3ExactConst) *
          D ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) *
          Real.sqrt (Real.log (8 * D / (n : ℝ))) := by
  set D : ℝ := ∑ u : Fin n, ((deg Γ u : ℝ) + 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hgam0 := mixedBallSphere3_unconditional_gamma_exact_le hn hbi hmix hπ
  dsimp only at hgam0
  have hcap_eq :
      vertexCostCapacities G (fun v => ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)))
        (fun v => Real.rpow_pos_of_pos (by positivity) _) =
      vertexCostCapacities G (fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / 3))
        (fun v => Real.rpow_pos_of_pos (by positivity) _) := by
    simp only [vertexCostCapacities]; congr 1; funext v; congr 2; ring
  rw [← hcap_eq] at hgam0
  have hB_pos : 0 < mixedSphere3ExactConst * (n : ℝ) ^ ((1 : ℝ) / 3) :=
    mul_pos mixedSphere3ExactConst_pos (Real.rpow_pos_of_pos hn_pos _)
  obtain ⟨S, hS_bal, hS_card⟩ :=
    degWeighted_jensen_separator_exists_of_gamma_le hn hbi hπ
      (p := 2 / 3) (by norm_num) le_rfl hB_pos hgam0
  refine ⟨S, hS_bal, hS_card.trans_eq ?_⟩
  have hsqrtB :
      Real.sqrt (mixedSphere3ExactConst * (n : ℝ) ^ ((1 : ℝ) / 3)) =
        Real.sqrt mixedSphere3ExactConst * (n : ℝ) ^ ((1 : ℝ) / 6) := by
    rw [Real.sqrt_mul (le_of_lt mixedSphere3ExactConst_pos)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hn_pos)]
    congr 1; norm_num
  have hpow_n : (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ (((1 : ℝ) - 2 / 3) / 2) = (n : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add hn_pos]; congr 1; norm_num
  have hpow_D : ((2 : ℝ) / 3) / 2 = (1 : ℝ) / 3 := by norm_num
  rw [hsqrtB, hpow_D]
  calc 1179648 * (Real.sqrt mixedSphere3ExactConst * (n : ℝ) ^ ((1 : ℝ) / 6)) *
          D ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (((1 : ℝ) - 2 / 3) / 2) *
          Real.sqrt (Real.log (8 * D / (n : ℝ)))
      = (1179648 * Real.sqrt mixedSphere3ExactConst) * D ^ ((1 : ℝ) / 3) *
          ((n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ (((1 : ℝ) - 2 / 3) / 2)) *
          Real.sqrt (Real.log (8 * D / (n : ℝ))) := by ring
    _ = (1179648 * Real.sqrt mixedSphere3ExactConst) * D ^ ((1 : ℝ) / 3) *
          (n : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt (Real.log (8 * D / (n : ℝ))) := by rw [hpow_n]

open Classical in
/-- **Exact Zero-`L`, Zero-`√(log m)` 3D Hollow-Sphere Graph Balanced Separator Theorem**:
immediate specialization of `mixedBallSphere3_exact_degreeSign_separator_exists` to
`IsSphereGraph 3 Γ`. -/
theorem sphereGraph3_exact_degreeSign_separator_exists {n m : ℕ} (hn : 4 ≤ n)
    {G : Digraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (hsph : IsSphereGraph 3 Γ)
    {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) :
    let D : ℝ := ∑ u : Fin n, ((deg Γ u : ℝ) + 1)
    ∃ S : Finset (Fin n),
      3 / (5 * 33554432 : ℝ) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      ((Finset.univ.filter (fun v : Fin n => v ∈ Sᶜ ∧ ∃ u ∈ S, Γ.Adj u v)).card : ℝ) ≤
        (1179648 * Real.sqrt mixedSphere3ExactConst) *
          D ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) *
          Real.sqrt (Real.log (8 * D / (n : ℝ))) :=
  mixedBallSphere3_exact_degreeSign_separator_exists hn hbi hsph.isMixedBallSphereGraph hπ

/-- **Acceptance-Level Exact Zero-`L`, Zero-`√(log m)` 3D Mixed Ball–Sphere Bound for
`tDegreeSignRound`**: given dual vertex lengths with
`∑ u, (deg u + 1)^(-2/3) ℓ(u)² ≤ mixedSphere3ExactConst · n^{1/3}` (matching
`mixedBallSphere3_unconditional_gamma_exact_le`), `tDegreeSignRound` returns a balanced vertex
separator of size
`≤ 1536 * Real.sqrt mixedSphere3ExactConst · D^{1/3} · n^{1/3} · √(log(8 D / n))`. -/
theorem accepts_degreeSign_mixedBallSphere3_exact_le (x : DegreeSignRoundInput) (y : Output)
    (hacc : DegreeSignRoundInput.accepts x y)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDirectedCutData.toDigraph Γ)
    (_hmix : IsMixedBallSphereGraph 3 Γ)
    (hE : ∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1) ^ (-(2 : ℝ) / 3) * (x.1.ellReal u) ^ 2 ≤
      mixedSphere3ExactConst * (x.1.n : ℝ) ^ ((1 : ℝ) / 3)) :
    let J := x.1.toDegreeRoundData
    let S := J.sepSet y.2.2.1
    let D : ℝ := ∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1)
    (S.card : ℝ) ≤
      1536 * Real.sqrt mixedSphere3ExactConst *
        D ^ ((1 : ℝ) / 3) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) *
        Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) :=
  accepts_degreeSign_ballGraph3_le x y hacc hbi (le_of_lt mixedSphere3ExactConst_pos) hE

/-- **Compiled Word-RAM `SolvesNearLinearMC` Exact 3D Mixed Ball–Sphere Corollary**:
`tDegreeSignRound` achieves exact
`O((2m + n)^{1/3} · n^{1/3} · √(log(8 (2m + n) / n)))`
in genuine `Õ((n + m) · k)` Word-RAM time (ZERO `L`, ZERO ply, ZERO `√(log m)`!). -/
theorem tDegreeSignRound_mixedBallSphere3_exact (a : ℕ) :
    SolvesNearLinearMC DegreeSignRoundInput (fun x y =>
      DegreeSignRoundInput.accepts x y ∧
      ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDirectedCutData.toDigraph Γ →
        IsMixedBallSphereGraph 3 Γ →
        (∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1) ^ (-(2 : ℝ) / 3) * (x.1.ellReal u) ^ 2 ≤
          mixedSphere3ExactConst * (x.1.n : ℝ) ^ ((1 : ℝ) / 3)) →
        let J := x.1.toDegreeRoundData
        let S := J.sepSet y.2.2.1
        let D : ℝ := ∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1)
        (S.card : ℝ) ≤
          1536 * Real.sqrt mixedSphere3ExactConst *
            D ^ ((1 : ℝ) / 3) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) *
            Real.sqrt (Real.log (8 * D / (x.1.n : ℝ)))) a :=
  (tDegreeSignRound a).mono fun x y hacc =>
    ⟨hacc, fun hbi hmix hE => accepts_degreeSign_mixedBallSphere3_exact_le x y hacc hbi hmix hE⟩

/-- Unified all-dimension (`d ≥ 2`) absolute constant for mixed ball–sphere & hollow-sphere graphs
(ZERO `d`-dependence, ZERO `L`, ZERO ply!). -/
noncomputable def mixedSphereAllDimConst : ℝ :=
  max (1179648 * Real.sqrt mixedSphere3ExactConst) 1000000000

lemma mixedSphereAllDimConst_pos : 0 < mixedSphereAllDimConst := by
  unfold mixedSphereAllDimConst
  exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)

open Classical in
/-- Helper (`d = 2` branch of `mixedBallSphere_allDim_exact_exists`): converts a `2/3`-component
separator `Z` on uniform `π` (`4 ≤ n`) into a balanced vertex cut `S` with
`1/6 ≤ min (π S) (π Sᶜ)` and `|∂⁺ S| ≤ 6 * |Z|`. -/
private lemma balanced_cut_of_componentSeparator_twoThirds {n : ℕ} (hn : 4 ≤ n)
    (Γ : SimpleGraph (Fin n)) {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ))
    {B : ℝ} (hsep : HasComponentSeparator Γ π B (2 / 3)) :
    ∃ S : Finset (Fin n),
      (1 / 6 : ℝ) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      ((Finset.univ.filter (fun v : Fin n => v ∈ Sᶜ ∧ ∃ u ∈ S, Γ.Adj u v)).card : ℝ) ≤ 6 * B := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨Z, hZ_card, hZ_comp⟩ := hsep
  have hpi_card : ∀ A : Finset (Fin n), π.measure A = (A.card : ℝ) / (n : ℝ) := fun A => by
    unfold ProbMeasure.measure
    calc ∑ v ∈ A, π v = ∑ _v ∈ A, (1 / (n : ℝ)) := Finset.sum_congr rfl fun v _ => hπ v
      _ = (A.card : ℝ) * (1 / (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (A.card : ℝ) / (n : ℝ) := mul_one_div _ _
  by_cases hZ_big : 1 / 6 ≤ π.measure Z
  · -- Heavy separator: `n ≤ 6 |Z| ≤ 6 B`, so any half-sized subset `S` works!
    obtain ⟨S, _, hS_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (show n / 2 ≤ (Finset.univ : Finset (Fin n)).card by rw [Finset.card_fin]; omega)
    refine ⟨S, ?_, ?_⟩
    · have hSc_card : Sᶜ.card = n - n / 2 := by
        rw [Finset.card_compl, Fintype.card_fin, hS_card]
      have hS_m : (1 / 6 : ℝ) ≤ π.measure S := by
        rw [hpi_card, hS_card, le_div_iff₀ hn_pos]
        have h1 : (n : ℝ) ≤ 6 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 6 * (n / 2))
        linarith
      have hSc_m : (1 / 6 : ℝ) ≤ π.measure Sᶜ := by
        rw [hpi_card, hSc_card, le_div_iff₀ hn_pos]
        have h1 : (n : ℝ) ≤ 6 * ((n - n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 6 * (n - n / 2))
        linarith
      exact le_min hS_m hSc_m
    · have hn_le : (n : ℝ) ≤ 6 * (Z.card : ℝ) := by
        rw [hpi_card, le_div_iff₀ hn_pos] at hZ_big; linarith
      have hbd_le : ((Finset.univ.filter (fun v : Fin n => v ∈ Sᶜ ∧ ∃ u ∈ S, Γ.Adj u v)).card : ℝ) ≤ (n : ℝ) := by
        have h1 : (Finset.univ.filter (fun v : Fin n => v ∈ Sᶜ ∧ ∃ u ∈ S, Γ.Adj u v)).card ≤ n :=
          (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
        exact_mod_cast h1
      linarith
  · -- Light separator: `π(Z) < 1/6`, greedily pack closed subsets of `Zᶜ` up to mass `5/6`.
    push Not at hZ_big
    let ValidA : Finset (Finset (Fin n)) :=
      (Zᶜ).powerset.filter (fun A =>
        (∀ u ∈ A, ∀ v ∈ Zᶜ, Γ.Adj u v → v ∈ A) ∧ π.measure A ≤ 5 / 6)
    have hemp_mem : ∅ ∈ ValidA := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
        fun _ h => absurd h (Finset.notMem_empty _), by simp [ProbMeasure.measure]; norm_num⟩
    obtain ⟨A, hA_mem, hA_max⟩ := ValidA.exists_max_image Finset.card ⟨∅, hemp_mem⟩
    have hA_sub : A ⊆ Zᶜ := Finset.mem_powerset.mp (Finset.mem_filter.mp hA_mem).1
    have hA_closed : ∀ u ∈ A, ∀ v ∈ Zᶜ, Γ.Adj u v → v ∈ A := (Finset.mem_filter.mp hA_mem).2.1
    have hA_hi : π.measure A ≤ 5 / 6 := (Finset.mem_filter.mp hA_mem).2.2
    have hA_lo : 1 / 6 ≤ π.measure A := by
      by_contra hlt; push Not at hlt
      have hZc_gt : 5 / 6 < π.measure Zᶜ := by
        have htot : π.measure Z + π.measure Zᶜ = 1 := by
          unfold ProbMeasure.measure; rw [Finset.sum_add_sum_compl, π.sum_eq_one]
        linarith
      have hne : (Zᶜ \ A).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hemp fun u _ _ => le_of_lt (π.pos u)
        unfold ProbMeasure.measure at hZc_gt hlt; linarith
      obtain ⟨v0, hv0⟩ := hne
      have hv0_Zc : v0 ∈ Zᶜ := (Finset.mem_sdiff.mp hv0).1
      have hv0_nA : v0 ∉ A := (Finset.mem_sdiff.mp hv0).2
      let v0sub : {v : Fin n // v ∉ Z} := ⟨v0, Finset.mem_compl.mp hv0_Zc⟩
      let c0 := (Γ.induce {v : Fin n | v ∉ Z}).connectedComponentMk v0sub
      let C0 : Finset (Fin n) := compVerts Γ Z c0
      have hC0_sub : C0 ⊆ Zᶜ := fun u hu =>
        Finset.mem_compl.mpr (Finset.mem_filter.mp hu).2.1
      have hv0_C0 : v0 ∈ C0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mp hv0_Zc, rfl⟩
      have hC0_closed : ∀ u ∈ C0, ∀ v ∈ Zᶜ, Γ.Adj u v → v ∈ C0 := by
        intro u hu v hv huv
        obtain ⟨_, hu_nZ, hcu⟩ := Finset.mem_filter.mp hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mp hv, ?_⟩
        rw [← hcu]
        exact (SimpleGraph.ConnectedComponent.eq).mpr
          (SimpleGraph.Adj.reachable (G := Γ.induce {x : Fin n | x ∉ Z})
            (u := ⟨u, hu_nZ⟩) (v := ⟨v, Finset.mem_compl.mp hv⟩) huv).symm
      have hA_disj : Disjoint A C0 := by
        rw [Finset.disjoint_left]
        intro u huA huC0
        obtain ⟨_, hu_nZ, hcu⟩ := Finset.mem_filter.mp huC0
        have hreach : (Γ.induce {v : Fin n | v ∉ Z}).Reachable ⟨u, hu_nZ⟩ v0sub :=
          (SimpleGraph.ConnectedComponent.eq).mp hcu
        obtain ⟨p⟩ := hreach
        -- Walk from `u ∈ A` inside `Zᶜ` stays in `A`!
        have hwalk : ∀ {a b : {v : Fin n // v ∉ Z}}
            (w : (Γ.induce {v : Fin n | v ∉ Z}).Walk a b), a.1 ∈ A → b.1 ∈ A := by
          intro a b w
          induction w with
          | nil => intro h; exact h
          | @cons x y z hxy _ ih =>
            intro hxA
            exact ih (hA_closed x.1 hxA y.1 (Finset.mem_compl.mpr y.2) hxy)
        exact hv0_nA (hwalk p huA)
      have hAC0_mass : π.measure (A ∪ C0) ≤ 5 / 6 := by
        have hadd : π.measure (A ∪ C0) = π.measure A + π.measure C0 := by
          unfold ProbMeasure.measure; exact Finset.sum_union hA_disj
        linarith [hZ_comp c0]
      have hAC0_mem : A ∪ C0 ∈ ValidA := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hA_sub hC0_sub),
          fun u hu v hv huv => ?_, hAC0_mass⟩
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact Finset.mem_union_left _ (hA_closed u h1 v hv huv)
        · exact Finset.mem_union_right _ (hC0_closed u h2 v hv huv)
      have hle := hA_max (A ∪ C0) hAC0_mem
      have hlt_card : A.card < (A ∪ C0).card := by
        rw [Finset.card_union_of_disjoint hA_disj]
        have : 0 < C0.card := Finset.card_pos.mpr ⟨v0, hv0_C0⟩
        omega
      omega
    refine ⟨A, ?_, ?_⟩
    · have hAc_lo : 1 / 6 ≤ π.measure Aᶜ := by
        have htot : π.measure A + π.measure Aᶜ = 1 := by
          unfold ProbMeasure.measure; rw [Finset.sum_add_sum_compl, π.sum_eq_one]
        linarith
      exact le_min hA_lo hAc_lo
    · have hbd_sub : Finset.univ.filter (fun v : Fin n => v ∈ Aᶜ ∧ ∃ u ∈ A, Γ.Adj u v) ⊆ Z := by
        intro v hv
        obtain ⟨_, hvAc, u, huA, huv⟩ := Finset.mem_filter.mp hv
        by_contra hv_nZ
        have hvA := hA_closed u huA v (Finset.mem_compl.mpr hv_nZ) huv
        exact (Finset.mem_compl.mp hvAc) hvA
      have hle : ((Finset.univ.filter (fun v : Fin n => v ∈ Aᶜ ∧ ∃ u ∈ A, Γ.Adj u v)).card : ℝ) ≤
          (Z.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hbd_sub)
      have hZ_nn : (0 : ℝ) ≤ (Z.card : ℝ) := Nat.cast_nonneg _
      linarith

open Classical in
/-- Helper (`d ≥ 4` branch of `mixedBallSphere_allDim_exact_exists`): transfers unconditional
hereditary `λ₂*` (`mixedBallSphere_unconditional_lambda2Star_sub_le`) via `round_trial_exists_good`
to a balanced cut with ZERO `d`-dependence and ZERO `√(log m)`. -/
private lemma mixedBallSphere_d4_exact_exists {n m d : ℕ} (hn : 4 ≤ n) (hd4 : 4 ≤ d)
    {G : Digraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (hmix : IsMixedBallSphereGraph d Γ)
    {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) :
    let D : ℝ := ∑ u : Fin n, ((deg Γ u : ℝ) + 1)
    ∃ S : Finset (Fin n),
      3 / (5 * 33554432 : ℝ) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      ((Finset.univ.filter (fun v : Fin n => v ∈ Sᶜ ∧ ∃ u ∈ S, Γ.Adj u v)).card : ℝ) ≤
        1000000000 * D ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) *
          Real.sqrt (Real.log (8 * D / (n : ℝ))) := by
  classical
  set D : ℝ := ∑ u : Fin n, ((deg Γ u : ℝ) + 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hD_ge_n : (n : ℝ) ≤ D := by
    calc (n : ℝ) = ∑ _u : Fin n, (1 : ℝ) := by simp
      _ ≤ D := Finset.sum_le_sum fun u _ => by linarith [Nat.cast_nonneg (α := ℝ) (deg Γ u)]
  have hD_pos : 0 < D := lt_of_lt_of_le hn_pos hD_ge_n
  have hpi_half : ∀ v : Fin n, π v ≤ 1 / 2 := fun v => by
    rw [hπ v]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
  set lam : ℝ := 4194304 * (D / (n : ℝ) ^ 2) ^ ((2 : ℝ) / d)
  have hlam_pos : 0 < lam := mul_pos (by norm_num) (Real.rpow_pos_of_pos (div_pos hD_pos (sq_pos_of_pos hn_pos)) _)
  -- Step 1: Transfer hereditary `λ₂* ≤ lam` to `γ_{5/3}(G, π, vertexCapacities G π) ≤ 4 * lam`.
  have hhered_gam : ∀ (k : ℕ) (ι : Fin k ↪ Fin n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * π (ι i)) →
      gammaInfty (bidirectedDigraph (Γ.comap ι)) μ
        (vertexCostCapacities _
          (fun i => π (ι i) * μ i / π (ι i))
          (fun i => div_pos (mul_pos (π.pos (ι i)) (μ.pos i)) (π.pos (ι i)))) ≤ 2 * lam := by
    intro k ι μ hμ
    have hcap_eq :
        vertexCostCapacities (bidirectedDigraph (Γ.comap ι))
          (fun i => π (ι i) * μ i / π (ι i))
          (fun i => div_pos (mul_pos (π.pos (ι i)) (μ.pos i)) (π.pos (ι i))) =
        vertexCapacities (bidirectedDigraph (Γ.comap ι)) μ := by
      simp only [vertexCostCapacities, vertexCapacities]
      congr 1; funext i; congr 1
      exact mul_div_cancel_left₀ _ (ne_of_gt (π.pos (ι i)))
    rw [hcap_eq, gammaInfty_eq_two_lambda2Star (isBidirectedOf_bidirectedDigraph (Γ.comap ι)) μ]
    have h1 := mixedBallSphere_unconditional_lambda2Star_sub_le hn hd4 hmix ι μ fun i => by
      have hi := hμ i; rw [hπ (ι i), mul_one_div] at hi; exact hi
    linarith
  have hgam_le : gammaKappa G π (vertexCapacities G π) (5 / 3) ≤ 4 * lam := by
    have htr := gamma_balanced_le_two_of_hereditary_gammaInfty hbi π hpi_half π.pos
      (by linarith) hhered_gam
    change gammaKappa G π (vertexCapacities G π) (5 / 3) ≤ 2 * (2 * lam) at htr
    linarith
  -- Step 2: Pick a `(5/3)`-balanced embedding `f` with `embedCost ≤ 8 * lam` and round!
  have hne_bal : ∃ f0 : Fin n → Fin n → ℝ, IsBalanced π (5 / 3) f0 := by
    refine (exists_isBalanced_iff π (by norm_num : (1 : ℝ) ≤ 5 / 3)).mpr ⟨by omega, fun v => ?_⟩
    rw [hπ v]
    have : (1 : ℝ) / (n : ℝ) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
    linarith
  obtain ⟨f0, hf0⟩ := hne_bal
  have hSet_ne : { r : ℝ | ∃ f : Fin n → Fin n → ℝ,
      IsBalanced π (5 / 3) f ∧ r = embedCost G (vertexCapacities G π) f }.Nonempty :=
    ⟨embedCost G (vertexCapacities G π) f0, f0, hf0, rfl⟩
  obtain ⟨r, ⟨f, hf_bal, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hSet_ne (show gammaKappa G π (vertexCapacities G π) (5 / 3) < 8 * lam by linarith)
  set δ : ℝ := (D / (n : ℝ) ^ 2) ^ ((1 : ℝ) / d)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hD_pos (sq_pos_of_pos hn_pos)) _
  have hcert_ex : ∀ ξ : Fin n → Bool,
      ∃ yV yE φ, IsDualCert G (vertexCapacities G π)
        (fun e => |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)|) yV yE φ ∧
        dualObj G (vertexCapacities G π) yV yE ≤
          2 * circCost G (vertexCapacities G π)
            (fun e => |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)|) + δ := by
    intro ξ
    obtain ⟨yV, yE, φ, hc, ho⟩ := exists_dualCert_near_opt G (vertexCapacities G π)
      (fun e => abs_nonneg _) hδ_pos
    have hnn := circCost_nonneg G (vertexCapacities G π)
      (fun e => |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)|)
    exact ⟨yV, yE, φ, hc, by linarith⟩
  let yV : (Fin n → Bool) → Fin n → ℝ := fun ξ => Classical.choose (hcert_ex ξ)
  let yE : (Fin n → Bool) → Fin m → ℝ := fun ξ => Classical.choose (Classical.choose_spec (hcert_ex ξ))
  let φ : (Fin n → Bool) → Fin n → ℝ := fun ξ =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hcert_ex ξ)))
  have hcert_ok : ∀ ξ, IsDualCert G (vertexCapacities G π)
      (fun e => |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)|) (yV ξ) (yE ξ) (φ ξ) :=
    fun ξ => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcert_ex ξ)))).1
  have hcert_cost : ∀ ξ, dualObj G (vertexCapacities G π) (yV ξ) (yE ξ) ≤
      2 * circCost G (vertexCapacities G π)
        (fun e => |gRad π f ξ (G.tail e) - gRad π f ξ (G.head e)|) + δ :=
    fun ξ => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcert_ex ξ)))).2
  obtain ⟨ξ, sgn, t, hS_bal, hS_exp⟩ := round_trial_exists_good G π (vertexCapacities G π)
    (by norm_num : (1 : ℝ) ≤ 5 / 3) (le_of_lt hδ_pos) hf_bal.1.1
    (by linarith [hf_bal.1.2]) (by linarith [hf_bal.1.2]) hf_bal.2 yV yE φ hcert_ok hcert_cost
  let S : Finset (Fin n) := Finset.univ.filter
    (fun v => (if sgn then φ ξ v + gRad π f ξ v else φ ξ v - gRad π f ξ v) ≤ t)
  let S' : Finset (Fin n) :=
    if π.measure (G.outBoundary S) ≤ π.measure (G.outBoundary Sᶜ) then S else Sᶜ
  have hS'_bal : min (π.measure S') (π.measure S'ᶜ) = min (π.measure S) (π.measure Sᶜ) := by
    dsimp only [S']; split_ifs
    · rfl
    · rw [compl_compl, min_comm]
  have hS'_bd : π.measure (G.outBoundary S') =
      min (π.measure (G.outBoundary S)) (π.measure (G.outBoundary Sᶜ)) := by
    dsimp only [S']; split_ifs with h
    · exact (min_eq_left h).symm
    · exact (min_eq_right (le_of_not_ge h)).symm
  refine ⟨S', ?_, ?_⟩
  · rw [hS'_bal]
    have : 3 / (5 * 33554432 : ℝ) ≤ 1 / (65536 * ((5 : ℝ) / 3)) := by norm_num
    exact this.trans hS_bal
  · -- Convert `expansion G π (vertexCapacities G π) S` to `|∂⁺ S'|` and bound `ballEntropyProfile`.
    have hM_le : capRatioMax G π (vertexCapacities G π) ≤ 1 := capRatioMax_vertexCapacities_le_one G π
    have hXi_le : ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤
        Real.log (8 * D / (n : ℝ)) := by
      rw [shadowGraph_vertexCapacities_bidirected hbi π]
      have hedge : (∑ v : Fin n, (deg Γ v : ℝ)) ≤ 2 * (((D - (n : ℝ)) / (2 * (n : ℝ)))) * (n : ℝ) := by
        have hsum_eq : D = (∑ v : Fin n, (deg Γ v : ℝ)) + (n : ℝ) := by
          dsimp only [D]; rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
        have hrew : 2 * ((D - (n : ℝ)) / (2 * (n : ℝ))) * (n : ℝ) = D - (n : ℝ) := by
          field_simp [ne_of_gt hn_pos]
        linarith
      have h1 := ballEntropyProfile_uniform_le_two_add_log (by omega : 2 ≤ n) hπ Γ
        (div_nonneg (by linarith) (by positivity)) hedge
      have harg : 1 + 2 * ((D - (n : ℝ)) / (2 * (n : ℝ))) = D / (n : ℝ) := by
        field_simp [ne_of_gt hn_pos]; ring
      rw [harg] at h1
      have hlog8 := two_lt_log_eight
      have hlog_eq : Real.log (8 * D / (n : ℝ)) = Real.log 8 + Real.log (D / (n : ℝ)) := by
        rw [mul_div_assoc, Real.log_mul (by norm_num) (ne_of_gt (div_pos hD_pos hn_pos))]
      linarith
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (8 * D / (n : ℝ)) := by
      have h8le : (8 : ℝ) ≤ 8 * D / (n : ℝ) := by rw [le_div_iff₀ hn_pos]; linarith
      linarith [two_lt_log_eight, Real.log_le_log (by norm_num) h8le]
    have hsqrt_log_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (8 * D / (n : ℝ))) := by
      calc (1 : ℝ) = Real.sqrt 1 := by simp
        _ ≤ Real.sqrt (Real.log (8 * D / (n : ℝ))) := Real.sqrt_le_sqrt hlog_ge1
    have hXi_pos : 0 < ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) :=
      lt_trans zero_lt_one (one_lt_ballEntropyProfile π _)
    have hrad_le : embedCost G (vertexCapacities G π) f * capRatioMax G π (vertexCapacities G π) *
        ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤
        (8 * 4194304) * δ ^ 2 * Real.log (8 * D / (n : ℝ)) := by
      have h1 : embedCost G (vertexCapacities G π) f * capRatioMax G π (vertexCapacities G π) ≤ 8 * lam :=
        (mul_le_of_le_one_right (embedCost_nonneg G _ f) hM_le).trans (le_of_lt hr_lt)
      have h2 := mul_le_mul h1 hXi_le (le_of_lt hXi_pos) (by linarith)
      have hδ2 : δ ^ 2 = (D / (n : ℝ) ^ 2) ^ ((2 : ℝ) / d) := by
        dsimp only [δ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (le_of_lt hD_pos) (sq_nonneg _))]
        congr 1; push_cast; ring
      refine h2.trans_eq ?_
      dsimp only [lam]; rw [← hδ2]; ring
    have hsqrt_le : Real.sqrt (embedCost G (vertexCapacities G π) f *
        capRatioMax G π (vertexCapacities G π) *
        ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) ≤
        8192 * δ * Real.sqrt (Real.log (8 * D / (n : ℝ))) := by
      calc _ ≤ Real.sqrt ((8 * 4194304) * δ ^ 2 * Real.log (8 * D / (n : ℝ))) :=
            Real.sqrt_le_sqrt hrad_le
        _ = Real.sqrt (8 * 4194304) * Real.sqrt (δ ^ 2) * Real.sqrt (Real.log (8 * D / (n : ℝ))) := by
            rw [Real.sqrt_mul (mul_nonneg (by norm_num) (sq_nonneg _)), Real.sqrt_mul (by norm_num)]
        _ = Real.sqrt (8 * 4194304) * δ * Real.sqrt (Real.log (8 * D / (n : ℝ))) := by
            rw [Real.sqrt_sq (le_of_lt hδ_pos)]
        _ ≤ 8192 * δ * Real.sqrt (Real.log (8 * D / (n : ℝ))) := by
            have h8k : Real.sqrt (8 * 4194304 : ℝ) ≤ 8192 := by
              rw [Real.sqrt_le_left (by norm_num)]; norm_num
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h8k (le_of_lt hδ_pos)) (Real.sqrt_nonneg _)
    have hexp_le : expansion G π (vertexCapacities G π) S ≤
        1000000000 * δ * Real.sqrt (Real.log (8 * D / (n : ℝ))) := by
      have h64 : 64 * δ ≤ 64 * δ * Real.sqrt (Real.log (8 * D / (n : ℝ))) := by
        have := mul_le_mul_of_nonneg_left hsqrt_log_ge1 (by linarith : 0 ≤ 64 * δ)
        linarith
      have hterm_nn : 0 ≤ δ * Real.sqrt (Real.log (8 * D / (n : ℝ))) :=
        mul_nonneg (le_of_lt hδ_pos) (Real.sqrt_nonneg _)
      linarith
    -- Relate `|∂⁺ S'| / n ≤ expansion G π (vertexCapacities G π) S`.
    have hcard_le_exp :
        ((Finset.univ.filter (fun v : Fin n => v ∈ S'ᶜ ∧ ∃ u ∈ S', Γ.Adj u v)).card : ℝ) ≤
          (n : ℝ) * expansion G π (vertexCapacities G π) S := by
      have hdir : expansion G π (vertexCapacities G π) S = directedVertexExpansion G π S :=
        expansion_vertexCapacities G π S
      rw [hdir]
      unfold directedVertexExpansion
      rw [← hS'_bd]
      have hmin_pos : 0 < min (π.measure S) (π.measure Sᶜ) := lt_of_lt_of_le (by norm_num) hS_bal
      have hmin_le1 : min (π.measure S) (π.measure Sᶜ) ≤ 1 :=
        (min_le_left _ _).trans (π.measure_le_one S)
      have hbd_eq : G.outBoundary S' =
          Finset.univ.filter (fun v : Fin n => v ∈ S'ᶜ ∧ ∃ u ∈ S', Γ.Adj u v) := by
        ext v; simp only [Digraph.outBoundary, Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun _ => ?_
        constructor
        · rintro ⟨e, heS, hev⟩
          exact ⟨G.tail e, heS, by simpa [hev] using hbi.adj_of_arc e⟩
        · rintro ⟨u, huS, huv⟩
          obtain ⟨e, hte, hhe⟩ := hbi.exists_arc u v huv
          exact ⟨e, by rwa [hte], hhe⟩
      have hmeas_bd : π.measure (G.outBoundary S') =
          ((Finset.univ.filter (fun v : Fin n => v ∈ S'ᶜ ∧ ∃ u ∈ S', Γ.Adj u v)).card : ℝ) / (n : ℝ) := by
        rw [hbd_eq]; unfold ProbMeasure.measure
        calc ∑ v ∈ _, π v = ∑ _v ∈ _, (1 / (n : ℝ)) := Finset.sum_congr rfl fun v _ => hπ v
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      rw [hmeas_bd]
      have hle_div :
          ((Finset.univ.filter (fun v : Fin n => v ∈ S'ᶜ ∧ ∃ u ∈ S', Γ.Adj u v)).card : ℝ) / (n : ℝ) ≤
            ((Finset.univ.filter (fun v : Fin n => v ∈ S'ᶜ ∧ ∃ u ∈ S', Γ.Adj u v)).card : ℝ) / (n : ℝ) /
              min (π.measure S) (π.measure Sᶜ) :=
        le_div_self (div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos)) hmin_pos hmin_le1
      have hmul := mul_le_mul_of_nonneg_left hle_div (le_of_lt hn_pos)
      rwa [mul_div_cancel₀ _ (ne_of_gt hn_pos)] at hmul
    have hn_delta : (n : ℝ) * δ = D ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
      dsimp only [δ]
      rw [Real.div_rpow (le_of_lt hD_pos) (sq_nonneg _),
        ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (le_of_lt hn_pos)]
      have he : ((2 : ℕ) : ℝ) * ((1 : ℝ) / d) = (2 : ℝ) / d := by push_cast; ring
      rw [he, Real.rpow_sub hn_pos, Real.rpow_one]
      have hne : (n : ℝ) ^ ((2 : ℝ) / d) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn_pos _)
      field_simp [hne]
    calc ((Finset.univ.filter (fun v : Fin n => v ∈ S'ᶜ ∧ ∃ u ∈ S', Γ.Adj u v)).card : ℝ)
        ≤ (n : ℝ) * expansion G π (vertexCapacities G π) S := hcard_le_exp
      _ ≤ (n : ℝ) * (1000000000 * δ * Real.sqrt (Real.log (8 * D / (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left hexp_le (le_of_lt hn_pos)
      _ = 1000000000 * ((n : ℝ) * δ) * Real.sqrt (Real.log (8 * D / (n : ℝ))) := by ring
      _ = 1000000000 * D ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) *
            Real.sqrt (Real.log (8 * D / (n : ℝ))) := by rw [hn_delta]; ring

open Classical in
/-- **UNIFIED ALL-DIMENSION (`d ≥ 2`) EXACT MIXED BALL–SPHERE SEPARATOR THEOREM
(`mixedBallSphere_allDim_exact_exists`)**:
for EVERY dimension `d ≥ 2`, EVERY `n ≥ 4`, EVERY mixed ball–sphere graph `IsMixedBallSphereGraph d Γ`
(ZERO nesting height `L`, ZERO ply, ZERO `d`-dependence, ZERO `√(log m)`!), bidirected
realization `G`, and uniform measure `π(v) = 1 / n`, there exists a constant-fraction balanced
vertex cut `S` (`3 / (5 * 33554432) ≤ min (π S) (π Sᶜ)`) of out-boundary size:
`≤ mixedSphereAllDimConst · (2m + n)^{1/d} · n^{1 - 2/d} · √(log(8 (2m + n) / n))`! -/
theorem mixedBallSphere_allDim_exact_exists {n m d : ℕ} (hn : 4 ≤ n) (hd2 : 2 ≤ d)
    {G : Digraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (hmix : IsMixedBallSphereGraph d Γ)
    {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) :
    let D : ℝ := ∑ u : Fin n, ((deg Γ u : ℝ) + 1)
    ∃ S : Finset (Fin n),
      3 / (5 * 33554432 : ℝ) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      ((Finset.univ.filter (fun v : Fin n => v ∈ Sᶜ ∧ ∃ u ∈ S, Γ.Adj u v)).card : ℝ) ≤
        mixedSphereAllDimConst * D ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) *
          Real.sqrt (Real.log (8 * D / (n : ℝ))) := by
  set D : ℝ := ∑ u : Fin n, ((deg Γ u : ℝ) + 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hD_ge_n : (n : ℝ) ≤ D := by
    calc (n : ℝ) = ∑ _u : Fin n, (1 : ℝ) := by simp
      _ ≤ D := Finset.sum_le_sum fun u _ => by linarith [Nat.cast_nonneg (α := ℝ) (deg Γ u)]
  have hD_pos : 0 < D := lt_of_lt_of_le hn_pos hD_ge_n
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (8 * D / (n : ℝ)) := by
    have h8le : (8 : ℝ) ≤ 8 * D / (n : ℝ) := by rw [le_div_iff₀ hn_pos]; linarith
    linarith [two_lt_log_eight, Real.log_le_log (by norm_num) h8le]
  have hsqrt_log_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (8 * D / (n : ℝ))) := by
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (Real.log (8 * D / (n : ℝ))) := Real.sqrt_le_sqrt hlog_ge1
  by_cases hd2_eq : d = 2
  · subst hd2_eq
    have hsep := mixedBallSphere_unconditional_hasComponentSeparator_optimal (by decide : 2 ≤ 2) Γ π hmix
    obtain ⟨S, hS_bal, hS_card⟩ := balanced_cut_of_componentSeparator_twoThirds hn Γ hπ hsep
    refine ⟨S, (by norm_num : 3 / (5 * 33554432 : ℝ) ≤ 1 / 6).trans hS_bal, ?_⟩
    have hsqrt2 : Real.sqrt (2 : ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hexp0 : (1 : ℝ) - (2 : ℝ) / (2 : ℕ) = 0 := by norm_num
    rw [hexp0, Real.rpow_zero, mul_one]
    have hD12_nn : 0 ≤ D ^ ((1 : ℝ) / (2 : ℕ)) := Real.rpow_nonneg (le_of_lt hD_pos) _
    have h1 : 6 * (49152 * Real.sqrt ((2 : ℕ) : ℝ) * D ^ ((1 : ℝ) / (2 : ℕ)) * (n : ℝ) ^ (1 - (2 : ℝ) / (2 : ℕ))) ≤
        1000000000 * D ^ ((1 : ℝ) / (2 : ℕ)) := by
      rw [hexp0, Real.rpow_zero, mul_one]
      have hnum : 6 * (49152 * Real.sqrt ((2 : ℕ) : ℝ)) ≤ 1000000000 := by
        push_cast; linarith
      calc 6 * (49152 * Real.sqrt ((2 : ℕ) : ℝ) * D ^ ((1 : ℝ) / (2 : ℕ)))
          = (6 * (49152 * Real.sqrt ((2 : ℕ) : ℝ))) * D ^ ((1 : ℝ) / (2 : ℕ)) := by ring
        _ ≤ 1000000000 * D ^ ((1 : ℝ) / (2 : ℕ)) := mul_le_mul_of_nonneg_right hnum hD12_nn
    have h2 : 1000000000 * D ^ ((1 : ℝ) / (2 : ℕ)) ≤
        mixedSphereAllDimConst * D ^ ((1 : ℝ) / (2 : ℕ)) * Real.sqrt (Real.log (8 * D / (n : ℝ))) := by
      have hc : (1000000000 : ℝ) ≤ mixedSphereAllDimConst := le_max_right _ _
      calc 1000000000 * D ^ ((1 : ℝ) / (2 : ℕ))
          ≤ mixedSphereAllDimConst * D ^ ((1 : ℝ) / (2 : ℕ)) := mul_le_mul_of_nonneg_right hc hD12_nn
        _ = mixedSphereAllDimConst * D ^ ((1 : ℝ) / (2 : ℕ)) * 1 := (mul_one _).symm
        _ ≤ mixedSphereAllDimConst * D ^ ((1 : ℝ) / (2 : ℕ)) * Real.sqrt (Real.log (8 * D / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hsqrt_log_ge1 (mul_nonneg (le_of_lt mixedSphereAllDimConst_pos) hD12_nn)
    exact hS_card.trans (h1.trans h2)
  · by_cases hd3_eq : d = 3
    · subst hd3_eq
      obtain ⟨S, hS_bal, hS_card⟩ := mixedBallSphere3_exact_degreeSign_separator_exists hn hbi hmix hπ
      refine ⟨S, hS_bal, ?_⟩
      have hexp : (1 : ℝ) - (2 : ℝ) / (3 : ℕ) = (1 : ℝ) / 3 := by norm_num
      have hexpD : (1 : ℝ) / (3 : ℕ) = (1 : ℝ) / 3 := by norm_num
      rw [hexp, hexpD]
      have hfac_nn : 0 ≤ D ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt (Real.log (8 * D / (n : ℝ))) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hD_pos) _) (Real.rpow_nonneg (le_of_lt hn_pos) _))
          (Real.sqrt_nonneg _)
      have hc : 1179648 * Real.sqrt mixedSphere3ExactConst ≤ mixedSphereAllDimConst := le_max_left _ _
      have hmul := mul_le_mul_of_nonneg_right hc hfac_nn
      linarith [show (1179648 * Real.sqrt mixedSphere3ExactConst) *
            (D ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt (Real.log (8 * D / (n : ℝ)))) =
          (1179648 * Real.sqrt mixedSphere3ExactConst) * D ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) *
            Real.sqrt (Real.log (8 * D / (n : ℝ))) by ring,
        show mixedSphereAllDimConst *
            (D ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt (Real.log (8 * D / (n : ℝ)))) =
          mixedSphereAllDimConst * D ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) *
            Real.sqrt (Real.log (8 * D / (n : ℝ))) by ring]
    · have hd4 : 4 ≤ d := by omega
      obtain ⟨S, hS_bal, hS_card⟩ := mixedBallSphere_d4_exact_exists hn hd4 hbi hmix hπ
      refine ⟨S, hS_bal, ?_⟩
      have hfac_nn : 0 ≤ D ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) * Real.sqrt (Real.log (8 * D / (n : ℝ))) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hD_pos) _) (Real.rpow_nonneg (le_of_lt hn_pos) _))
          (Real.sqrt_nonneg _)
      have hc : (1000000000 : ℝ) ≤ mixedSphereAllDimConst := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_right hc hfac_nn
      linarith [show (1000000000 : ℝ) *
            (D ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) * Real.sqrt (Real.log (8 * D / (n : ℝ)))) =
          1000000000 * D ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) *
            Real.sqrt (Real.log (8 * D / (n : ℝ))) by ring,
        show mixedSphereAllDimConst *
            (D ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) * Real.sqrt (Real.log (8 * D / (n : ℝ)))) =
          mixedSphereAllDimConst * D ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) *
            Real.sqrt (Real.log (8 * D / (n : ℝ))) by ring]

open Classical in
/-- **UNIFIED ALL-DIMENSION (`d ≥ 2`) EXACT HOLLOW-SPHERE SEPARATOR THEOREM**:
immediate specialization of `mixedBallSphere_allDim_exact_exists` to `IsSphereGraph d Γ`. -/
theorem sphereGraph_allDim_exact_exists {n m d : ℕ} (hn : 4 ≤ n) (hd2 : 2 ≤ d)
    {G : Digraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (hsph : IsSphereGraph d Γ)
    {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) :
    let D : ℝ := ∑ u : Fin n, ((deg Γ u : ℝ) + 1)
    ∃ S : Finset (Fin n),
      3 / (5 * 33554432 : ℝ) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      ((Finset.univ.filter (fun v : Fin n => v ∈ Sᶜ ∧ ∃ u ∈ S, Γ.Adj u v)).card : ℝ) ≤
        mixedSphereAllDimConst * D ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) *
          Real.sqrt (Real.log (8 * D / (n : ℝ))) :=
  mixedBallSphere_allDim_exact_exists hn hd2 hbi hsph.isMixedBallSphereGraph hπ

end Corollaries

end Formalgo.Algorithms.DirectedSpectralCuts.Math
