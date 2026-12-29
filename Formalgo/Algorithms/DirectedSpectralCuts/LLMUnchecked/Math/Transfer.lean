import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.DualCert

set_option linter.all false

/-!
# From Unbalanced to Balanced Programs (Lemma 10.2 & Theorem 10.3)

Pure-mathematics formalization of Section 10 of Spalding-Jamieson,
*Almost-Linear Time Convex Flows and Directed Spectral Cuts*:

- Isometric dimension compression (`compress_embedding`) mapping any `k`-dimensional
  embedding of `Fin n` into `Fin n → Fin n → ℝ` while preserving all norms, pairwise
  squared distances, and `π`-centring.
- **Lemma 10.2** (`config_tilt_step`): tilting unit-vector configurations `(a, b)` along
  an unbalanced embedding on `U = {v | a(v) > 0}` decreases `ā` while increasing
  `embedCost` by at most `(4/3) t² ā cost_{ca/ā}(z|_U)`.
- **Theorem 10.3** (`gamma_balanced_le_two_of_hereditary_gammaInfty`): on an undirected
  `SimpleGraph (Fin n)` with vertex costs `w`, if every nonempty induced subgraph
  `Γ[U]` and probability measure `μ ≤ 2π` on `U` satisfies `γ_∞(Γ[U], μ, w μ / π) ≤ λ`,
  then `γ_{5/3}(G, π, w) ≤ 2 λ`.
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

/-! ## Isometric Dimension Compression into `Fin n` -/

private theorem sum_pad_fin {n d : ℕ} (hd : d ≤ n) (x : Fin d → ℝ) :
    ∑ j : Fin n, (if hj : j.val < d then x ⟨j.val, hj⟩ else 0) = ∑ j : Fin d, x j := by
  have h1 : ∑ j : Fin n, (if hj : j.val < d then x ⟨j.val, hj⟩ else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < d),
        if hj : j.val < d then x ⟨j.val, hj⟩ else 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> rfl
  rw [h1]
  refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_univ _
  · intro j₁ _ j₂ _ h
    simpa [Fin.ext_iff] using h
  · intro j _
    exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hd⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
  · intro j hj
    have hlt : j.val < d := (Finset.mem_filter.mp hj).2
    simp [hlt]

/-- Every `k`-dimensional embedding `b : Fin n → Fin k → ℝ` of `Fin n` can be
isometrically compressed into `Fin n → Fin n → ℝ`, preserving all vertex norms,
pairwise squared distances, and `π`-centring. -/
theorem compress_embedding {n k : ℕ} (π : ProbMeasure n) (b : Fin n → Fin k → ℝ) :
    ∃ b' : Fin n → Fin n → ℝ,
      (∀ v : Fin n, vecNormSq (b' v) = vecNormSq (b v)) ∧
      (∀ u v : Fin n, sqDist b' u v = sqDist b u v) ∧
      (IsCentred π b → IsCentred π b') := by
  classical
  let vEmb : Fin n → EuclideanSpace ℝ (Fin k) := fun v => WithLp.toLp 2 (b v)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := Submodule.span ℝ (Set.range vEmb)
  have hd : Module.finrank ℝ W ≤ n := by
    have h1 := finrank_span_le_card (R := ℝ) (Set.range vEmb)
    have h2 : (Set.range vEmb).toFinset = Finset.univ.image vEmb := by
      ext x
      simp
    rw [h2] at h1
    exact h1.trans (Finset.card_image_le.trans (by simp))
  let d : ℕ := Module.finrank ℝ W
  let e : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ W).repr
  let w : Fin n → W := fun v => ⟨vEmb v, Submodule.subset_span ⟨v, rfl⟩⟩
  let b' : Fin n → Fin n → ℝ :=
    fun v j => if hj : j.val < d then (e (w v)).ofLp ⟨j.val, hj⟩ else 0
  have hnorm_lp : ∀ u : Fin k → ℝ, ‖WithLp.toLp 2 u‖ ^ 2 = vecNormSq u := by
    intro u
    rw [PiLp.norm_sq_eq_of_L2]
    unfold vecNormSq
    apply Finset.sum_congr rfl
    intro j _
    simp [Real.norm_eq_abs, sq_abs]
  have hnorm_d : ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 = ∑ j : Fin d, (z.ofLp j) ^ 2 := by
    intro z
    rw [PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro j _
    simp [Real.norm_eq_abs, sq_abs]
  refine ⟨b', ?_, ?_, ?_⟩
  · intro v
    unfold vecNormSq
    have hpad : ∑ j : Fin n, (b' v j) ^ 2 = ∑ j : Fin d, ((e (w v)).ofLp j) ^ 2 := by
      have h1 : ∀ j : Fin n, (b' v j) ^ 2 =
          if hj : j.val < d then ((e (w v)).ofLp ⟨j.val, hj⟩) ^ 2 else 0 := by
        intro j
        dsimp only [b']
        split_ifs
        · rfl
        · ring
      simp_rw [h1]
      exact sum_pad_fin hd (fun j => ((e (w v)).ofLp j) ^ 2)
    rw [hpad, ← hnorm_d, e.norm_map]
    exact hnorm_lp (b v)
  · intro u v
    unfold sqDist
    have hpad : ∑ j : Fin n, (b' u j - b' v j) ^ 2 =
        ∑ j : Fin d, ((e (w u - w v)).ofLp j) ^ 2 := by
      have h1 : ∀ j : Fin n, (b' u j - b' v j) ^ 2 =
          if hj : j.val < d then ((e (w u - w v)).ofLp ⟨j.val, hj⟩) ^ 2 else 0 := by
        intro j
        dsimp only [b']
        split_ifs with hj
        · rw [map_sub]
          rfl
        · ring
      simp_rw [h1]
      exact sum_pad_fin hd (fun j => ((e (w u - w v)).ofLp j) ^ 2)
    rw [hpad, ← hnorm_d, e.norm_map]
    have hsub : ((w u - w v : W) : EuclideanSpace ℝ (Fin k)) =
        WithLp.toLp 2 (fun j => b u j - b v j) := by
      apply PiLp.ext
      intro j
      rfl
    change ‖((w u - w v : W) : EuclideanSpace ℝ (Fin k))‖ ^ 2 = ∑ j : Fin k, (b u j - b v j) ^ 2
    rw [hsub, hnorm_lp]
    rfl
  · intro hcent j
    dsimp only [b']
    split_ifs with hj
    · have hsum_w : ∑ v : Fin n, π v • w v = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        apply PiLp.ext
        intro i
        change (∑ v : Fin n, (π v • vEmb v)).ofLp i = 0
        have hcoord : (∑ v : Fin n, (π v • vEmb v)).ofLp i = ∑ v : Fin n, π v * b v i := by
          simp [vEmb]
        rw [hcoord, hcent i]
      have he0 : e (∑ v : Fin n, π v • w v) = 0 := by rw [hsum_w, map_zero]
      rw [map_sum] at he0
      have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z.ofLp ⟨j.val, hj⟩) he0
      simpa [map_smul, smul_eq_mul] using hcoord
    · simp

/-! ## Configurations and Lemma 10.2 (Tilting Step) -/

/-- A unit-vector configuration `p = (a, b)` on `Fin n` with `a(v) ≥ 0`,
`a(v)² + ‖b(v)‖₂² = 1`, and `∑_v π(v) b(v) = 0` (§10). -/
def IsConfig {n : ℕ} (π : ProbMeasure n) (p : (Fin n → ℝ) × (Fin n → Fin n → ℝ)) : Prop :=
  (∀ v : Fin n, 0 ≤ p.1 v) ∧
    (∀ v : Fin n, (p.1 v) ^ 2 + vecNormSq (p.2 v) = 1) ∧
    IsCentred π p.2

/-- Mean first coordinate `ā = ∑_v π(v) a(v)` of a configuration `p = (a, b)`. -/
def configMean {n : ℕ} (π : ProbMeasure n) (p : (Fin n → ℝ) × (Fin n → Fin n → ℝ)) : ℝ :=
  ∑ v : Fin n, π v * p.1 v

/-- View a configuration `(a, b)` as an `(n + 1)`-dimensional embedding `v ↦ (a(v), b(v))`. -/
def pairEmbed {n : ℕ} (p : (Fin n → ℝ) × (Fin n → Fin n → ℝ)) :
    Fin n → Fin (n + 1) → ℝ :=
  fun v j => Fin.cases (p.1 v) (p.2 v) j

theorem vecNormSq_pairEmbed {n : ℕ} (p : (Fin n → ℝ) × (Fin n → Fin n → ℝ)) (v : Fin n) :
    vecNormSq (pairEmbed p v) = (p.1 v) ^ 2 + vecNormSq (p.2 v) := by
  unfold vecNormSq pairEmbed
  rw [Fin.sum_univ_succ]
  simp

theorem sqDist_pairEmbed {n : ℕ} (p : (Fin n → ℝ) × (Fin n → Fin n → ℝ)) (u v : Fin n) :
    sqDist (pairEmbed p) u v = (p.1 u - p.1 v) ^ 2 + sqDist p.2 u v := by
  unfold sqDist pairEmbed
  rw [Fin.sum_univ_succ]
  simp

theorem config_a_le_one {n : ℕ} {π : ProbMeasure n}
    {p : (Fin n → ℝ) × (Fin n → Fin n → ℝ)} (hp : IsConfig π p) (v : Fin n) :
    p.1 v ≤ 1 := by
  have hsq : (p.1 v) ^ 2 ≤ 1 := by linarith [hp.2.1 v, vecNormSq_nonneg (p.2 v)]
  nlinarith [hp.1 v]

theorem configMean_nonneg {n : ℕ} {π : ProbMeasure n}
    {p : (Fin n → ℝ) × (Fin n → Fin n → ℝ)} (hp : IsConfig π p) :
    0 ≤ configMean π p :=
  Finset.sum_nonneg (fun v _ => mul_nonneg (le_of_lt (π.pos v)) (hp.1 v))

theorem configMean_le_one {n : ℕ} {π : ProbMeasure n}
    {p : (Fin n → ℝ) × (Fin n → Fin n → ℝ)} (hp : IsConfig π p) :
    configMean π p ≤ 1 := by
  calc
    configMean π p = ∑ v : Fin n, π v * p.1 v := rfl
    _ ≤ ∑ v : Fin n, π v * 1 :=
          Finset.sum_le_sum (fun v _ =>
            mul_le_mul_of_nonneg_left (config_a_le_one hp v) (le_of_lt (π.pos v)))
    _ = 1 := by simp [π.sum_eq_one]

/-- Helper inequality: for `r ∈ [0, 1]`, `1 - r ≤ √(1 - r) ≤ 1 - r / 2`. -/
private theorem sqrt_one_sub_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    1 - r ≤ Real.sqrt (1 - r) ∧ Real.sqrt (1 - r) ≤ 1 - r / 2 := by
  have hs_nn : 0 ≤ Real.sqrt (1 - r) := Real.sqrt_nonneg _
  have hs_sq : Real.sqrt (1 - r) ^ 2 = 1 - r := Real.sq_sqrt (by linarith)
  constructor
  · nlinarith
  · nlinarith

/-- Helper inequality for Lemma 10.2: if `t² ‖z u‖² ≤ 1/4` and `t² ‖z v‖² ≤ 1/4`,
then `(√(1 - t² ‖z u‖²) - √(1 - t² ‖z v‖²))² + t² ‖z u - z v‖² ≤ (4/3) t² ‖z u - z v‖²`. -/
private theorem tilt_unit_sqDist_le {k : ℕ} {z : Fin k → Fin k → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (u v : Fin k)
    (hu : t ^ 2 * vecNormSq (z u) ≤ 1 / 4) (hv : t ^ 2 * vecNormSq (z v) ≤ 1 / 4) :
    (Real.sqrt (1 - t ^ 2 * vecNormSq (z u)) - Real.sqrt (1 - t ^ 2 * vecNormSq (z v))) ^ 2 +
      t ^ 2 * sqDist z u v ≤ (4 / 3 : ℝ) * t ^ 2 * sqDist z u v := by
  set su := Real.sqrt (1 - t ^ 2 * vecNormSq (z u))
  set sv := Real.sqrt (1 - t ^ 2 * vecNormSq (z v))
  have hsu_sq : su ^ 2 = 1 - t ^ 2 * vecNormSq (z u) := Real.sq_sqrt (by linarith)
  have hsv_sq : sv ^ 2 = 1 - t ^ 2 * vecNormSq (z v) := Real.sq_sqrt (by linarith)
  have hsu_ge : Real.sqrt 3 / 2 ≤ su := by
    have h1 : 3 / 4 ≤ 1 - t ^ 2 * vecNormSq (z u) := by linarith
    have h2 : Real.sqrt (3 / 4) ≤ su := Real.sqrt_le_sqrt h1
    have h3 : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
      rw [Real.sqrt_div (by norm_num)]
      norm_num
    linarith
  have hsv_ge : Real.sqrt 3 / 2 ≤ sv := by
    have h1 : 3 / 4 ≤ 1 - t ^ 2 * vecNormSq (z v) := by linarith
    have h2 : Real.sqrt (3 / 4) ≤ sv := Real.sqrt_le_sqrt h1
    have h3 : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
      rw [Real.sqrt_div (by norm_num)]
      norm_num
    linarith
  have hsum_ge : Real.sqrt 3 ≤ su + sv := by linarith
  have hsum_sq : 3 ≤ (su + sv) ^ 2 := by
    have h1 : Real.sqrt 3 ^ 2 ≤ (su + sv) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg 3) hsum_ge 2
    rw [Real.sq_sqrt (by norm_num)] at h1
    exact h1
  -- Cauchy-Schwarz: `(‖z u‖² - ‖z v‖²)² ≤ (‖z u‖ + ‖z v‖)² ‖z u - z v‖²`.
  have hcs : (vecNormSq (z u) - vecNormSq (z v)) ^ 2 ≤
      (Real.sqrt (vecNormSq (z u)) + Real.sqrt (vecNormSq (z v))) ^ 2 * sqDist z u v := by
    have hdot : vecNormSq (z u) - vecNormSq (z v) =
        ∑ j : Fin k, (z u j - z v j) * (z u j + z v j) := by
      unfold vecNormSq
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have hcs1 : (∑ j : Fin k, (z u j - z v j) * (z u j + z v j)) ^ 2 ≤
        (∑ j : Fin k, (z u j - z v j) ^ 2) * (∑ j : Fin k, (z u j + z v j) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hplus : ∑ j : Fin k, (z u j + z v j) ^ 2 ≤
        (Real.sqrt (vecNormSq (z u)) + Real.sqrt (vecNormSq (z v))) ^ 2 := by
      have hexp : ∑ j : Fin k, (z u j + z v j) ^ 2 =
          vecNormSq (z u) + vecNormSq (z v) + 2 * ∑ j : Fin k, z u j * z v j := by
        unfold vecNormSq
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      have hcs2 : (∑ j : Fin k, z u j * z v j) ^ 2 ≤ vecNormSq (z u) * vecNormSq (z v) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      have hprod : ∑ j : Fin k, z u j * z v j ≤
          Real.sqrt (vecNormSq (z u)) * Real.sqrt (vecNormSq (z v)) := by
        have h1 : (Real.sqrt (vecNormSq (z u)) * Real.sqrt (vecNormSq (z v))) ^ 2 =
            vecNormSq (z u) * vecNormSq (z v) := by
          rw [mul_pow, Real.sq_sqrt (vecNormSq_nonneg _), Real.sq_sqrt (vecNormSq_nonneg _)]
        have hnn : 0 ≤ Real.sqrt (vecNormSq (z u)) * Real.sqrt (vecNormSq (z v)) := by
          positivity
        nlinarith
      have hrhs : (Real.sqrt (vecNormSq (z u)) + Real.sqrt (vecNormSq (z v))) ^ 2 =
          vecNormSq (z u) + vecNormSq (z v) +
            2 * (Real.sqrt (vecNormSq (z u)) * Real.sqrt (vecNormSq (z v))) := by
        have h1 := Real.sq_sqrt (vecNormSq_nonneg (z u))
        have h2 := Real.sq_sqrt (vecNormSq_nonneg (z v))
        nlinarith
      linarith
    rw [hdot]
    have hcs1' : (∑ j : Fin k, (z u j - z v j) * (z u j + z v j)) ^ 2 ≤
        sqDist z u v * ∑ j : Fin k, (z u j + z v j) ^ 2 := hcs1
    exact hcs1'.trans ((mul_le_mul_of_nonneg_left hplus (sqDist_nonneg z u v)).trans_eq
      (mul_comm _ _))
  have htnorm : t * (Real.sqrt (vecNormSq (z u)) + Real.sqrt (vecNormSq (z v))) ≤ 1 := by
    have h1 : t * Real.sqrt (vecNormSq (z u)) ≤ 1 / 2 := by
      have hsq : (t * Real.sqrt (vecNormSq (z u))) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (vecNormSq_nonneg _)]
        linarith
      nlinarith [mul_nonneg ht (Real.sqrt_nonneg (vecNormSq (z u)))]
    have h2 : t * Real.sqrt (vecNormSq (z v)) ≤ 1 / 2 := by
      have hsq : (t * Real.sqrt (vecNormSq (z v))) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (vecNormSq_nonneg _)]
        linarith
      nlinarith [mul_nonneg ht (Real.sqrt_nonneg (vecNormSq (z v)))]
    linarith
  have hdiff_sq : (su - sv) ^ 2 * (su + sv) ^ 2 =
      t ^ 4 * (vecNormSq (z u) - vecNormSq (z v)) ^ 2 := by
    have h1 : (su - sv) * (su + sv) = t ^ 2 * (vecNormSq (z v) - vecNormSq (z u)) := by
      nlinarith [hsu_sq, hsv_sq]
    have h2 : ((su - sv) * (su + sv)) ^ 2 =
        (t ^ 2 * (vecNormSq (z v) - vecNormSq (z u))) ^ 2 := congrArg (· ^ 2) h1
    linarith
  have hbound : 3 * (su - sv) ^ 2 ≤ t ^ 2 * sqDist z u v := by
    have h1 : 3 * (su - sv) ^ 2 ≤ (su - sv) ^ 2 * (su + sv) ^ 2 := by
      nlinarith [sq_nonneg (su - sv)]
    have h2 : t ^ 4 * (vecNormSq (z u) - vecNormSq (z v)) ^ 2 ≤
        (t * (Real.sqrt (vecNormSq (z u)) + Real.sqrt (vecNormSq (z v)))) ^ 2 *
          (t ^ 2 * sqDist z u v) := by
      have hmul := mul_le_mul_of_nonneg_left hcs (show 0 ≤ t ^ 4 by positivity)
      linarith
    have h3 : (t * (Real.sqrt (vecNormSq (z u)) + Real.sqrt (vecNormSq (z v)))) ^ 2 ≤ 1 := by
      have hnn : 0 ≤ t * (Real.sqrt (vecNormSq (z u)) + Real.sqrt (vecNormSq (z v))) :=
        mul_nonneg ht (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      nlinarith
    have h4 : (t * (Real.sqrt (vecNormSq (z u)) + Real.sqrt (vecNormSq (z v)))) ^ 2 *
        (t ^ 2 * sqDist z u v) ≤ t ^ 2 * sqDist z u v := by
      have hnn : 0 ≤ t ^ 2 * sqDist z u v := mul_nonneg (sq_nonneg t) (sqDist_nonneg z u v)
      nlinarith
    linarith
  linarith

/-- **Lemma 10.2 (Configuration Tilting Step)**:
given a configuration `p = (a, b)` with `ā > 0`, support `U = {v | a(v) > 0}` enumerated by
`ι : Fin k ↪ Fin n`, induced measure `μ(i) = π(ι i) a(ι i) / ā`, and an `∞`-balanced
embedding `z` of `(U, μ)` with `t² ‖z(i)‖₂² ≤ 1/4`, there is a configuration `p'` with
`ā (1 - t²) ≤ ā' ≤ ā (1 - t² / 2)` and
`cost_c(p') ≤ cost_c(p) + (4/3) t² ā cost_{c a / ā}(z)`. -/
theorem config_tilt_step {n m k : ℕ} {G : Digraph n m} {Γ : SimpleGraph (Fin n)}
    (hbi : IsBidirectedOf G Γ) (π : ProbMeasure n)
    {w : Fin n → ℝ} (hw : ∀ v, 0 < w v)
    {p : (Fin n → ℝ) × (Fin n → Fin n → ℝ)} (hp : IsConfig π p)
    (ha_pos : 0 < configMean π p)
    (ι : Fin k ↪ Fin n) (hU : ∀ v : Fin n, 0 < p.1 v ↔ ∃ i : Fin k, ι i = v)
    (μ : ProbMeasure k) (hμ : ∀ i : Fin k, μ i = π (ι i) * p.1 (ι i) / configMean π p)
    {z : Fin k → Fin k → ℝ} (hz : IsUnitEmbedding μ z)
    {t : ℝ} (ht_pos : 0 < t) (ht_small : ∀ i : Fin k, t ^ 2 * vecNormSq (z i) ≤ 1 / 4) :
    let wU : Fin k → ℝ := fun i => w (ι i) * p.1 (ι i) / configMean π p
    have hwU : ∀ i : Fin k, 0 < wU i := fun i =>
      div_pos (mul_pos (hw (ι i)) ((hU (ι i)).mpr ⟨i, rfl⟩)) ha_pos
    ∃ p' : (Fin n → ℝ) × (Fin n → Fin n → ℝ),
      IsConfig π p' ∧
      configMean π p * (1 - t ^ 2) ≤ configMean π p' ∧
      configMean π p' ≤ configMean π p * (1 - t ^ 2 / 2) ∧
      embedCost G (vertexCostCapacities G w hw) (pairEmbed p') ≤
        embedCost G (vertexCostCapacities G w hw) (pairEmbed p) +
          (4 / 3 : ℝ) * t ^ 2 * configMean π p *
            embedCost (bidirectedDigraph (Γ.comap ι))
              (vertexCostCapacities _ wU hwU) z := by
  classical
  intro wU hwU
  set aBar := configMean π p
  -- Extend `z` by zero outside `U`.
  let zExt : Fin n → Fin k → ℝ :=
    fun v => if hv : ∃ i : Fin k, ι i = v then z (Classical.choose hv) else 0
  have hzExt_apply : ∀ i : Fin k, zExt (ι i) = z i := by
    intro i
    have hex : ∃ j : Fin k, ι j = ι i := ⟨i, rfl⟩
    simp only [zExt, dif_pos hex]
    have huniq : Classical.choose hex = i := ι.injective (Classical.choose_spec hex)
    rw [huniq]
  have hzExt_zero : ∀ v : Fin n, p.1 v = 0 → zExt v = 0 := by
    intro v hv0
    have hnot : ¬ ∃ i : Fin k, ι i = v := by
      intro hex
      have hpos := (hU v).mpr hex
      linarith
    simp [zExt, hnot]
  have hzExt_small : ∀ v : Fin n, t ^ 2 * vecNormSq (zExt v) ≤ 1 / 4 := by
    intro v
    by_cases hv : ∃ i : Fin k, ι i = v
    · obtain ⟨i, rfl⟩ := hv
      rw [hzExt_apply i]
      exact ht_small i
    · have hv0 : p.1 v = 0 := by
        rcases eq_or_lt_of_le (hp.1 v) with h0 | hpos
        · exact h0.symm
        · exact absurd ((hU v).mp hpos) hv
      rw [hzExt_zero v hv0]
      simp [vecNormSq]
  -- Define `a'(v) = a(v) * √(1 - t² ‖zExt v‖₂²)` and `bRaw(v) = (a(v) t zExt(v), b(v))`.
  let s : Fin n → ℝ := fun v => Real.sqrt (1 - t ^ 2 * vecNormSq (zExt v))
  let a' : Fin n → ℝ := fun v => p.1 v * s v
  let bRaw : Fin n → Fin (k + n) → ℝ :=
    fun v j => Fin.addCases (fun i => p.1 v * t * zExt v i) (fun l => p.2 v l) j
  have hs_sq : ∀ v : Fin n, (s v) ^ 2 = 1 - t ^ 2 * vecNormSq (zExt v) :=
    fun v => Real.sq_sqrt (by linarith [hzExt_small v])
  have hbRaw_norm : ∀ v : Fin n,
      vecNormSq (bRaw v) = (p.1 v) ^ 2 * t ^ 2 * vecNormSq (zExt v) + vecNormSq (p.2 v) := by
    intro v
    unfold vecNormSq bRaw
    rw [Fin.sum_univ_add]
    congr 1
    · simp only [Fin.addCases_left, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    · simp only [Fin.addCases_right]
  have hbRaw_sqDist : ∀ u v : Fin n,
      sqDist bRaw u v =
        (∑ i : Fin k, (p.1 u * t * zExt u i - p.1 v * t * zExt v i) ^ 2) +
          sqDist p.2 u v := by
    intro u v
    unfold sqDist bRaw
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
  have hbRaw_cent : IsCentred π bRaw := by
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro i
      simp only [bRaw, Fin.addCases_left]
      have hsumU : ∑ v : Fin n, π v * (p.1 v * t * zExt v i) =
          t * aBar * ∑ idx : Fin k, μ idx * z idx i := by
        have h1 : ∑ v : Fin n, π v * (p.1 v * t * zExt v i) =
            ∑ v ∈ Finset.univ.image ι, π v * (p.1 v * t * zExt v i) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro v _ hvnot
          have hnot : ¬ ∃ idx : Fin k, ι idx = v := by
            rintro ⟨idx, rfl⟩
            exact hvnot (Finset.mem_image_of_mem ι (Finset.mem_univ idx))
          have hv0 : p.1 v = 0 := by
            rcases eq_or_lt_of_le (hp.1 v) with h0 | hpos
            · exact h0.symm
            · exact absurd ((hU v).mp hpos) hnot
          simp [hv0]
        rw [h1, Finset.sum_image (fun x _ y _ h => ι.injective h), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro idx _
        rw [hzExt_apply idx, hμ idx]
        have hne : aBar ≠ 0 := ne_of_gt ha_pos
        rw [show t * aBar * (π (ι idx) * p.1 (ι idx) / aBar * z idx i) =
          π (ι idx) * (p.1 (ι idx) * t * z idx i) * (aBar / aBar) by ring,
          div_self hne, mul_one]
      rw [hsumU, hz.1 i, mul_zero]
    · intro l
      simp only [bRaw, Fin.addCases_right]
      exact hp.2.2 l
  obtain ⟨b', hb'_norm, hb'_dist, hb'_cent⟩ := compress_embedding π bRaw
  let p' : (Fin n → ℝ) × (Fin n → Fin n → ℝ) := (a', b')
  have hp'_cfg : IsConfig π p' := by
    refine ⟨fun v => mul_nonneg (hp.1 v) (Real.sqrt_nonneg _), ?_, hb'_cent hbRaw_cent⟩
    intro v
    dsimp only [p', a']
    rw [hb'_norm v, hbRaw_norm v, mul_pow, hs_sq v]
    linarith [hp.2.1 v]
  -- Mean bounds: `aBar * (1 - t²) ≤ configMean π p' ≤ aBar * (1 - t² / 2)`.
  have hsum_z_sq : ∑ v : Fin n, π v * p.1 v * (t ^ 2 * vecNormSq (zExt v)) = t ^ 2 * aBar := by
    have h1 : ∑ v : Fin n, π v * p.1 v * (t ^ 2 * vecNormSq (zExt v)) =
        ∑ v ∈ Finset.univ.image ι, π v * p.1 v * (t ^ 2 * vecNormSq (zExt v)) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hvnot
      have hnot : ¬ ∃ idx : Fin k, ι idx = v := by
        rintro ⟨idx, rfl⟩
        exact hvnot (Finset.mem_image_of_mem ι (Finset.mem_univ idx))
      have hv0 : p.1 v = 0 := by
        rcases eq_or_lt_of_le (hp.1 v) with h0 | hpos
        · exact h0.symm
        · exact absurd ((hU v).mp hpos) hnot
      simp [hv0]
    rw [h1, Finset.sum_image (fun x _ y _ h => ι.injective h)]
    have h2 : ∑ idx : Fin k, π (ι idx) * p.1 (ι idx) * (t ^ 2 * vecNormSq (zExt (ι idx))) =
        t ^ 2 * aBar * normSq μ z := by
      unfold normSq
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro idx _
      rw [hzExt_apply idx, hμ idx]
      have hne : aBar ≠ 0 := ne_of_gt ha_pos
      rw [show t ^ 2 * aBar * (π (ι idx) * p.1 (ι idx) / aBar * vecNormSq (z idx)) =
        π (ι idx) * p.1 (ι idx) * (t ^ 2 * vecNormSq (z idx)) * (aBar / aBar) by ring,
        div_self hne, mul_one]
    rw [h2, hz.2, mul_one]
  have hmean_lb : aBar * (1 - t ^ 2) ≤ configMean π p' := by
    have hstep : ∑ v : Fin n, π v * p.1 v * (1 - t ^ 2 * vecNormSq (zExt v)) ≤
        configMean π p' := by
      unfold configMean
      apply Finset.sum_le_sum
      intro v _
      have hb := (sqrt_one_sub_bounds (mul_nonneg (sq_nonneg t) (vecNormSq_nonneg _))
        ((hzExt_small v).trans (by norm_num))).1
      dsimp only [p', a', s]
      have hnn : 0 ≤ π v * p.1 v := mul_nonneg (le_of_lt (π.pos v)) (hp.1 v)
      nlinarith
    have hlin : ∑ v : Fin n, π v * p.1 v * (1 - t ^ 2 * vecNormSq (zExt v)) =
        aBar * (1 - t ^ 2) := by
      have hsub : ∑ v : Fin n, π v * p.1 v * (1 - t ^ 2 * vecNormSq (zExt v)) =
          (∑ v : Fin n, π v * p.1 v) -
            ∑ v : Fin n, π v * p.1 v * (t ^ 2 * vecNormSq (zExt v)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun v _ => by ring)
      rw [hsub, hsum_z_sq]
      change aBar - t ^ 2 * aBar = aBar * (1 - t ^ 2)
      ring
    linarith
  have hmean_ub : configMean π p' ≤ aBar * (1 - t ^ 2 / 2) := by
    have hstep : configMean π p' ≤
        ∑ v : Fin n, π v * p.1 v * (1 - t ^ 2 * vecNormSq (zExt v) / 2) := by
      unfold configMean
      apply Finset.sum_le_sum
      intro v _
      have hb := (sqrt_one_sub_bounds (mul_nonneg (sq_nonneg t) (vecNormSq_nonneg _))
        ((hzExt_small v).trans (by norm_num))).2
      dsimp only [p', a', s]
      have hnn : 0 ≤ π v * p.1 v := mul_nonneg (le_of_lt (π.pos v)) (hp.1 v)
      nlinarith
    have hlin : ∑ v : Fin n, π v * p.1 v * (1 - t ^ 2 * vecNormSq (zExt v) / 2) =
        aBar * (1 - t ^ 2 / 2) := by
      have hsub : ∑ v : Fin n, π v * p.1 v * (1 - t ^ 2 * vecNormSq (zExt v) / 2) =
          (∑ v : Fin n, π v * p.1 v) -
            (∑ v : Fin n, π v * p.1 v * (t ^ 2 * vecNormSq (zExt v))) / 2 := by
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun v _ => by ring)
      rw [hsub, hsum_z_sq]
      change aBar - t ^ 2 * aBar / 2 = aBar * (1 - t ^ 2 / 2)
      ring
    linarith
  -- Pointwise edge squared-distance bound for `p'` vs `p`.
  have hdist_diff : ∀ u v : Fin n,
      sqDist (pairEmbed p') u v - sqDist (pairEmbed p) u v =
        p.1 u * p.1 v * ((s u - s v) ^ 2 + t ^ 2 * sqDist zExt u v) := by
    intro u v
    rw [sqDist_pairEmbed, sqDist_pairEmbed]
    dsimp only [p', a']
    rw [hb'_dist u v, hbRaw_sqDist u v]
    have h1 : (p.1 u * s u - p.1 v * s v) ^ 2 +
        (∑ i : Fin k, (p.1 u * t * zExt u i - p.1 v * t * zExt v i) ^ 2) -
        (p.1 u - p.1 v) ^ 2 =
        p.1 u * p.1 v * ((s u - s v) ^ 2 + t ^ 2 * sqDist zExt u v) := by
      have hsum_exp : ∑ i : Fin k, (p.1 u * t * zExt u i - p.1 v * t * zExt v i) ^ 2 =
          (p.1 u) ^ 2 * t ^ 2 * vecNormSq (zExt u) +
            (p.1 v) ^ 2 * t ^ 2 * vecNormSq (zExt v) -
            2 * p.1 u * p.1 v * t ^ 2 * ∑ i : Fin k, zExt u i * zExt v i := by
        unfold vecNormSq
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      have hsq_exp : sqDist zExt u v =
          vecNormSq (zExt u) + vecNormSq (zExt v) - 2 * ∑ i : Fin k, zExt u i * zExt v i := by
        unfold sqDist vecNormSq
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [hsum_exp, hsq_exp]
      have hsu := hs_sq u
      have hsv := hs_sq v
      nlinarith
    linarith
  -- Cost bound via Observation 10.1 (`embedCost_vertexCost_eq_two_inf_dualPair`).
  have hcost_le : embedCost G (vertexCostCapacities G w hw) (pairEmbed p') ≤
      embedCost G (vertexCostCapacities G w hw) (pairEmbed p) +
        (4 / 3 : ℝ) * t ^ 2 * aBar *
          embedCost (bidirectedDigraph (Γ.comap ι))
            (vertexCostCapacities _ wU hwU) z := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let S1 : Set ℝ := { r : ℝ | ∃ y : Fin n → ℝ,
      IsFeasibleDualPair Γ (pairEmbed p) y ∧ r = ∑ v : Fin n, w v * y v }
    let S2 : Set ℝ := { r : ℝ | ∃ y' : Fin k → ℝ,
      IsFeasibleDualPair (Γ.comap ι) z y' ∧ r = ∑ i : Fin k, wU i * y' i }
    have hS1_ne : S1.Nonempty := by
      let M : ℝ := ∑ u : Fin n, ∑ v : Fin n, sqDist (pairEmbed p) u v
      refine ⟨∑ v : Fin n, w v * M, fun _ => M, ⟨fun _ => Finset.sum_nonneg (fun u _ =>
        Finset.sum_nonneg (fun v _ => sqDist_nonneg _ u v)), fun u v _ => ?_⟩, rfl⟩
      have h1 : sqDist (pairEmbed p) u v ≤ M :=
        (Finset.single_le_sum (fun v' _ => sqDist_nonneg (pairEmbed p) u v')
          (Finset.mem_univ v)).trans
          (Finset.single_le_sum (fun u' _ => Finset.sum_nonneg (fun v' _ =>
            sqDist_nonneg (pairEmbed p) u' v')) (Finset.mem_univ u))
      have hM : 0 ≤ M := Finset.sum_nonneg (fun u' _ =>
        Finset.sum_nonneg (fun v' _ => sqDist_nonneg _ u' v'))
      linarith
    have hS2_ne : S2.Nonempty := by
      let M : ℝ := ∑ i : Fin k, ∑ j : Fin k, sqDist z i j
      refine ⟨∑ i : Fin k, wU i * M, fun _ => M, ⟨fun _ => Finset.sum_nonneg (fun i _ =>
        Finset.sum_nonneg (fun j _ => sqDist_nonneg _ i j)), fun i j _ => ?_⟩, rfl⟩
      have h1 : sqDist z i j ≤ M :=
        (Finset.single_le_sum (fun j' _ => sqDist_nonneg z i j') (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg (fun j' _ =>
            sqDist_nonneg z i' j')) (Finset.mem_univ i))
      have hM : 0 ≤ M := Finset.sum_nonneg (fun i' _ =>
        Finset.sum_nonneg (fun j' _ => sqDist_nonneg _ i' j'))
      linarith
    have hε1 : 0 < ε / 4 := by linarith
    have hε2 : 0 < ε / (4 * ((4 / 3 : ℝ) * t ^ 2 * aBar + 1)) := by positivity
    obtain ⟨r1, ⟨y, hy, rfl⟩, hr1⟩ :=
      exists_lt_of_csInf_lt hS1_ne (by linarith : sInf S1 < sInf S1 + ε / 4)
    obtain ⟨r2, ⟨y', hy', rfl⟩, hr2⟩ :=
      exists_lt_of_csInf_lt hS2_ne
        (by linarith : sInf S2 < sInf S2 + ε / (4 * ((4 / 3 : ℝ) * t ^ 2 * aBar + 1)))
    let y'Ext : Fin n → ℝ :=
      fun v => if hv : ∃ i : Fin k, ι i = v then y' (Classical.choose hv) else 0
    have hy'Ext_apply : ∀ i : Fin k, y'Ext (ι i) = y' i := by
      intro i
      have hex : ∃ j : Fin k, ι j = ι i := ⟨i, rfl⟩
      simp only [y'Ext, dif_pos hex]
      rw [ι.injective (Classical.choose_spec hex)]
    have hy'Ext_nn : ∀ v : Fin n, 0 ≤ y'Ext v := by
      intro v
      dsimp only [y'Ext]
      split_ifs
      · exact hy'.1 _
      · exact le_rfl
    let yNew : Fin n → ℝ := fun v => y v + (4 / 3 : ℝ) * t ^ 2 * p.1 v * y'Ext v
    have hyNew : IsFeasibleDualPair Γ (pairEmbed p') yNew := by
      refine ⟨fun v => add_nonneg (hy.1 v) (by
        exact mul_nonneg (mul_nonneg (by positivity) (hp.1 v)) (hy'Ext_nn v)), ?_⟩
      intro u v huv
      have hbase := hy.2 u v huv
      rw [show sqDist (pairEmbed p') u v = sqDist (pairEmbed p) u v +
        (sqDist (pairEmbed p') u v - sqDist (pairEmbed p) u v) by ring, hdist_diff u v]
      by_cases huU : ∃ i : Fin k, ι i = u
      · by_cases hvU : ∃ j : Fin k, ι j = v
        · obtain ⟨i, rfl⟩ := huU
          obtain ⟨j, rfl⟩ := hvU
          have hcov' : sqDist z i j ≤ y' i + y' j := hy'.2 i j huv
          have htilt : (s (ι i) - s (ι j)) ^ 2 + t ^ 2 * sqDist zExt (ι i) (ι j) ≤
              (4 / 3 : ℝ) * t ^ 2 * sqDist z i j := by
            have hdist_eq : sqDist zExt (ι i) (ι j) = sqDist z i j := by
              unfold sqDist
              exact Finset.sum_congr rfl (fun l _ => by rw [hzExt_apply i, hzExt_apply j])
            rw [hdist_eq]
            dsimp only [s]
            rw [hzExt_apply i, hzExt_apply j]
            exact tilt_unit_sqDist_le (le_of_lt ht_pos) i j (ht_small i) (ht_small j)
          have hprod_le : p.1 (ι i) * p.1 (ι j) * (y' i + y' j) ≤
              p.1 (ι i) * y' i + p.1 (ι j) * y' j := by
            have hai0 := hp.1 (ι i)
            have haj0 := hp.1 (ι j)
            have hai1 := config_a_le_one hp (ι i)
            have haj1 := config_a_le_one hp (ι j)
            have h1 : p.1 (ι i) * p.1 (ι j) * y' i ≤ p.1 (ι i) * y' i := by
              nlinarith [mul_nonneg hai0 (hy'.1 i)]
            have h2 : p.1 (ι i) * p.1 (ι j) * y' j ≤ p.1 (ι j) * y' j := by
              nlinarith [mul_nonneg haj0 (hy'.1 j)]
            linarith
          have h1 : p.1 (ι i) * p.1 (ι j) *
              ((s (ι i) - s (ι j)) ^ 2 + t ^ 2 * sqDist zExt (ι i) (ι j)) ≤
              (4 / 3 : ℝ) * t ^ 2 * (p.1 (ι i) * y' i + p.1 (ι j) * y' j) := by
            have hnn : 0 ≤ p.1 (ι i) * p.1 (ι j) := mul_nonneg (hp.1 _) (hp.1 _)
            have ha := mul_le_mul_of_nonneg_left htilt hnn
            have hb : p.1 (ι i) * p.1 (ι j) * ((4 / 3 : ℝ) * t ^ 2 * sqDist z i j) ≤
                (4 / 3 : ℝ) * t ^ 2 * (p.1 (ι i) * p.1 (ι j) * (y' i + y' j)) := by
              have hc : 0 ≤ (4 / 3 : ℝ) * t ^ 2 * (p.1 (ι i) * p.1 (ι j)) := by positivity
              nlinarith
            nlinarith
          dsimp only [yNew]
          rw [hy'Ext_apply i, hy'Ext_apply j]
          linarith
        · have hv0 : p.1 v = 0 := by
            rcases eq_or_lt_of_le (hp.1 v) with h0 | hpos
            · exact h0.symm
            · exact absurd ((hU v).mp hpos) hvU
          rw [hv0, mul_zero, zero_mul]
          dsimp only [yNew]
          have hnn1 : 0 ≤ (4 / 3 : ℝ) * t ^ 2 * p.1 u * y'Ext u := by
            exact mul_nonneg (mul_nonneg (by positivity) (hp.1 u)) (hy'Ext_nn u)
          have hnn2 : 0 ≤ (4 / 3 : ℝ) * t ^ 2 * p.1 v * y'Ext v := by
            exact mul_nonneg (mul_nonneg (by positivity) (hp.1 v)) (hy'Ext_nn v)
          linarith
      · have hu0 : p.1 u = 0 := by
          rcases eq_or_lt_of_le (hp.1 u) with h0 | hpos
          · exact h0.symm
          · exact absurd ((hU u).mp hpos) huU
        rw [hu0, zero_mul, zero_mul]
        dsimp only [yNew]
        have hnn1 : 0 ≤ (4 / 3 : ℝ) * t ^ 2 * p.1 u * y'Ext u := by
          exact mul_nonneg (mul_nonneg (by positivity) (hp.1 u)) (hy'Ext_nn u)
        have hnn2 : 0 ≤ (4 / 3 : ℝ) * t ^ 2 * p.1 v * y'Ext v := by
          exact mul_nonneg (mul_nonneg (by positivity) (hp.1 v)) (hy'Ext_nn v)
        linarith
    have hbound_yNew := embedCost_le_two_dualPair hbi.adj_of_arc hw hyNew
    have hsum_yNew : 2 * ∑ v : Fin n, w v * yNew v =
        2 * (∑ v : Fin n, w v * y v) +
          (4 / 3 : ℝ) * t ^ 2 * aBar * (2 * ∑ i : Fin k, wU i * y' i) := by
      have hsplit : ∑ v : Fin n, w v * yNew v =
          (∑ v : Fin n, w v * y v) +
            (4 / 3 : ℝ) * t ^ 2 * ∑ v : Fin n, w v * p.1 v * y'Ext v := by
        dsimp only [yNew]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun v _ => by ring)
      have hU_sum : ∑ v : Fin n, w v * p.1 v * y'Ext v = aBar * ∑ i : Fin k, wU i * y' i := by
        have h1 : ∑ v : Fin n, w v * p.1 v * y'Ext v =
            ∑ v ∈ Finset.univ.image ι, w v * p.1 v * y'Ext v := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro v _ hvnot
          have hnot : ¬ ∃ i : Fin k, ι i = v := by
            rintro ⟨i, rfl⟩
            exact hvnot (Finset.mem_image_of_mem ι (Finset.mem_univ i))
          have hv0 : p.1 v = 0 := by
            rcases eq_or_lt_of_le (hp.1 v) with h0 | hpos
            · exact h0.symm
            · exact absurd ((hU v).mp hpos) hnot
          simp [hv0]
        rw [h1, Finset.sum_image (fun x _ y _ h => ι.injective h), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hy'Ext_apply i]
        dsimp only [wU]
        have hne : aBar ≠ 0 := ne_of_gt ha_pos
        rw [show aBar * (w (ι i) * p.1 (ι i) / aBar * y' i) =
          w (ι i) * p.1 (ι i) * y' i * (aBar / aBar) by ring,
          div_self hne, mul_one]
      rw [hsplit, hU_sum]
      ring
    have heq1 : embedCost G (vertexCostCapacities G w hw) (pairEmbed p) = 2 * sInf S1 :=
      embedCost_vertexCost_eq_two_inf_dualPair hbi hw (pairEmbed p)
    have heq2 : embedCost (bidirectedDigraph (Γ.comap ι))
        (vertexCostCapacities _ wU hwU) z = 2 * sInf S2 :=
      embedCost_vertexCost_eq_two_inf_dualPair (isBidirectedOf_bidirectedDigraph (Γ.comap ι)) hwU z
    have hterm2 : (4 / 3 : ℝ) * t ^ 2 * aBar *
        (2 * (ε / (4 * ((4 / 3 : ℝ) * t ^ 2 * aBar + 1)))) ≤ ε / 2 := by
      have hpos_den : 0 < (4 / 3 : ℝ) * t ^ 2 * aBar + 1 := by positivity
      have h1 : (4 / 3 : ℝ) * t ^ 2 * aBar ≤ (4 / 3 : ℝ) * t ^ 2 * aBar + 1 := by linarith
      have h2 : (4 / 3 : ℝ) * t ^ 2 * aBar * (2 * (ε / (4 * ((4 / 3 : ℝ) * t ^ 2 * aBar + 1)))) ≤
          ((4 / 3 : ℝ) * t ^ 2 * aBar + 1) *
            (2 * (ε / (4 * ((4 / 3 : ℝ) * t ^ 2 * aBar + 1)))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : ((4 / 3 : ℝ) * t ^ 2 * aBar + 1) *
          (2 * (ε / (4 * ((4 / 3 : ℝ) * t ^ 2 * aBar + 1)))) = ε / 2 := by
        have hne : (4 / 3 : ℝ) * t ^ 2 * aBar + 1 ≠ 0 := ne_of_gt hpos_den
        field_simp [hne]
        ring
      linarith
    rw [heq1, heq2]
    have hmul2 : (4 / 3 : ℝ) * t ^ 2 * aBar * (2 * ∑ i : Fin k, wU i * y' i) ≤
        (4 / 3 : ℝ) * t ^ 2 * aBar *
          (2 * sInf S2 + 2 * (ε / (4 * ((4 / 3 : ℝ) * t ^ 2 * aBar + 1)))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  exact ⟨p', hp'_cfg, hmean_lb, hmean_ub, hcost_le⟩

/-! ## Theorem 10.3: Unbalanced-to-Balanced Transfer -/

/-- Positive-`λ` core of Theorem 10.3. -/
private theorem gamma_balanced_le_two_of_hereditary_pos {n m : ℕ} {G : Digraph n m}
    {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ) (π : ProbMeasure n)
    (hpi : ∀ v : Fin n, π v ≤ 1 / 2)
    {w : Fin n → ℝ} (hw : ∀ v, 0 < w v) {lam : ℝ} (hlam : 0 < lam)
    (hhered : ∀ (k : ℕ) (ι : Fin k ↪ Fin n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * π (ι i)) →
      gammaInfty (bidirectedDigraph (Γ.comap ι)) μ
        (vertexCostCapacities _
          (fun i => w (ι i) * μ i / π (ι i))
          (fun i => div_pos (mul_pos (hw (ι i)) (μ.pos i)) (π.pos (ι i)))) ≤ lam) :
    gammaKappa G π (vertexCostCapacities G w hw) (5 / 3) ≤ 2 * lam := by
  classical
  let c := vertexCostCapacities G w hw
  let P : Set ((Fin n → ℝ) × (Fin n → Fin n → ℝ)) :=
    { p | IsConfig π p ∧ 1 / 2 ≤ configMean π p ∧
      embedCost G c (pairEmbed p) ≤ 3 * lam * (1 - configMean π p) }
  -- `P` is nonempty: the constant configuration `(1, 0)` belongs to `P`.
  let p0 : (Fin n → ℝ) × (Fin n → Fin n → ℝ) := (fun _ => 1, 0)
  have hp0_mem : p0 ∈ P := by
    refine ⟨⟨fun _ => zero_le_one, fun _ => by simp [p0, vecNormSq],
      fun _ => by simp [p0]⟩, ?_, ?_⟩
    · have hmean : configMean π p0 = 1 := by simp [configMean, p0, π.sum_eq_one]
      rw [hmean]
      norm_num
    · have hmean : configMean π p0 = 1 := by simp [configMean, p0, π.sum_eq_one]
      have hcost : embedCost G c (pairEmbed p0) = 0 := by
        apply le_antisymm _ (embedCost_nonneg G c _)
        apply embedCost_le
        intro x _
        have hzero : ∀ u v : Fin n, sqDist (pairEmbed p0) u v = 0 := by
          intro u v
          rw [sqDist_pairEmbed]
          simp [p0, sqDist]
        simp [hzero]
      rw [hmean, hcost]
      norm_num
  -- `P` is closed and contained in the compact box `[-1, 1]^n × ([-1, 1]^n)^n`.
  let Box : Set ((Fin n → ℝ) × (Fin n → Fin n → ℝ)) :=
    (Set.univ.pi (fun _ => Set.Icc (-1 : ℝ) 1)) ×ˢ
      (Set.univ.pi (fun _ => Set.univ.pi (fun _ => Set.Icc (-1 : ℝ) 1)))
  have hBox_comp : IsCompact Box :=
    (isCompact_univ_pi (fun _ => isCompact_Icc)).prod
      (isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc)))
  have hP_sub : P ⊆ Box := by
    rintro p ⟨hp, _, _⟩
    refine ⟨fun v _ => ⟨by linarith [hp.1 v], config_a_le_one hp v⟩, fun v _ j _ => ?_⟩
    have hsq : (p.2 v j) ^ 2 ≤ 1 := by
      have h1 : (p.2 v j) ^ 2 ≤ vecNormSq (p.2 v) :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      linarith [hp.2.1 v, sq_nonneg (p.1 v)]
    constructor <;> nlinarith
  have hcont_mean : Continuous (configMean π) := by
    unfold configMean
    exact continuous_finsetSum _ (fun v _ =>
      continuous_const.mul ((continuous_apply v).comp continuous_fst))
  have hP_closed : IsClosed P := by
    have h1 : IsClosed { p : (Fin n → ℝ) × (Fin n → Fin n → ℝ) | ∀ v : Fin n, 0 ≤ p.1 v } := by
      simp_rw [Set.setOf_forall]
      exact isClosed_iInter (fun v =>
        isClosed_le continuous_const ((continuous_apply v).comp continuous_fst))
    have h2 : IsClosed { p : (Fin n → ℝ) × (Fin n → Fin n → ℝ) |
        ∀ v : Fin n, (p.1 v) ^ 2 + vecNormSq (p.2 v) = 1 } := by
      simp_rw [Set.setOf_forall]
      refine isClosed_iInter (fun v => isClosed_eq ?_ continuous_const)
      refine (((continuous_apply v).comp continuous_fst).pow 2).add ?_
      unfold vecNormSq
      exact continuous_finsetSum _ (fun j _ =>
        (((continuous_apply j).comp ((continuous_apply v).comp continuous_snd)).pow 2))
    have h3 : IsClosed { p : (Fin n → ℝ) × (Fin n → Fin n → ℝ) | IsCentred π p.2 } := by
      unfold IsCentred
      simp_rw [Set.setOf_forall]
      refine isClosed_iInter (fun j => isClosed_eq ?_ continuous_const)
      exact continuous_finsetSum _ (fun v _ =>
        continuous_const.mul ((continuous_apply j).comp ((continuous_apply v).comp continuous_snd)))
    have h4 : IsClosed { p : (Fin n → ℝ) × (Fin n → Fin n → ℝ) | 1 / 2 ≤ configMean π p } :=
      isClosed_le continuous_const hcont_mean
    have h5 : IsClosed { p : (Fin n → ℝ) × (Fin n → Fin n → ℝ) |
        embedCost G c (pairEmbed p) ≤ 3 * lam * (1 - configMean π p) } := by
      have heq : { p : (Fin n → ℝ) × (Fin n → Fin n → ℝ) |
          embedCost G c (pairEmbed p) ≤ 3 * lam * (1 - configMean π p) } =
          ⋂ (x : Fin m → ℝ) (_ : x ∈ Circulations G c),
            { p | ∑ e : Fin m, x e * sqDist (pairEmbed p) (G.tail e) (G.head e) ≤
              3 * lam * (1 - configMean π p) } := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_iInter]
        constructor
        · intro h x hx
          exact (le_embedCost G c (pairEmbed p) hx).trans h
        · intro h
          exact embedCost_le G c (pairEmbed p) h
      rw [heq]
      refine isClosed_iInter (fun x => isClosed_iInter (fun _ => isClosed_le ?_ ?_))
      · refine continuous_finsetSum _ (fun e _ => continuous_const.mul ?_)
        have hsq : ∀ p : (Fin n → ℝ) × (Fin n → Fin n → ℝ),
            sqDist (pairEmbed p) (G.tail e) (G.head e) =
              (p.1 (G.tail e) - p.1 (G.head e)) ^ 2 +
                ∑ j : Fin n, (p.2 (G.tail e) j - p.2 (G.head e) j) ^ 2 :=
          fun p => sqDist_pairEmbed p (G.tail e) (G.head e)
        simp_rw [hsq]
        refine ((((continuous_apply (G.tail e)).comp continuous_fst).sub
          ((continuous_apply (G.head e)).comp continuous_fst)).pow 2).add ?_
        exact continuous_finsetSum _ (fun j _ =>
          ((((continuous_apply j).comp ((continuous_apply (G.tail e)).comp continuous_snd)).sub
            ((continuous_apply j).comp ((continuous_apply (G.head e)).comp continuous_snd))).pow 2))
      · exact continuous_const.mul (continuous_const.sub hcont_mean)
    have hP_eq : P =
        { p | ∀ v : Fin n, 0 ≤ p.1 v } ∩
        { p | ∀ v : Fin n, (p.1 v) ^ 2 + vecNormSq (p.2 v) = 1 } ∩
        { p | IsCentred π p.2 } ∩
        { p | 1 / 2 ≤ configMean π p } ∩
        { p | embedCost G c (pairEmbed p) ≤ 3 * lam * (1 - configMean π p) } := by
      ext p
      simp only [P, IsConfig, Set.mem_inter_iff, Set.mem_setOf_eq]
      tauto
    rw [hP_eq]
    exact (((h1.inter h2).inter h3).inter h4).inter h5
  have hP_comp : IsCompact P := hBox_comp.of_isClosed_subset hP_closed hP_sub
  obtain ⟨p, hpP, hp_min⟩ := hP_comp.exists_isMinOn ⟨p0, hp0_mem⟩ hcont_mean.continuousOn
  obtain ⟨hp_cfg, hp_ge_half, hp_cost⟩ := hpP
  -- Show `configMean π p = 1 / 2`.
  have hmean_eq : configMean π p = 1 / 2 := by
    rcases eq_or_lt_of_le hp_ge_half with heq | hgt
    · exact heq.symm
    · exfalso
      set aBar := configMean π p
      have haBar_pos : 0 < aBar := by linarith
      let U : Finset (Fin n) := Finset.univ.filter (fun v => 0 < p.1 v)
      have hU_card_ge2 : 2 ≤ U.card := by
        by_contra hlt2
        have hle1 : U.card ≤ 1 := by omega
        have haBar_le : aBar ≤ 1 / 2 := by
          rcases Nat.eq_zero_or_pos U.card with h0 | h1
          · have hUemp : U = ∅ := Finset.card_eq_zero.mp h0
            have ha0 : ∀ v : Fin n, p.1 v = 0 := by
              intro v
              rcases eq_or_lt_of_le (hp_cfg.1 v) with h | hpos
              · exact h.symm
              · have hv : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpos⟩
                rw [hUemp] at hv
                simp at hv
            have : aBar = 0 := by
              dsimp only [aBar, configMean]
              simp [ha0]
            linarith
          · have hcard1 : U.card = 1 := by omega
            obtain ⟨v0, hv0⟩ := Finset.card_eq_one.mp hcard1
            have haBar_eq : aBar = π v0 * p.1 v0 := by
              dsimp only [aBar, configMean]
              rw [Finset.sum_eq_single v0]
              · intro v _ hvne
                have hv0' : p.1 v = 0 := by
                  rcases eq_or_lt_of_le (hp_cfg.1 v) with h | hpos
                  · exact h.symm
                  · have hvU : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpos⟩
                    rw [hv0, Finset.mem_singleton] at hvU
                    exact absurd hvU hvne
                simp [hv0']
              · intro h
                exact absurd (Finset.mem_univ v0) h
            have h1 := config_a_le_one hp_cfg v0
            have h2 := hpi v0
            nlinarith [π.pos v0]
        linarith
      let k : ℕ := Fintype.card U
      have hk_ge2 : 2 ≤ k := by
        dsimp only [k]
        rw [Fintype.card_coe]
        exact hU_card_ge2
      let eU : Fin k ≃ U := (Fintype.equivFin U).symm
      let ι : Fin k ↪ Fin n :=
        ⟨fun i => (eU i).1, fun i j h => eU.injective (Subtype.ext h)⟩
      have hU_iff : ∀ v : Fin n, 0 < p.1 v ↔ ∃ i : Fin k, ι i = v := by
        intro v
        constructor
        · intro hv
          have hvU : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
          exact ⟨eU.symm ⟨v, hvU⟩, by simp [ι]⟩
        · rintro ⟨i, rfl⟩
          have hi : (eU i).1 ∈ U := (eU i).2
          exact (Finset.mem_filter.mp hi).2
      have hsum_U : ∑ i : Fin k, π (ι i) * p.1 (ι i) = aBar := by
        have h1 : ∑ i : Fin k, π (ι i) * p.1 (ι i) =
            ∑ v ∈ Finset.univ.image ι, π v * p.1 v := by
          rw [Finset.sum_image (fun x _ y _ h => ι.injective h)]
        rw [h1]
        dsimp only [aBar, configMean]
        apply Finset.sum_subset (Finset.subset_univ _)
        intro v _ hvnot
        have hnot : ¬ ∃ i : Fin k, ι i = v := by
          rintro ⟨i, rfl⟩
          exact hvnot (Finset.mem_image_of_mem ι (Finset.mem_univ i))
        rcases eq_or_lt_of_le (hp_cfg.1 v) with h0 | hpos
        · simp [← h0]
        · exact absurd ((hU_iff v).mp hpos) hnot
      let μ : ProbMeasure k :=
        { weight := fun i => π (ι i) * p.1 (ι i) / aBar
          pos := fun i => div_pos (mul_pos (π.pos (ι i)) ((hU_iff (ι i)).mpr ⟨i, rfl⟩)) haBar_pos
          sum_eq_one := by
            rw [← Finset.sum_div, hsum_U, div_self (ne_of_gt haBar_pos)] }
      have hμ_le : ∀ i : Fin k, μ i ≤ 2 * π (ι i) := by
        intro i
        change π (ι i) * p.1 (ι i) / aBar ≤ 2 * π (ι i)
        rw [div_le_iff₀ haBar_pos]
        have h1 := config_a_le_one hp_cfg (ι i)
        nlinarith [π.pos (ι i)]
      have hgam_le : gammaInfty (bidirectedDigraph (Γ.comap ι)) μ
          (vertexCostCapacities _
            (fun i => w (ι i) * μ i / π (ι i))
            (fun i => div_pos (mul_pos (hw (ι i)) (μ.pos i)) (π.pos (ι i)))) ≤ lam :=
        hhered k ι μ hμ_le
      -- Note `w (ι i) * μ i / π (ι i) = w (ι i) * p.1 (ι i) / aBar`.
      have hwU_eq : (fun i : Fin k => w (ι i) * μ i / π (ι i)) =
          (fun i : Fin k => w (ι i) * p.1 (ι i) / aBar) := by
        funext i
        change w (ι i) * (π (ι i) * p.1 (ι i) / aBar) / π (ι i) =
          w (ι i) * p.1 (ι i) / aBar
        have hne : π (ι i) ≠ 0 := ne_of_gt (π.pos (ι i))
        field_simp [hne, ne_of_gt haBar_pos]
      -- Since `k ≥ 2`, there exists a unit centred embedding on `(Fin k, μ)`.
      let i0 : Fin k := ⟨0, by omega⟩
      let i1 : Fin k := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := by
        intro h
        have := congrArg Fin.val h
        simp [i0, i1] at this
      have hp_i0 : 0 < μ.measure ({i0} : Finset (Fin k)) :=
        μ.measure_pos_of_nonempty (Finset.singleton_nonempty i0)
      have hq_i0 : 0 < μ.measure (({i0} : Finset (Fin k))ᶜ) :=
        μ.measure_pos_of_nonempty ⟨i1, Finset.mem_compl.mpr (by simp [hi01.symm])⟩
      have hz0_unit : IsUnitEmbedding μ (cutIndicator μ {i0}) := by
        refine ⟨isCentred_embed1D μ _ (cutIndicator1D_centred μ {i0} hp_i0 hq_i0), ?_⟩
        rw [cutIndicator, normSq_embed1D]
        exact cutIndicator1D_normSq μ {i0} hp_i0 hq_i0
      let cU := vertexCostCapacities (bidirectedDigraph (Γ.comap ι))
        (fun i => w (ι i) * p.1 (ι i) / aBar)
        (fun i => div_pos (mul_pos (hw (ι i)) ((hU_iff (ι i)).mpr ⟨i, rfl⟩)) haBar_pos)
      have hgam_cU : gammaInfty (bidirectedDigraph (Γ.comap ι)) μ cU ≤ lam := by
        have hcap_eq : vertexCostCapacities (bidirectedDigraph (Γ.comap ι))
            (fun i => w (ι i) * μ i / π (ι i))
            (fun i => div_pos (mul_pos (hw (ι i)) (μ.pos i)) (π.pos (ι i))) = cU := by
          unfold cU vertexCostCapacities
          congr 1
          funext i
          exact congrArg some (congrFun hwU_eq i)
        rwa [hcap_eq] at hgam_le
      have hlt_gam : gammaInfty (bidirectedDigraph (Γ.comap ι)) μ cU < (9 / 8 : ℝ) * lam := by
        linarith
      have hne_U : { r : ℝ | ∃ z : Fin k → Fin k → ℝ,
          IsUnitEmbedding μ z ∧
          r = embedCost (bidirectedDigraph (Γ.comap ι)) cU z }.Nonempty :=
        ⟨embedCost (bidirectedDigraph (Γ.comap ι)) cU (cutIndicator μ {i0}),
          cutIndicator μ {i0}, hz0_unit, rfl⟩
      obtain ⟨r, ⟨z, hz_unit, rfl⟩, hz_lt⟩ := exists_lt_of_csInf_lt hne_U hlt_gam
      -- Pick `t > 0` small enough for Lemma 10.2 and `aBar * (1 - t²) ≥ 1/2`.
      let Mz : ℝ := 1 + ∑ i : Fin k, vecNormSq (z i)
      have hMz_pos : 0 < Mz := by
        have hnn : 0 ≤ ∑ i : Fin k, vecNormSq (z i) :=
          Finset.sum_nonneg (fun i _ => vecNormSq_nonneg _)
        linarith
      let s_val : ℝ := min (1 / (4 * Mz)) ((aBar - 1 / 2) / (2 * aBar))
      have hs_pos : 0 < s_val := by
        apply lt_min (by positivity) (div_pos (by linarith) (by linarith))
      let t : ℝ := Real.sqrt s_val
      have ht_pos : 0 < t := Real.sqrt_pos.mpr hs_pos
      have ht_sq : t ^ 2 = s_val := Real.sq_sqrt (le_of_lt hs_pos)
      have ht_small : ∀ i : Fin k, t ^ 2 * vecNormSq (z i) ≤ 1 / 4 := by
        intro i
        rw [ht_sq]
        have h1 : s_val ≤ 1 / (4 * Mz) := min_le_left _ _
        have h2 : vecNormSq (z i) ≤ Mz := by
          have hsum := Finset.single_le_sum (fun j _ => vecNormSq_nonneg (z j)) (Finset.mem_univ i)
          dsimp only [Mz]
          linarith
        have h3 : s_val * vecNormSq (z i) ≤ (1 / (4 * Mz)) * Mz :=
          mul_le_mul h1 h2 (vecNormSq_nonneg _) (by positivity)
        have h4 : (1 / (4 * Mz)) * Mz = 1 / 4 := by
          field_simp [ne_of_gt hMz_pos]
        linarith
      have hhalf_le : 1 / 2 ≤ aBar * (1 - t ^ 2) := by
        rw [ht_sq]
        have h1 : s_val ≤ (aBar - 1 / 2) / (2 * aBar) := min_le_right _ _
        have h2 : s_val * (2 * aBar) ≤ aBar - 1 / 2 := (le_div_iff₀ (by linarith)).mp h1
        nlinarith
      obtain ⟨p', hp'_cfg, hmean_lb, hmean_ub, hcost_le⟩ :=
        config_tilt_step hbi π hw hp_cfg haBar_pos ι hU_iff μ (fun _ => rfl) hz_unit ht_pos ht_small
      have hp'_mem : p' ∈ P := by
        refine ⟨hp'_cfg, hhalf_le.trans hmean_lb, ?_⟩
        have h1 : (4 / 3 : ℝ) * t ^ 2 * aBar *
            embedCost (bidirectedDigraph (Γ.comap ι)) cU z ≤
            (3 / 2 : ℝ) * t ^ 2 * aBar * lam := by
          have hnn : 0 ≤ (4 / 3 : ℝ) * t ^ 2 * aBar := by positivity
          have hm := mul_le_mul_of_nonneg_left (le_of_lt hz_lt) hnn
          linarith
        have h2 : (3 / 2 : ℝ) * t ^ 2 * aBar * lam ≤ 3 * lam * (aBar - configMean π p') := by
          nlinarith [hmean_ub]
        linarith
      have hmin_le : aBar ≤ configMean π p' := hp_min hp'_mem
      have hstrict : configMean π p' < aBar := by nlinarith [hmean_ub, sq_pos_of_pos ht_pos]
      linarith
  -- Shift and rescale `p` at `ā = 1/2` to obtain a `(5/3)`-balanced embedding of cost `≤ 2λ`.
  have hp_cost_half : embedCost G c (pairEmbed p) ≤ (3 / 2 : ℝ) * lam := by
    rw [hmean_eq] at hp_cost
    linarith
  let fRaw : Fin n → Fin (n + 1) → ℝ :=
    fun v j => Real.sqrt (4 / 3) * (pairEmbed p v j - if j = 0 then (1 / 2 : ℝ) else 0)
  have hfRaw_cent : IsCentred π fRaw := by
    intro j
    refine Fin.cases ?_ ?_ j
    · simp only [fRaw, ↓reduceIte, pairEmbed, Fin.cases_zero]
      have h1 : ∑ v : Fin n, π v * (Real.sqrt (4 / 3) * (p.1 v - 1 / 2)) =
          Real.sqrt (4 / 3) * (configMean π p - 1 / 2) := by
        unfold configMean
        have h2 : ∑ v : Fin n, π v * (p.1 v - 1 / 2) = (∑ v : Fin n, π v * p.1 v) - 1 / 2 := by
          have h3 : ∑ v : Fin n, π v * (p.1 v - 1 / 2) =
              (∑ v : Fin n, π v * p.1 v) - (∑ v : Fin n, π v) * (1 / 2) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun v _ => by ring)
          rw [h3, π.sum_eq_one, one_mul]
        rw [← h2, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun v _ => by ring)
      rw [h1, hmean_eq, sub_self, mul_zero]
    · intro i
      simp only [fRaw, Fin.succ_ne_zero, ↓reduceIte, sub_zero, pairEmbed, Fin.cases_succ]
      have h1 : ∑ v : Fin n, π v * (Real.sqrt (4 / 3) * p.2 v i) =
          Real.sqrt (4 / 3) * ∑ v : Fin n, π v * p.2 v i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun v _ => by ring)
      rw [h1, hp_cfg.2.2 i, mul_zero]
  have hfRaw_vecNorm : ∀ v : Fin n, vecNormSq (fRaw v) = (4 / 3 : ℝ) * (5 / 4 - p.1 v) := by
    intro v
    unfold vecNormSq fRaw pairEmbed
    rw [Fin.sum_univ_succ]
    simp only [↓reduceIte, Fin.cases_zero, Fin.succ_ne_zero, sub_zero, Fin.cases_succ]
    have h43 : Real.sqrt (4 / 3) ^ 2 = 4 / 3 := Real.sq_sqrt (by norm_num)
    have htail : ∑ i : Fin n, (Real.sqrt (4 / 3) * p.2 v i) ^ 2 =
        (4 / 3 : ℝ) * vecNormSq (p.2 v) := by
      unfold vecNormSq
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [mul_pow, h43])
    rw [htail, mul_pow, h43]
    linarith [hp_cfg.2.1 v]
  have hfRaw_sqDist : ∀ u v : Fin n,
      sqDist fRaw u v = (4 / 3 : ℝ) * sqDist (pairEmbed p) u v := by
    intro u v
    unfold sqDist fRaw
    rw [Finset.mul_sum]
    have h43 : Real.sqrt (4 / 3) ^ 2 = 4 / 3 := Real.sq_sqrt (by norm_num)
    apply Finset.sum_congr rfl
    intro j _
    have halg : Real.sqrt (4 / 3) * (pairEmbed p u j - if j = 0 then (1 / 2 : ℝ) else 0) -
        Real.sqrt (4 / 3) * (pairEmbed p v j - if j = 0 then (1 / 2 : ℝ) else 0) =
        Real.sqrt (4 / 3) * (pairEmbed p u j - pairEmbed p v j) := by ring
    rw [halg, mul_pow, h43]
  obtain ⟨f, hf_norm, hf_dist, hf_cent⟩ := compress_embedding π fRaw
  have hf_bal : IsBalanced π (5 / 3) f := by
    refine ⟨⟨hf_cent hfRaw_cent, ?_⟩, ?_⟩
    · unfold normSq
      have h1 : ∑ v : Fin n, π v * vecNormSq (f v) =
          (4 / 3 : ℝ) * ((5 / 4 : ℝ) * (∑ v : Fin n, π v) - configMean π p) := by
        unfold configMean
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        rw [hf_norm v, hfRaw_vecNorm v]
        ring
      rw [h1, π.sum_eq_one, hmean_eq]
      norm_num
    · intro v
      rw [hf_norm v, hfRaw_vecNorm v]
      linarith [hp_cfg.1 v]
  have hf_cost : embedCost G c f ≤ 2 * lam := by
    apply embedCost_le
    intro x hx
    have h1 : ∑ e : Fin m, x e * sqDist f (G.tail e) (G.head e) =
        (4 / 3 : ℝ) * ∑ e : Fin m, x e * sqDist (pairEmbed p) (G.tail e) (G.head e) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [hf_dist, hfRaw_sqDist]
      ring
    rw [h1]
    have h2 := le_embedCost G c (pairEmbed p) hx
    linarith
  exact (gammaKappa_le_of_balanced G π c hf_bal).trans hf_cost

/-- **Theorem 10.3 (Unbalanced-to-Balanced Transfer)**:
on a bidirected realization `G` of an undirected simple graph `Γ` with vertex costs `w`
and measure `π` satisfying `π(v) ≤ 1/2`, if every induced subgraph `Γ[U]` (`ι : Fin k ↪ Fin n`)
and probability measure `μ ≤ 2π` on `U` satisfies `γ_∞(Γ[U], μ, w μ / π) ≤ λ`, then
`γ_{5/3}(G, π, w) ≤ 2 λ`. -/
theorem gamma_balanced_le_two_of_hereditary_gammaInfty {n m : ℕ} {G : Digraph n m}
    {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ) (π : ProbMeasure n)
    (hpi : ∀ v : Fin n, π v ≤ 1 / 2)
    {w : Fin n → ℝ} (hw : ∀ v, 0 < w v) {lam : ℝ} (hlam : 0 ≤ lam)
    (hhered : ∀ (k : ℕ) (ι : Fin k ↪ Fin n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * π (ι i)) →
      gammaInfty (bidirectedDigraph (Γ.comap ι)) μ
        (vertexCostCapacities _
          (fun i => w (ι i) * μ i / π (ι i))
          (fun i => div_pos (mul_pos (hw (ι i)) (μ.pos i)) (π.pos (ι i)))) ≤ lam) :
    gammaKappa G π (vertexCostCapacities G w hw) (5 / 3) ≤ 2 * lam := by
  apply le_of_forall_pos_le_add
  intro η hη
  have hlam' : 0 < lam + η / 2 := by linarith
  have hhered' : ∀ (k : ℕ) (ι : Fin k ↪ Fin n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * π (ι i)) →
      gammaInfty (bidirectedDigraph (Γ.comap ι)) μ
        (vertexCostCapacities _
          (fun i => w (ι i) * μ i / π (ι i))
          (fun i => div_pos (mul_pos (hw (ι i)) (μ.pos i)) (π.pos (ι i)))) ≤ lam + η / 2 :=
    fun k ι μ hμ => (hhered k ι μ hμ).trans (by linarith)
  have h := gamma_balanced_le_two_of_hereditary_pos hbi π hpi hw hlam' hhered'
  linarith

end Formalgo.Algorithms.DirectedSpectralCuts.Math
