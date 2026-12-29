import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MobiusCentering
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.SpecialClasses
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.Transfer
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.BallEntropy
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.WordSpec

set_option linter.all false

/-!
# Geometric Ball Graphs, Ply Ball Graphs, and Kissing Sphere Graphs

Self-contained spectral, sparsity, ball-entropy, and balanced vertex separator guarantees
for geometric ball-intersection graphs in `ℝ^d`, built on `MobiusCentering.lean`,
`SpecialClasses.lean`, and `Transfer.lean` with **explicit constants and zero hidden
dimension-dependent factors**:

1. **Graph classes & hereditary closure**:
   - `IsPlyBallGraph d p Γ`: ball-intersection graphs in `ℝ^d` of ply at most `p`.
   - `IsKissingSphereGraph d Γ`: kissing sphere graphs (`p = 1`).
   - `IsBallGraph d Γ`: general ball-intersection graphs in `ℝ^d` (no ply bound).
2. **Volume-packing sparsity & ball entropy**:
   - `plyBallGraph_sum_deg_le`: `∑_v deg_Γ(v) ≤ 2 p · 3^d · n`.
   - `plyBallGraph_ballEntropy_le`: `Ξ_π(Γ) ≤ 2 + ln(1 + 2 p) + d ln 3`.
   - `kissingSphereGraph_ballEntropy_le`: `Ξ_π(Γ) ≤ 4 + d ln 3`.
3. **Reweighted eigenvalue (`λ₂*`) & degree-weighted `γ_∞` bounds**:
   - `plyBallGraph_one_lambda2Star_le`: for `d = 1` (interval graphs), `λ₂*(Γ, μ) ≤ 12 p M`.
   - `plyBallGraph_lambda2Star_le`: for `2 ≤ d`, `λ₂*(Γ, μ) ≤ 262144 · (p M)^{2/d}`.
   - `ballGraph_lambda2Star_le`: for `4 ≤ d` (no ply bound),
     `λ₂*(Γ, μ) ≤ 262144 · (M · ∑_v μ(v)(deg_Γ(v) + 1))^{2/d}`.
   - `ballGraph_gammaInfty_degWeighted_le`: for all `2 ≤ d` (no ply bound),
     `γ_∞` with vertex capacities `(deg_Γ(v) + 1)^{-2/d}` is `≤ 524288 · n^{1 - 2/d}`.
4. **Word-RAM separator guarantees for `DirectedCutInput.accepts` & `TDirectedSpectralCut`**:
   - `accepts_plyBallGraph_separator` / `tDirectedSpectralCut_plyBallGraph_separator`
   - `accepts_kissingSphereGraph_separator` / `tDirectedSpectralCut_kissingSphereGraph_separator`
   - `accepts_ballGraph_separator` / `tDirectedSpectralCut_ballGraph_separator`
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Word
open scoped RealInnerProductSpace

/-! ## Definitions and Hereditary Closure -/

/-- A `p`-ply ball-intersection graph in `ℝ^d` (`1 ≤ d`, `1 ≤ p`): vertices carry open
balls `B(c_v, r_v)` covering every point of `ℝ^d` at most `p` times, and every edge
`u ~ v` has `dist (c u) (c v) ≤ r u + r v`. -/
def IsPlyBallGraph {n : ℕ} (d p : ℕ) (Γ : SimpleGraph (Fin n)) : Prop :=
  1 ≤ d ∧ 1 ≤ p ∧
  ∃ (c : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ),
    (∀ v, 0 < r v) ∧
    (∀ q : EuclideanSpace ℝ (Fin d),
      (Finset.univ.filter fun v => dist q (c v) < r v).card ≤ p) ∧
    (∀ u v, Γ.Adj u v → dist (c u) (c v) ≤ r u + r v)

/-- A kissing sphere graph in `ℝ^d` is a `1`-ply ball graph (interior-disjoint balls). -/
def IsKissingSphereGraph {n : ℕ} (d : ℕ) (Γ : SimpleGraph (Fin n)) : Prop :=
  IsPlyBallGraph d 1 Γ

/-- A general ball-intersection graph in `ℝ^d` (`1 ≤ d`, no ply assumption): vertices
carry balls `B(c_v, r_v)` with `u ~ v ↔ u ≠ v ∧ dist (c u) (c v) ≤ r u + r v`. -/
def IsBallGraph {n : ℕ} (d : ℕ) (Γ : SimpleGraph (Fin n)) : Prop :=
  1 ≤ d ∧
  ∃ (c : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ),
    (∀ v, 0 < r v) ∧
    (∀ u v, Γ.Adj u v ↔ u ≠ v ∧ dist (c u) (c v) ≤ r u + r v)

/-- `IsPlyBallGraph` is hereditary under induced subgraphs `Γ.comap ι`. -/
theorem IsPlyBallGraph.comap {n k d p : ℕ} {Γ : SimpleGraph (Fin n)}
    (h : IsPlyBallGraph d p Γ) (ι : Fin k ↪ Fin n) :
    IsPlyBallGraph d p (Γ.comap ι) := by
  classical
  obtain ⟨hd, hp, c, r, hr, hply, hadj⟩ := h
  refine ⟨hd, hp, c ∘ ι, r ∘ ι, fun i => hr (ι i), ?_, fun i j hij => hadj (ι i) (ι j) hij⟩
  intro q
  have hcard :
      (Finset.univ.filter fun i : Fin k => dist q (c (ι i)) < r (ι i)).card ≤
        (Finset.univ.filter fun v : Fin n => dist q (c v) < r v).card := by
    refine Finset.card_le_card_of_injOn ι ?_ (fun i _ j _ hij => ι.injective hij)
    intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  exact hcard.trans (hply q)

/-- `IsKissingSphereGraph` is hereditary under induced subgraphs. -/
theorem IsKissingSphereGraph.comap {n k d : ℕ} {Γ : SimpleGraph (Fin n)}
    (h : IsKissingSphereGraph d Γ) (ι : Fin k ↪ Fin n) :
    IsKissingSphereGraph d (Γ.comap ι) :=
  IsPlyBallGraph.comap h ι

/-- `IsBallGraph` is hereditary under induced subgraphs `Γ.comap ι`. -/
theorem IsBallGraph.comap {n k d : ℕ} {Γ : SimpleGraph (Fin n)}
    (h : IsBallGraph d Γ) (ι : Fin k ↪ Fin n) :
    IsBallGraph d (Γ.comap ι) := by
  obtain ⟨hd, c, r, hr, hadj⟩ := h
  refine ⟨hd, c ∘ ι, r ∘ ι, fun i => hr (ι i), fun i j => ?_⟩
  change Γ.Adj (ι i) (ι j) ↔ i ≠ j ∧ dist (c (ι i)) (c (ι j)) ≤ r (ι i) + r (ι j)
  rw [hadj (ι i) (ι j), ι.injective.ne_iff]

/-! ## Volume-Packing Sparsity and Ball Entropy for Ply Ball Graphs -/

section VolumeSparsity

open MeasureTheory

/-- Given two balls `B(c_u, r_u)` and `B(c_v, r_v)` with `0 < r_u ≤ r_v` and
`dist c_u c_v ≤ r_u + r_v`, there is a sub-ball `B(c', r_u)` contained in both
`B(c_v, r_v)` and `B(c_u, 3 r_u)`. -/
private theorem exists_subball_in_larger {d : ℕ}
    (cu cv : EuclideanSpace ℝ (Fin d)) {ru rv : ℝ}
    (hru : 0 < ru) (hle : ru ≤ rv) (htouch : dist cu cv ≤ ru + rv) :
    ∃ c' : EuclideanSpace ℝ (Fin d),
      Metric.ball c' ru ⊆ Metric.ball cv rv ∧
      Metric.ball c' ru ⊆ Metric.ball cu (3 * ru) := by
  by_cases hclose : dist cu cv ≤ rv - ru
  · refine ⟨cu, ?_, ?_⟩
    · intro z hz
      rw [Metric.mem_ball] at hz ⊢
      exact (dist_triangle z cu cv).trans_lt (by linarith)
    · intro z hz
      rw [Metric.mem_ball] at hz ⊢
      linarith
  · push Not at hclose
    have hd_pos : 0 < dist cu cv := by linarith
    set t : ℝ := (rv - ru) / dist cu cv
    have ht_nn : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hd_pos)
    have ht_lt1 : t < 1 := (div_lt_one hd_pos).mpr hclose
    let c' : EuclideanSpace ℝ (Fin d) := cv + t • (cu - cv)
    have hdist_cv : dist c' cv = rv - ru := by
      rw [dist_eq_norm]
      have hsub : c' - cv = t • (cu - cv) := by dsimp only [c']; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nn, ← dist_eq_norm]
      dsimp only [t]
      exact div_mul_cancel₀ _ (ne_of_gt hd_pos)
    have hdist_cu : dist c' cu ≤ 2 * ru := by
      rw [dist_eq_norm]
      have hsub : c' - cu = (1 - t) • (cv - cu) := by dsimp only [c']; module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), ← dist_eq_norm, dist_comm]
      have h1 : (1 - t) * dist cu cv = dist cu cv - (rv - ru) := by
        dsimp only [t]
        field_simp [ne_of_gt hd_pos]
      linarith
    refine ⟨c', ?_, ?_⟩
    · intro z hz
      rw [Metric.mem_ball] at hz ⊢
      exact (dist_triangle z c' cv).trans_lt (by linarith)
    · intro z hz
      rw [Metric.mem_ball] at hz ⊢
      exact (dist_triangle z c' cu).trans_lt (by linarith)

/-- Degree-sum bound for any `p`-ply ball graph in `ℝ^d`:
`∑_v deg_Γ(v) ≤ 2 p · 3^d · n`. -/
theorem plyBallGraph_sum_deg_le {n d p : ℕ} {Γ : SimpleGraph (Fin n)}
    (h : IsPlyBallGraph d p Γ) :
    (∑ v : Fin n, (deg Γ v : ℝ)) ≤ 2 * (p : ℝ) * (3 : ℝ) ^ d * (n : ℝ) := by
  classical
  obtain ⟨_, _, c, r, hr, hply, hadj⟩ := h
  let outNbrs : Fin n → Finset (Fin n) := fun u =>
    Finset.univ.filter fun v => Γ.Adj u v ∧ (r u < r v ∨ (r u = r v ∧ u.val < v.val))
  have hout_card : ∀ u : Fin n, ((outNbrs u).card : ℝ) ≤ (p : ℝ) * (3 : ℝ) ^ d := by
    intro u
    choose cSub hcSub_v hcSub_u using fun (v : Fin n) (hv : v ∈ outNbrs u) =>
      exists_subball_in_larger (c u) (c v) (hr u)
        (by
          have hcond := (Finset.mem_filter.mp hv).2.2
          rcases hcond with hlt | ⟨heq, _⟩
          · exact le_of_lt hlt
          · exact le_of_eq heq)
        (hadj u v (Finset.mem_filter.mp hv).2.1)
    let Big : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball (c u) (3 * r u)
    let subBall : Fin n → Set (EuclideanSpace ℝ (Fin d)) := fun v =>
      if hv : v ∈ outNbrs u then Metric.ball (cSub v hv) (r u) else ∅
    have hmeas_sub : ∀ v, MeasurableSet (subBall v) := by
      intro v
      dsimp only [subBall]
      split_ifs
      · exact Metric.isOpen_ball.measurableSet
      · exact MeasurableSet.empty
    let f : Fin n → EuclideanSpace ℝ (Fin d) → ENNReal := fun v =>
      (subBall v).indicator (fun _ => 1)
    have hpt : ∀ z ∈ Big, (∑ v ∈ outNbrs u, f v z) ≤ (p : ENNReal) := by
      intro z _
      have hsub_filt :
          (outNbrs u).filter (fun v => z ∈ subBall v) ⊆
            Finset.univ.filter (fun v => dist z (c v) < r v) := by
        intro v hv
        rw [Finset.mem_filter] at hv ⊢
        refine ⟨Finset.mem_univ v, ?_⟩
        have hmem_sub : z ∈ Metric.ball (cSub v hv.1) (r u) := by
          simpa [subBall, hv.1] using hv.2
        exact Metric.mem_ball.mp (hcSub_v v hv.1 hmem_sub)
      have hsum_eq : (∑ v ∈ outNbrs u, f v z) =
          (((outNbrs u).filter (fun v => z ∈ subBall v)).card : ENNReal) := by
        calc
          ∑ v ∈ outNbrs u, f v z
              = ∑ v ∈ outNbrs u, if z ∈ subBall v then (1 : ENNReal) else 0 := by
                apply Finset.sum_congr rfl
                intro v _
                simp [f, Set.indicator]
          _ = ∑ _v ∈ (outNbrs u).filter (fun v => z ∈ subBall v), (1 : ENNReal) :=
                (Finset.sum_filter (s := outNbrs u) (p := fun v => z ∈ subBall v)
                  (f := fun _ => (1 : ENNReal))).symm
          _ = (((outNbrs u).filter (fun v => z ∈ subBall v)).card : ENNReal) := by simp
      rw [hsum_eq]
      exact_mod_cast (Finset.card_le_card hsub_filt).trans (hply z)
    have hint : (∫⁻ z in Big, ∑ v ∈ outNbrs u, f v z) ≤ ∫⁻ _z in Big, (p : ENNReal) :=
      setLIntegral_mono' Metric.isOpen_ball.measurableSet hpt
    have hlhs : (∫⁻ z in Big, ∑ v ∈ outNbrs u, f v z) =
        ((outNbrs u).card : ENNReal) * ENNReal.ofReal ((r u) ^ d) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [lintegral_finsetSum _ (fun v _ => measurable_const.indicator (hmeas_sub v))]
      have hterm : ∀ v ∈ outNbrs u,
          (∫⁻ z in Big, f v z) =
            ENNReal.ofReal ((r u) ^ d) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
        intro v hv
        dsimp only [f]
        rw [setLIntegral_indicator (hmeas_sub v), setLIntegral_const, one_mul]
        have hsub : subBall v ⊆ Big := by
          simpa [subBall, hv] using hcSub_u v hv
        rw [Set.inter_eq_left.mpr hsub]
        simp only [subBall, dif_pos hv]
        rw [Measure.addHaar_ball_of_pos volume (cSub v hv) (hr u), finrank_euclideanSpace_fin]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hrhs : (∫⁻ _z in Big, (p : ENNReal)) =
        (p : ENNReal) * ENNReal.ofReal ((3 * r u) ^ d) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [setLIntegral_const,
        Measure.addHaar_ball_of_pos volume (c u) (mul_pos (by norm_num) (hr u)),
        finrank_euclideanSpace_fin, mul_assoc]
    rw [hlhs, hrhs] at hint
    have hvol_ne_zero : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
      ne_of_gt (Metric.measure_ball_pos volume 0 zero_lt_one)
    have hvol_ne_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
      ne_of_lt (MeasureTheory.measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1))
    have hcancel := (ENNReal.mul_le_mul_iff_left hvol_ne_zero hvol_ne_top).mp hint
    have hofReal :
        ENNReal.ofReal (((outNbrs u).card : ℝ) * (r u) ^ d) ≤
          ENNReal.ofReal ((p : ℝ) * (3 * r u) ^ d) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      exact hcancel
    have hreal : ((outNbrs u).card : ℝ) * (r u) ^ d ≤ (p : ℝ) * (3 * r u) ^ d :=
      (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (le_of_lt (mul_pos (by norm_num) (hr u))) _))).mp hofReal
    rw [mul_pow, ← mul_assoc] at hreal
    exact le_of_mul_le_mul_right hreal (pow_pos (hr u) d)
  -- Double-count `∑_u deg Γ u = 2 * ∑_u (outNbrs u).card`.
  have hdeg_eq : ∑ u : Fin n, deg Γ u = 2 * ∑ u : Fin n, (outNbrs u).card := by
    have h1 : ∀ u : Fin n, deg Γ u = ∑ v : Fin n, if Γ.Adj u v then 1 else 0 := by
      intro u
      simp [deg]
    have h2 : ∀ u : Fin n, (outNbrs u).card =
        ∑ v : Fin n, if Γ.Adj u v ∧ (r u < r v ∨ (r u = r v ∧ u.val < v.val)) then 1 else 0 := by
      intro u
      simp [outNbrs]
    simp_rw [h1, h2]
    have hsplit : ∀ u v : Fin n,
        (if Γ.Adj u v then (1 : ℕ) else 0) =
          (if Γ.Adj u v ∧ (r u < r v ∨ (r u = r v ∧ u.val < v.val)) then 1 else 0) +
          (if Γ.Adj v u ∧ (r v < r u ∨ (r v = r u ∧ v.val < u.val)) then 1 else 0) := by
      intro u v
      by_cases huv : Γ.Adj u v
      · have hvu : Γ.Adj v u := huv.symm
        have hne : u.val ≠ v.val := fun h => huv.ne (Fin.ext h)
        rcases lt_trichotomy (r u) (r v) with hlt | heq | hgt
        · simp [huv, hvu, hlt, not_lt_of_gt hlt, ne_of_lt hlt, ne_of_gt hlt]
        · rcases lt_or_gt_of_ne hne with hult | hvlt
          · simp [huv, hvu, heq, hult, not_lt_of_gt hult]
          · simp [huv, hvu, heq, hvlt, not_lt_of_gt hvlt]
        · simp [huv, hvu, hgt, not_lt_of_gt hgt, ne_of_gt hgt, ne_of_lt hgt]
      · have hvu : ¬ Γ.Adj v u := fun h => huv h.symm
        simp [huv, hvu]
    calc
      ∑ u : Fin n, ∑ v : Fin n, (if Γ.Adj u v then (1 : ℕ) else 0)
          = (∑ u : Fin n, ∑ v : Fin n,
              if Γ.Adj u v ∧ (r u < r v ∨ (r u = r v ∧ u.val < v.val)) then 1 else 0) +
            (∑ u : Fin n, ∑ v : Fin n,
              if Γ.Adj v u ∧ (r v < r u ∨ (r v = r u ∧ v.val < u.val)) then 1 else 0) := by
            simp_rw [hsplit, Finset.sum_add_distrib]
      _ = 2 * ∑ u : Fin n, ∑ v : Fin n,
            if Γ.Adj u v ∧ (r u < r v ∨ (r u = r v ∧ u.val < v.val)) then 1 else 0 := by
            rw [Finset.sum_comm (f := fun u v =>
              if Γ.Adj v u ∧ (r v < r u ∨ (r v = r u ∧ v.val < u.val)) then 1 else 0), two_mul]
  have hcast : (∑ v : Fin n, (deg Γ v : ℝ)) = 2 * ∑ u : Fin n, ((outNbrs u).card : ℝ) := by
    exact_mod_cast hdeg_eq
  rw [hcast]
  have hsum_le : ∑ u : Fin n, ((outNbrs u).card : ℝ) ≤ (p : ℝ) * (3 : ℝ) ^ d * (n : ℝ) := by
    calc
      ∑ u : Fin n, ((outNbrs u).card : ℝ)
          ≤ ∑ _u : Fin n, ((p : ℝ) * (3 : ℝ) ^ d) := Finset.sum_le_sum (fun u _ => hout_card u)
      _ = (n : ℝ) * ((p : ℝ) * (3 : ℝ) ^ d) := by simp
      _ = (p : ℝ) * (3 : ℝ) ^ d * (n : ℝ) := by ring
  linarith

end VolumeSparsity

/-- Explicit ball-entropy bound for any `p`-ply ball graph in `ℝ^d` under uniform measure:
`Ξ_π(Γ) ≤ 2 + ln(1 + 2 p) + d ln 3`. -/
theorem plyBallGraph_ballEntropy_le {n d p : ℕ} {π : ProbMeasure n} (hn : 2 ≤ n)
    (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) {Γ : SimpleGraph (Fin n)}
    (h : IsPlyBallGraph d p Γ) :
    ballEntropyProfile π Γ ≤ 2 + Real.log (1 + 2 * (p : ℝ)) + (d : ℝ) * Real.log 3 := by
  have hedge : (∑ v : Fin n, (deg Γ v : ℝ)) ≤ 2 * ((p : ℝ) * (3 : ℝ) ^ d) * (n : ℝ) := by
    have h1 := plyBallGraph_sum_deg_le h
    linarith [show 2 * ((p : ℝ) * (3 : ℝ) ^ d) * (n : ℝ) =
      2 * (p : ℝ) * (3 : ℝ) ^ d * (n : ℝ) by ring]
  have hbe := ballEntropyProfile_uniform_le_two_add_log hn hπ Γ (by positivity) hedge
  have h3d_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have harg_le : 1 + 2 * ((p : ℝ) * (3 : ℝ) ^ d) ≤ (1 + 2 * (p : ℝ)) * (3 : ℝ) ^ d := by
    nlinarith
  have hlog_le :
      Real.log (1 + 2 * ((p : ℝ) * (3 : ℝ) ^ d)) ≤
        Real.log (1 + 2 * (p : ℝ)) + (d : ℝ) * Real.log 3 := by
    calc
      Real.log (1 + 2 * ((p : ℝ) * (3 : ℝ) ^ d))
          ≤ Real.log ((1 + 2 * (p : ℝ)) * (3 : ℝ) ^ d) :=
            Real.log_le_log (by positivity) harg_le
      _ = Real.log (1 + 2 * (p : ℝ)) + Real.log ((3 : ℝ) ^ d) :=
            Real.log_mul (by positivity) (by positivity)
      _ = Real.log (1 + 2 * (p : ℝ)) + (d : ℝ) * Real.log 3 := by rw [Real.log_pow]
  linarith

/-- Explicit ball-entropy bound for any kissing sphere graph in `ℝ^d` under uniform measure:
`Ξ_π(Γ) ≤ 4 + d ln 3`. -/
theorem kissingSphereGraph_ballEntropy_le {n d : ℕ} {π : ProbMeasure n} (hn : 2 ≤ n)
    (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) {Γ : SimpleGraph (Fin n)}
    (h : IsKissingSphereGraph d Γ) :
    ballEntropyProfile π Γ ≤ 4 + (d : ℝ) * Real.log 3 := by
  have h1 := plyBallGraph_ballEntropy_le hn hπ h
  have hlog3 : Real.log (1 + 2 * ((1 : ℕ) : ℝ)) ≤ 2 := by
    have heq : (1 + 2 * ((1 : ℕ) : ℝ)) = 3 := by norm_num
    rw [heq]
    have hlt : (3 : ℝ) ≤ Real.exp 2 := by
      have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have hlog := Real.log_le_log (by norm_num) hlt
    rwa [Real.log_exp] at hlog
  linarith

/-! ## Spherical-Cap Embedding Infrastructure -/

/-- Inverse of `stereoProj` on `S^d \ {northPole}`: every unit vector with last coordinate
`< 1` lies in the range of `stereoProj`. -/
private theorem stereoProj_surj_of_last_lt_one {d : ℕ}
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

/-- The image `mobiusMap x (stereoProj ·)` is dense in the unit sphere `S^d` (`1 ≤ d`):
any finite family of open spherical caps containing a unit vector `q₀` also contains
`mobiusMap x (stereoProj y)` for some `y : ℝ^d`. -/
private theorem exists_stereoProj_in_open_caps {d m : ℕ} (hd : 1 ≤ d)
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
  · obtain ⟨y, hy⟩ := stereoProj_surj_of_last_lt_one hp₀_norm hlast
    refine ⟨y, fun v hv => ?_⟩
    rw [hy, hmob_p₀]
    exact hS v hv
  · -- `p₀` is the north pole; approach it via `stereoProj (R • e₀)` as `R → ∞`.
    have hlast_eq : p₀.ofLp (Fin.last d) = 1 := by
      have hle : p₀.ofLp (Fin.last d) ≤ 1 := by
        have hsq : (p₀.ofLp (Fin.last d)) ^ 2 ≤ ‖p₀‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          have h1 := Finset.single_le_sum (f := fun j : Fin (d + 1) => ‖p₀.ofLp j‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ (Fin.last d))
          simpa [Real.norm_eq_abs, sq_abs] using h1
        rw [hp₀_norm] at hsq
        nlinarith
      linarith
    -- Every other coordinate of `p₀` is `0`.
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
    -- Continuity of `q ↦ mobiusMap x q` at `p₀`.
    have hpx_ne : p₀ - x ≠ 0 :=
      norm_pos_iff.mp (by have h := norm_sub_norm_le p₀ x; linarith [hp₀_norm])
    have hcont : ContinuousAt (mobiusMap x) p₀ := by
      unfold mobiusMap
      refine ContinuousAt.sub ?_ continuousAt_const
      refine ContinuousAt.smul ?_ (continuousAt_id.sub continuousAt_const)
      refine continuousAt_const.div
        (((continuousAt_id.sub continuousAt_const).norm).pow 2) ?_
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hpx_ne)
    -- Open neighborhood of `q₀` staying inside all caps in `S`.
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
    -- Choose `R > 0` large enough that `‖stereoProj (R • e₀) - p₀‖ < δ`.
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

/-- Push-forward Möbius centering for arbitrary (not necessarily injective) centers `c`
whose fiber masses are all `≤ 1 / 2`: for every `ε > 0`, there is `‖x‖ < 1` with
`‖∑_v μ(v) • mobiusMap x (stereoProj (c v))‖ < ε`. -/
private theorem exists_mobius_approx_centered_fibers {d n : ℕ}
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

/-- **Core spherical-cap embedding lemma**: given a graph `Γ` on `Fin n` with ball
representation `(c, r)` (`1 ≤ d`, `Γ.Adj u v → dist (c u) (c v) ≤ r u + r v`), probability
measure `μ` whose center-fiber masses are all `≤ 1/2`, and any `ε ∈ (0, 1)`, there exist
spherical caps `(a', ρ')` (`‖a' v‖ = 1`, `0 < ρ' v < 2`) preserving ball ply and a
centred unit embedding `f` with `sqDist f u v ≤ (8 / (1 - ε²)) * ((ρ' u)² + (ρ' v)²)`
for every edge `Γ.Adj u v`. -/
private theorem exists_spherical_cap_embedding {n d : ℕ} (hd : 1 ≤ d)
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
  obtain ⟨x, hx, hcent⟩ := exists_mobius_approx_centered_fibers c μ hfiber hε0
  -- Map each ball `B(c v, r v)` to a spherical cap `(a' v, ρ' v)` via `mobiusMap x ∘ stereoProj`.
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
  -- Define centered spherical embedding `q' v = q v - m_q` and normalize.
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
    have h2 : ∑ v : Fin n, μ v * (q' v).ofLp j = (∑ v : Fin n, μ v • q' v).ofLp j := by
      simp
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
  · -- Ply transfer to all unit vectors `q₀ ∈ S^d`.
    intro w P hw hply q₀ hq₀
    let S₀ : Finset (Fin n) := Finset.univ.filter (fun v => ‖q₀ - a' v‖ < ρ' v)
    obtain ⟨y, hy⟩ := exists_stereoProj_in_open_caps hd hx hq₀ (S := S₀)
      (fun v hv => (Finset.mem_filter.mp hv).2)
    have hsub : S₀ ⊆ Finset.univ.filter (fun v => dist y (c v) < r v) := by
      intro v hv
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ v, (hcap_lt v y).mpr (hy v hv)⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hw v)).trans (hply y)
  · -- Edge squared-distance bound via witness point `z` in `B̄(c u, r u) ∩ B̄(c v, r v)`.
    intro u v huv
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

/-- Convert a pointwise edge bound `sqDist f u v ≤ C * (a u + a v)` for a unit embedding `f`
into `lambda2Star Γ μ ≤ C * ∑_v μ(v) a(v)`. -/
private theorem lambda2Star_le_of_unit_edge_bound {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {μ : ProbMeasure n} {f : Fin n → Fin n → ℝ} (hf : IsUnitEmbedding μ f)
    {C : ℝ} (hC : 0 ≤ C) {a : Fin n → ℝ} (ha : ∀ v, 0 ≤ a v)
    (hedge : ∀ u v, Γ.Adj u v → sqDist f u v ≤ C * (a u + a v)) :
    lambda2Star Γ μ ≤ C * ∑ v : Fin n, μ v * a v := by
  have hbdd : BddBelow { r : ℝ | ∃ g : Fin n → Fin n → ℝ,
      IsUnitEmbedding μ g ∧ r = supDirichletEnergy Γ μ g } := by
    refine ⟨0, ?_⟩
    rintro r ⟨g, _, rfl⟩
    exact le_csSup (supDirichletEnergy_set_bddAbove Γ μ g)
      ⟨fun _ _ => 0, zero_mem_admissibleWeights Γ μ, by simp [dirichletEnergy]⟩
  have hle_sup : lambda2Star Γ μ ≤ supDirichletEnergy Γ μ f :=
    csInf_le hbdd ⟨f, hf, rfl⟩
  refine hle_sup.trans (csSup_le (supDirichletEnergy_set_nonempty Γ μ f) ?_)
  rintro r ⟨w, hw, rfl⟩
  unfold dirichletEnergy
  have hpt : ∀ u v : Fin n, w u v * sqDist f u v ≤ w u v * (C * (a u + a v)) := by
    intro u v
    by_cases huv : Γ.Adj u v
    · exact mul_le_mul_of_nonneg_left (hedge u v huv) (hw.nonneg u v)
    · rw [hw.support u v huv, zero_mul, zero_mul]
  have hsum1 : ∑ u : Fin n, ∑ v : Fin n, w u v * sqDist f u v ≤
      ∑ u : Fin n, ∑ v : Fin n, w u v * (C * (a u + a v)) :=
    Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => hpt u v))
  have hsplit : ∑ u : Fin n, ∑ v : Fin n, w u v * (C * (a u + a v)) =
      C * (∑ u : Fin n, (∑ v : Fin n, w u v) * a u) +
      C * (∑ v : Fin n, (∑ u : Fin n, w u v) * a v) := by
    have h1 : ∀ u : Fin n, ∑ v : Fin n, w u v * (C * (a u + a v)) =
        C * ((∑ v : Fin n, w u v) * a u) + C * ∑ v : Fin n, w u v * a v := by
      intro u
      have h2 : ∀ v : Fin n, w u v * (C * (a u + a v)) =
          w u v * (C * a u) + C * (w u v * a v) := fun v => by ring
      simp_rw [h2]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_mul]
  have hdegL : ∑ u : Fin n, (∑ v : Fin n, w u v) * a u ≤ ∑ u : Fin n, μ u * a u := by
    apply Finset.sum_le_sum
    intro u _
    have hsym : ∑ v : Fin n, w u v = ∑ v : Fin n, w v u :=
      Finset.sum_congr rfl (fun v _ => hw.symm u v)
    rw [hsym]
    exact mul_le_mul_of_nonneg_right (hw.deg_le u) (ha u)
  have hdegR : ∑ v : Fin n, (∑ u : Fin n, w u v) * a v ≤ ∑ v : Fin n, μ v * a v :=
    Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_right (hw.deg_le v) (ha v))
  have h2 : ∑ u : Fin n, ∑ v : Fin n, w u v * (C * (a u + a v)) ≤
      2 * (C * ∑ v : Fin n, μ v * a v) := by
    rw [hsplit]
    have hL := mul_le_mul_of_nonneg_left hdegL hC
    have hR := mul_le_mul_of_nonneg_left hdegR hC
    linarith
  linarith

/-- Absolute upper bound `(32 * 32^d)^(2/d) ≤ 32768` for all `2 ≤ d`. -/
private theorem cap_const_rpow_le {d : ℕ} (hd : 2 ≤ d) :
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

/-- 2-term weighted AM-GM helper: for `2 ≤ d` and `a, b ≥ 0`,
`a^(2/d) * b^(1 - 2/d) ≤ (2/d) a + (1 - 2/d) b`. -/
private theorem weighted_amgm_two {d : ℕ} (hd : 2 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ ((2 : ℝ) / d) * b ^ (1 - (2 : ℝ) / d) ≤
      ((2 : ℝ) / d) * a + (1 - (2 : ℝ) / d) * b := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hw1 : 0 ≤ (2 : ℝ) / d := by positivity
  have hw2 : 0 ≤ 1 - (2 : ℝ) / d := by
    have : (2 : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd)
    linarith
  exact Real.geom_mean_le_arith_mean2_weighted hw1 hw2 ha hb (by ring)

/-- 3-term weighted AM-GM helper for `4 ≤ d`: for `a, b ≥ 0`,
`a^(2/d) * b^(2/d) ≤ (2/d) a + (2/d) b + (1 - 4/d)`. -/
private theorem weighted_amgm_three {d : ℕ} (hd : 4 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ ((2 : ℝ) / d) * b ^ ((2 : ℝ) / d) ≤
      ((2 : ℝ) / d) * a + ((2 : ℝ) / d) * b + (1 - (4 : ℝ) / d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hw1 : 0 ≤ (4 : ℝ) / d := by positivity
  have hw2 : 0 ≤ 1 - (4 : ℝ) / d := by
    have : (4 : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd)
    linarith
  have h1 : a ^ ((1 : ℝ) / 2) * b ^ ((1 : ℝ) / 2) ≤ (a + b) / 2 := by
    have h := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) ha hb (by norm_num)
    linarith
  have h2 : (a ^ ((1 : ℝ) / 2) * b ^ ((1 : ℝ) / 2)) ^ ((4 : ℝ) / d) =
      a ^ ((2 : ℝ) / d) * b ^ ((2 : ℝ) / d) := by
    rw [Real.mul_rpow (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _),
      ← Real.rpow_mul ha, ← Real.rpow_mul hb]
    have hexp : (1 / 2 : ℝ) * ((4 : ℝ) / d) = (2 : ℝ) / d := by ring
    rw [hexp]
  have h3 : ((a + b) / 2) ^ ((4 : ℝ) / d) * (1 : ℝ) ^ (1 - (4 : ℝ) / d) ≤
      ((4 : ℝ) / d) * ((a + b) / 2) + (1 - (4 : ℝ) / d) * 1 :=
    Real.geom_mean_le_arith_mean2_weighted hw1 hw2 (by linarith) zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, mul_one] at h3
  have h4 : (a ^ ((1 : ℝ) / 2) * b ^ ((1 : ℝ) / 2)) ^ ((4 : ℝ) / d) ≤
      ((a + b) / 2) ^ ((4 : ℝ) / d) :=
    Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)) h1 hw1
  rw [h2] at h4
  have h5 : ((4 : ℝ) / d) * ((a + b) / 2) = ((2 : ℝ) / d) * a + ((2 : ℝ) / d) * b := by ring
  linarith

/-! ## Eigenvalue Bounds for Ply Ball Graphs and General Ball Graphs -/

/-- **1D interval ply ball graphs (`d = 1`)**: perturbed weighted-median separator gives
`λ₂*(Γ, μ) ≤ 12 p M` for any `p`-ply interval graph and measure `μ` with `∀ v, μ v ≤ M`. -/
theorem plyBallGraph_one_lambda2Star_le {n p : ℕ} {Γ : SimpleGraph (Fin n)}
    (h : IsPlyBallGraph 1 p Γ) (μ : ProbMeasure n) {M : ℝ} (hM : ∀ v : Fin n, μ v ≤ M) :
    lambda2Star Γ μ ≤ 12 * (p : ℝ) * M := by
  classical
  obtain ⟨_, hp1, c, r, hr, hply, hadj⟩ := h
  let x : Fin n → ℝ := fun v => (c v).ofLp 0
  have hdist_x : ∀ (y : ℝ) (v : Fin n),
      dist (WithLp.toLp 2 (fun _ : Fin 1 => y)) (c v) = |y - x v| := by
    intro y v
    rw [dist_eq_norm]
    have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 => y) - c v‖ ^ 2 = |y - x v| ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      simp [x, Real.norm_eq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 => y) - c v), abs_nonneg (y - x v)]
  have hdist_uv : ∀ u v : Fin n, dist (c u) (c v) = |x u - x v| := by
    intro u v
    have hcu : c u = WithLp.toLp 2 (fun _ : Fin 1 => x u) := by
      apply PiLp.ext; intro i; fin_cases i; rfl
    rw [hcu, hdist_x]
  -- Pick the minimum center `x v₀` with left cumulative mass `≥ 1 / 2`.
  let Cand : Finset (Fin n) :=
    Finset.univ.filter fun v => 1 / 2 ≤ ∑ u ∈ Finset.univ.filter (fun u => x u ≤ x v), μ u
  have hCand_ne : Cand.Nonempty := by
    obtain ⟨vmax, _, hvmax⟩ := Finset.exists_max_image Finset.univ x
      (Finset.univ_nonempty_iff.mpr μ.nonempty)
    refine ⟨vmax, Finset.mem_filter.mpr ⟨Finset.mem_univ vmax, ?_⟩⟩
    have hall : Finset.univ.filter (fun u => x u ≤ x vmax) = Finset.univ := by
      ext u; simp [hvmax u (Finset.mem_univ u)]
    rw [hall, μ.sum_eq_one]
    norm_num
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := Finset.exists_min_image Cand x hCand_ne
  set t0 : ℝ := x v₀
  have hle_ge_half : 1 / 2 ≤ ∑ u ∈ Finset.univ.filter (fun u => x u ≤ t0), μ u :=
    (Finset.mem_filter.mp hv₀_mem).2
  have hlt_le_half : ∑ u ∈ Finset.univ.filter (fun u => x u < t0), μ u ≤ 1 / 2 := by
    by_cases hlt_ne : (Finset.univ.filter (fun u => x u < t0)).Nonempty
    · obtain ⟨v1, hv1_mem, hv1_max⟩ := Finset.exists_max_image _ x hlt_ne
      have hv1_lt : x v1 < t0 := (Finset.mem_filter.mp hv1_mem).2
      have hnot_cand : v1 ∉ Cand := fun h => not_lt_of_ge (hv₀_min v1 h) hv1_lt
      have hlt_half : ∑ u ∈ Finset.univ.filter (fun u => x u ≤ x v1), μ u < 1 / 2 := by
        by_contra hge
        push Not at hge
        exact hnot_cand (Finset.mem_filter.mpr ⟨Finset.mem_univ v1, hge⟩)
      have heq_set : Finset.univ.filter (fun u => x u < t0) =
          Finset.univ.filter (fun u => x u ≤ x v1) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => hv1_max u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩),
          fun h => lt_of_le_of_lt h hv1_lt⟩
      rw [heq_set]
      exact le_of_lt hlt_half
    · rw [Finset.not_nonempty_iff_eq_empty] at hlt_ne
      rw [hlt_ne, Finset.sum_empty]
      norm_num
  have hgt_le_half : ∑ u ∈ Finset.univ.filter (fun u => t0 < x u), μ u ≤ 1 / 2 := by
    have hdisj : Disjoint (Finset.univ.filter (fun u => x u ≤ t0))
        (Finset.univ.filter (fun u => t0 < x u)) := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      linarith
    have hunion : Finset.univ.filter (fun u => x u ≤ t0) ∪
        Finset.univ.filter (fun u => t0 < x u) = Finset.univ := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_or_gt (x u) t0
    have htot : (∑ u ∈ Finset.univ.filter (fun u => x u ≤ t0), μ u) +
        (∑ u ∈ Finset.univ.filter (fun u => t0 < x u), μ u) = 1 := by
      rw [← Finset.sum_union hdisj, hunion, μ.sum_eq_one]
    linarith
  -- Perturb `t0` to `t' = t0 + η` avoiding all right endpoints `x u + r u` and all `x v > t0`.
  let gaps : Finset ℝ :=
    (Finset.univ.image r) ∪
    ((Finset.univ.image (fun u => x u + r u - t0)).filter (fun g => 0 < g)) ∪
    ((Finset.univ.image (fun v => x v - t0)).filter (fun g => 0 < g))
  have hgaps_ne : gaps.Nonempty :=
    ⟨r ⟨0, μ.pos_n⟩, Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem r (Finset.mem_univ _)))⟩
  have hgaps_pos : ∀ g ∈ gaps, 0 < g := by
    intro g hg
    simp only [gaps, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hg
    rcases hg with (⟨v, rfl⟩ | ⟨_, hpos⟩) | ⟨_, hpos⟩
    · exact hr v
    · exact hpos
    · exact hpos
  obtain ⟨gmin, hgmin_mem, hgmin_min⟩ := Finset.exists_min_image gaps id hgaps_ne
  set η : ℝ := gmin / 2
  have hη_pos : 0 < η := half_pos (hgaps_pos gmin hgmin_mem)
  set t' : ℝ := t0 + η
  let Z : Finset (Fin n) := Finset.univ.filter (fun v => |t' - x v| < r v)
  have hZ_card : (Z.card : ℝ) ≤ (p : ℝ) := by
    have hq_eq : Z = Finset.univ.filter
        (fun v => dist (WithLp.toLp 2 (fun _ : Fin 1 => t')) (c v) < r v) := by
      ext v; simp [Z, hdist_x]
    rw [hq_eq]
    exact_mod_cast hply (WithLp.toLp 2 (fun _ : Fin 1 => t'))
  have hZ_eq_t0 : ∀ v : Fin n, x v = t0 → v ∈ Z := by
    intro v hv
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ v, ?_⟩
    have hle_r : gmin ≤ r v := hgmin_min (r v)
      (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem r (Finset.mem_univ v))))
    have hdiff : t' - x v = η := by dsimp only [t']; linarith
    rw [hdiff, abs_of_pos hη_pos]
    dsimp only [η]
    linarith [hgaps_pos gmin hgmin_mem]
  have hno_cross : ∀ u v : Fin n, u ∉ Z → v ∉ Z → x u < t0 → t0 < x v → ¬ Γ.Adj u v := by
    intro u v huZ hvZ hu_lt hv_gt huv
    have hu_ge : r u ≤ |t' - x u| := by
      by_contra hlt; push Not at hlt
      exact huZ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩)
    have hv_ge : r v ≤ |t' - x v| := by
      by_contra hlt; push Not at hlt
      exact hvZ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩)
    have htu_pos : 0 < t' - x u := by dsimp only [t']; linarith
    have hv_gap : gmin ≤ x v - t0 := hgmin_min (x v - t0)
      (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ v), by linarith⟩))
    have htv_pos : 0 < x v - t' := by dsimp only [t', η]; linarith
    rw [abs_of_pos htu_pos] at hu_ge
    rw [abs_of_neg (by linarith : t' - x v < 0)] at hv_ge
    have hne_end : x u + r u ≠ t' := by
      intro heq
      have hpos_gap : 0 < x u + r u - t0 := by dsimp only [t'] at heq; linarith
      have hle_gap : gmin ≤ x u + r u - t0 := hgmin_min (x u + r u - t0)
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem _ (Finset.mem_univ u), hpos_gap⟩)))
      dsimp only [t', η] at heq
      linarith
    have hu_strict : r u < t' - x u := lt_of_le_of_ne hu_ge (fun h => hne_end (by linarith))
    have htouch := hadj u v huv
    rw [hdist_uv u v, abs_of_neg (by linarith : x u - x v < 0)] at htouch
    linarith
  -- Every connected component of `Γ - Z` lies wholly in `{x < t0}` or `{t0 < x}`.
  have hcomp_sep : HasComponentSeparator Γ μ (p : ℝ) (2 / 3) := by
    refine ⟨Z, hZ_card, fun comp => ?_⟩
    by_cases hne : (compVerts Γ Z comp).Nonempty
    · obtain ⟨w, hw⟩ := hne
      have hwZ : w ∉ Z := (Finset.mem_filter.mp hw).2.1
      have hwc := (Finset.mem_filter.mp hw).2.2
      have hwalk_same : ∀ (a b : {u : Fin n | u ∉ Z}),
          (Γ.induce {u : Fin n | u ∉ Z}).Walk a b →
            (x a.1 < t0 → x b.1 < t0) ∧ (t0 < x a.1 → t0 < x b.1) := by
        intro a b walk
        induction walk with
        | nil => exact ⟨id, id⟩
        | @cons a b _ hab _ ih =>
          have ha_ne : x a.1 ≠ t0 := fun h => a.2 (hZ_eq_t0 a.1 h)
          have hb_ne : x b.1 ≠ t0 := fun h => b.2 (hZ_eq_t0 b.1 h)
          constructor
          · intro ha_lt
            have hb_lt : x b.1 < t0 := by
              rcases lt_or_gt_of_ne hb_ne with h | h
              · exact h
              · exact absurd hab (hno_cross a.1 b.1 a.2 b.2 ha_lt h)
            exact ih.1 hb_lt
          · intro ha_gt
            have hb_gt : t0 < x b.1 := by
              rcases lt_or_gt_of_ne hb_ne with h | h
              · exact absurd hab.symm (hno_cross b.1 a.1 b.2 a.2 h ha_gt)
              · exact h
            exact ih.2 hb_gt
      have hreach_same_side : ∀ v ∈ compVerts Γ Z comp,
          (x w < t0 → x v < t0) ∧ (t0 < x w → t0 < x v) := by
        intro v hv
        have hvZ : v ∉ Z := (Finset.mem_filter.mp hv).2.1
        have hvc := (Finset.mem_filter.mp hv).2.2
        have hreach : (Γ.induce {a : Fin n | a ∉ Z}).Reachable ⟨w, hwZ⟩ ⟨v, hvZ⟩ :=
          SimpleGraph.ConnectedComponent.exact (hwc.trans hvc.symm)
        obtain ⟨walk⟩ := hreach
        exact hwalk_same ⟨w, hwZ⟩ ⟨v, hvZ⟩ walk
      have hw_ne : x w ≠ t0 := fun h => hwZ (hZ_eq_t0 w h)
      rcases lt_or_gt_of_ne hw_ne with hw_lt | hw_gt
      · have hsub : compVerts Γ Z comp ⊆ Finset.univ.filter (fun v => x v < t0) :=
          fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (hreach_same_side v hv).1 hw_lt⟩
        have h1 : μ.measure (compVerts Γ Z comp) ≤
            ∑ v ∈ Finset.univ.filter (fun v => x v < t0), μ v :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => le_of_lt (μ.pos v))
        linarith
      · have hsub : compVerts Γ Z comp ⊆ Finset.univ.filter (fun v => t0 < x v) :=
          fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (hreach_same_side v hv).2 hw_gt⟩
        have h1 : μ.measure (compVerts Γ Z comp) ≤
            ∑ v ∈ Finset.univ.filter (fun v => t0 < x v), μ v :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => le_of_lt (μ.pos v))
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]; simp [ProbMeasure.measure]; norm_num
  exact lambda2Star_le_of_componentSeparator Γ μ (Nat.cast_nonneg p) hcomp_sep hM

/-- **Reweighted eigenvalue bound for `p`-ply ball graphs in `ℝ^d` (`2 ≤ d`)**:
with explicit absolute constant `262144` (zero `d`-dependence!),
`λ₂*(Γ, μ) ≤ 262144 · (p M)^{2/d}` for every `μ` with `∀ v, μ v ≤ M`. -/
theorem plyBallGraph_lambda2Star_le {n d p : ℕ} (hd2 : 2 ≤ d)
    {Γ : SimpleGraph (Fin n)} (h : IsPlyBallGraph d p Γ)
    (μ : ProbMeasure n) {M : ℝ} (hM : ∀ v : Fin n, μ v ≤ M) :
    lambda2Star Γ μ ≤ 262144 * ((p : ℝ) * M) ^ ((2 : ℝ) / d) := by
  classical
  obtain ⟨hd1, hp1, c, r, hr, hply, hadj⟩ := h
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hM_pos : 0 < M := lt_of_lt_of_le (μ.pos ⟨0, μ.pos_n⟩) (hM ⟨0, μ.pos_n⟩)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  by_cases hfiber : ∀ q₀ : EuclideanSpace ℝ (Fin d),
      (∑ v ∈ Finset.univ.filter (fun v => c v = q₀), μ v) ≤ 1 / 2
  · -- Main case: Möbius centering + radial-cone packing + 2-term weighted AM-GM.
    apply le_of_forall_pos_le_add
    intro η hη
    set K : ℝ := 262144 * ((p : ℝ) * M) ^ ((2 : ℝ) / d)
    have hK_pos : 0 < K := by positivity
    set ε : ℝ := Real.sqrt (min (1 / 2) (η / (2 * K + η)))
    have hεsq_pos : 0 < min (1 / 2) (η / (2 * K + η)) :=
      lt_min (by norm_num) (div_pos hη (by linarith))
    have hε0 : 0 < ε := Real.sqrt_pos.mpr hεsq_pos
    have hεsq_eq : ε ^ 2 = min (1 / 2) (η / (2 * K + η)) := Real.sq_sqrt (le_of_lt hεsq_pos)
    have hεsq_le_half : ε ^ 2 ≤ 1 / 2 := by rw [hεsq_eq]; exact min_le_left _ _
    have hε1 : ε < 1 := by nlinarith
    obtain ⟨a', ρ', f, ha'_norm, hρ'_bds, hf_unit, hply_S, hedge⟩ :=
      exists_spherical_cap_embedding hd1 μ c r hr hadj hfiber hε0 hε1
    have hpack : ∑ v : Fin n, (ρ' v) ^ d ≤ 32 * (32 : ℝ) ^ d * (p : ℝ) := by
      have h1 := radialCone_weighted_cap_bound_full ha'_norm
        (fun v => (hρ'_bds v).1) (fun v => le_of_lt (hρ'_bds v).2)
        (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one) (le_of_lt hp_pos)
        (fun q₀ hq₀ => hply_S (fun _ => 1) (p : ℝ) (fun _ => zero_le_one)
          (fun y => by simpa using (by exact_mod_cast hply y :
            ((Finset.univ.filter fun v => dist y (c v) < r v).card : ℝ) ≤ (p : ℝ))) q₀ hq₀)
      simpa using h1
    set Cd : ℝ := 32 * (32 : ℝ) ^ d
    have hCd_pos : 0 < Cd := by positivity
    set T : ℝ := (Cd * (p : ℝ) * M) ^ ((1 : ℝ) / d)
    have hT_pos : 0 < T := Real.rpow_pos_of_pos (by positivity) _
    have hT_sq : T ^ 2 = (Cd * (p : ℝ) * M) ^ ((2 : ℝ) / d) := by
      dsimp only [T]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    have hT_pow_d : T ^ d = Cd * (p : ℝ) * M := by
      dsimp only [T]
      rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel (ne_of_gt hd_pos), Real.rpow_one]
    have hsum_sq : ∑ v : Fin n, μ v * (ρ' v) ^ 2 ≤ T ^ 2 := by
      have hpt : ∀ v : Fin n,
          (ρ' v) ^ 2 / T ^ 2 ≤ ((2 : ℝ) / d) * ((ρ' v) ^ d / (Cd * (p : ℝ) * M)) +
            (1 - (2 : ℝ) / d) := by
        intro v
        have h1 := weighted_amgm_two hd2
          (a := (ρ' v) ^ d / (Cd * (p : ℝ) * M)) (b := 1) (by
            exact div_nonneg (pow_nonneg (le_of_lt (hρ'_bds v).1) d) (by positivity)) zero_le_one
        rw [Real.one_rpow, mul_one, mul_one] at h1
        have hlhs : ((ρ' v) ^ d / (Cd * (p : ℝ) * M)) ^ ((2 : ℝ) / d) = (ρ' v) ^ 2 / T ^ 2 := by
          rw [← hT_pow_d, ← div_pow, ← Real.rpow_natCast _ d,
            ← Real.rpow_mul (div_nonneg (le_of_lt (hρ'_bds v).1) (le_of_lt hT_pos)),
            mul_div_cancel₀ 2 (ne_of_gt hd_pos), Real.rpow_two, div_pow]
        rwa [hlhs] at h1
      have hsum1 : (∑ v : Fin n, μ v * (ρ' v) ^ 2) / T ^ 2 ≤ 1 := by
        calc
          (∑ v : Fin n, μ v * (ρ' v) ^ 2) / T ^ 2
              = ∑ v : Fin n, μ v * ((ρ' v) ^ 2 / T ^ 2) := by
                rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun v _ => by ring)
          _ ≤ ∑ v : Fin n, μ v * (((2 : ℝ) / d) * ((ρ' v) ^ d / (Cd * (p : ℝ) * M)) +
                (1 - (2 : ℝ) / d)) :=
                Finset.sum_le_sum
                  (fun v _ => mul_le_mul_of_nonneg_left (hpt v) (le_of_lt (μ.pos v)))
          _ = ((2 : ℝ) / d) * ((∑ v : Fin n, μ v * (ρ' v) ^ d) / (Cd * (p : ℝ) * M)) +
                (1 - (2 : ℝ) / d) * (∑ v : Fin n, μ v) := by
                simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
                congr 1
                · rw [Finset.sum_div, Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro v _; ring
                · ring
          _ ≤ ((2 : ℝ) / d) * ((M * (Cd * (p : ℝ))) / (Cd * (p : ℝ) * M)) +
                (1 - (2 : ℝ) / d) * 1 := by
                rw [μ.sum_eq_one]
                have hμρ : ∑ v : Fin n, μ v * (ρ' v) ^ d ≤ M * (Cd * (p : ℝ)) := by
                  calc
                    ∑ v : Fin n, μ v * (ρ' v) ^ d
                        ≤ ∑ v : Fin n, M * (ρ' v) ^ d :=
                          Finset.sum_le_sum (fun v _ =>
                            mul_le_mul_of_nonneg_right (hM v)
                              (pow_nonneg (le_of_lt (hρ'_bds v).1) d))
                    _ = M * ∑ v : Fin n, (ρ' v) ^ d := (Finset.mul_sum _ _ _).symm
                    _ ≤ M * (Cd * (p : ℝ)) := mul_le_mul_of_nonneg_left hpack (le_of_lt hM_pos)
                have hdiv := div_le_div_of_nonneg_right hμρ
                  (by positivity : 0 ≤ Cd * (p : ℝ) * M)
                have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 2 / d)
                linarith
          _ = 1 := by
                have hne : Cd * (p : ℝ) * M ≠ 0 := by positivity
                have hfrac : M * (Cd * (p : ℝ)) / (Cd * (p : ℝ) * M) = 1 := by
                  field_simp [hne]
                rw [hfrac]; ring
      exact (div_le_one (sq_pos_of_pos hT_pos)).mp hsum1
    have hT2_le : T ^ 2 ≤ 32768 * ((p : ℝ) * M) ^ ((2 : ℝ) / d) := by
      rw [hT_sq, show Cd * (p : ℝ) * M = Cd * ((p : ℝ) * M) by ring,
        Real.mul_rpow (le_of_lt hCd_pos) (by positivity)]
      exact mul_le_mul_of_nonneg_right (cap_const_rpow_le hd2) (Real.rpow_nonneg (by positivity) _)
    have h1e_pos : 0 < 1 - ε ^ 2 := by linarith
    have hlam := lambda2Star_le_of_unit_edge_bound hf_unit
      (div_nonneg (by norm_num) (le_of_lt h1e_pos)) (fun v => sq_nonneg (ρ' v)) hedge
    have hstep : lambda2Star Γ μ ≤ K / (1 - ε ^ 2) := by
      calc
        lambda2Star Γ μ ≤ (8 / (1 - ε ^ 2)) * ∑ v : Fin n, μ v * (ρ' v) ^ 2 := hlam
        _ ≤ (8 / (1 - ε ^ 2)) * (32768 * ((p : ℝ) * M) ^ ((2 : ℝ) / d)) :=
              mul_le_mul_of_nonneg_left (hsum_sq.trans hT2_le) (by positivity)
        _ = K / (1 - ε ^ 2) := by dsimp only [K]; ring
    have hgap : K / (1 - ε ^ 2) ≤ K + η := by
      rw [div_le_iff₀ h1e_pos]
      have hε_bound : ε ^ 2 ≤ η / (2 * K + η) := by rw [hεsq_eq]; exact min_le_right _ _
      have h1 : ε ^ 2 * (2 * K + η) ≤ η := (le_div_iff₀ (by linarith)).mp hε_bound
      nlinarith
    exact hstep.trans hgap
  · -- Heavy center fiber: `1/2 < ∑_{c v = q₀} μ v ≤ p * M`, so `λ₂* ≤ 2 ≤ 4 (p M)^{2/d}`.
    push Not at hfiber
    obtain ⟨q₀, hq₀⟩ := hfiber
    have hsub : Finset.univ.filter (fun v => c v = q₀) ⊆
        Finset.univ.filter (fun v => dist q₀ (c v) < r v) := by
      intro v hv
      rw [Finset.mem_filter] at hv ⊢
      exact ⟨Finset.mem_univ v, by rw [hv.2, dist_self]; exact hr v⟩
    have hpm_gt : 1 / 2 < (p : ℝ) * M := by
      calc
        (1 / 2 : ℝ) < ∑ v ∈ Finset.univ.filter (fun v => c v = q₀), μ v := hq₀
        _ ≤ ∑ _v ∈ Finset.univ.filter (fun v => c v = q₀), M :=
              Finset.sum_le_sum (fun v _ => hM v)
        _ = ((Finset.univ.filter (fun v => c v = q₀)).card : ℝ) * M := by simp
        _ ≤ (p : ℝ) * M :=
              mul_le_mul_of_nonneg_right
                (by exact_mod_cast (Finset.card_le_card hsub).trans (hply q₀)) (le_of_lt hM_pos)
    have hrpow_ge : (1 / 2 : ℝ) ≤ ((p : ℝ) * M) ^ ((2 : ℝ) / d) := by
      have h2d_le1 : (2 : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd2)
      calc
        (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 2 : ℝ) ^ ((2 : ℝ) / d) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h2d_le1
        _ ≤ ((p : ℝ) * M) ^ ((2 : ℝ) / d) :=
              Real.rpow_le_rpow (by norm_num) (le_of_lt hpm_gt) (by positivity)
    exact (lambda2Star_le_two Γ μ).trans (by linarith)

/-- Clique-weighted fractional ply lemma for general ball graphs: weighting each vertex `v`
by `1 / (deg_Γ(v) + 1)` has pointwise fractional ply at most `1` everywhere in `ℝ^d`. -/
private theorem ballGraph_invDeg_ply_le_one {n d : ℕ} {Γ : SimpleGraph (Fin n)}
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

/-- **Reweighted eigenvalue bound for general ball graphs in `ℝ^d` (`4 ≤ d`, NO ply bound!)**:
with pure absolute constant `262144` (ZERO `d`-dependence!),
`λ₂*(Γ, μ) ≤ 262144 · (M · ∑_v μ(v)(deg_Γ(v) + 1))^{2/d}`. -/
theorem ballGraph_lambda2Star_le {n d : ℕ} (hd4 : 4 ≤ d)
    {Γ : SimpleGraph (Fin n)} (h : IsBallGraph d Γ)
    (μ : ProbMeasure n) {M : ℝ} (hM : ∀ v : Fin n, μ v ≤ M) :
    lambda2Star Γ μ ≤
      262144 * (M * ∑ v : Fin n, μ v * ((deg Γ v : ℝ) + 1)) ^ ((2 : ℝ) / d) := by
  classical
  obtain ⟨hd1, c, r, hr, hadj⟩ := h
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hM_pos : 0 < M := lt_of_lt_of_le (μ.pos ⟨0, μ.pos_n⟩) (hM ⟨0, μ.pos_n⟩)
  set A : ℝ := ∑ v : Fin n, μ v * ((deg Γ v : ℝ) + 1)
  have hA_ge1 : 1 ≤ A := by
    calc
      (1 : ℝ) = ∑ v : Fin n, μ v * 1 := by simp [μ.sum_eq_one]
      _ ≤ A := Finset.sum_le_sum (fun v _ =>
            mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) (deg Γ v)])
              (le_of_lt (μ.pos v)))
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_ge1
  by_cases hfiber : ∀ q₀ : EuclideanSpace ℝ (Fin d),
      (∑ v ∈ Finset.univ.filter (fun v => c v = q₀), μ v) ≤ 1 / 2
  · apply le_of_forall_pos_le_add
    intro η hη
    set K : ℝ := 262144 * (M * A) ^ ((2 : ℝ) / d)
    have hK_pos : 0 < K := by positivity
    set ε : ℝ := Real.sqrt (min (1 / 2) (η / (2 * K + η)))
    have hεsq_pos : 0 < min (1 / 2) (η / (2 * K + η)) :=
      lt_min (by norm_num) (div_pos hη (by linarith))
    have hε0 : 0 < ε := Real.sqrt_pos.mpr hεsq_pos
    have hεsq_eq : ε ^ 2 = min (1 / 2) (η / (2 * K + η)) := Real.sq_sqrt (le_of_lt hεsq_pos)
    have hεsq_le_half : ε ^ 2 ≤ 1 / 2 := by rw [hεsq_eq]; exact min_le_left _ _
    have hε1 : ε < 1 := by nlinarith
    obtain ⟨a', ρ', f, ha'_norm, hρ'_bds, hf_unit, hply_S, hedge⟩ :=
      exists_spherical_cap_embedding hd1 μ c r hr (fun u v huv => ((hadj u v).mp huv).2)
        hfiber hε0 hε1
    let D : Fin n → ℝ := fun v => (deg Γ v : ℝ) + 1
    have hD_pos : ∀ v, 0 < D v := fun v => by dsimp only [D]; positivity
    set Cd : ℝ := 32 * (32 : ℝ) ^ d
    have hCd_pos : 0 < Cd := by positivity
    have hpack : ∑ v : Fin n, (1 / D v) * (ρ' v) ^ d ≤ Cd := by
      have h1 := radialCone_weighted_cap_bound_full ha'_norm
        (fun v => (hρ'_bds v).1) (fun v => le_of_lt (hρ'_bds v).2)
        (w := fun v => 1 / D v) (fun v => le_of_lt (one_div_pos.mpr (hD_pos v)))
        zero_le_one (fun q₀ hq₀ => hply_S (fun v => 1 / D v) 1
          (fun v => le_of_lt (one_div_pos.mpr (hD_pos v)))
          (fun y => ballGraph_invDeg_ply_le_one hadj y) q₀ hq₀)
      simpa [Cd] using h1
    -- 3-term weighted AM-GM (`2/d + 2/d + (1 - 4/d) = 1`) eliminates `D v` identically!
    have hsum_sq :
        ∑ v : Fin n, μ v * (ρ' v) ^ 2 ≤ Cd ^ ((2 : ℝ) / d) * (M * A) ^ ((2 : ℝ) / d) := by
      have hden_pos : 0 < Cd ^ ((2 : ℝ) / d) * (M * A) ^ ((2 : ℝ) / d) := by positivity
      have hpt : ∀ v : Fin n,
          (ρ' v) ^ 2 / (Cd ^ ((2 : ℝ) / d) * (M * A) ^ ((2 : ℝ) / d)) ≤
            ((2 : ℝ) / d) * ((ρ' v) ^ d / (D v * Cd * M)) +
            ((2 : ℝ) / d) * (D v / A) + (1 - (4 : ℝ) / d) := by
        intro v
        have ha_nn : 0 ≤ (ρ' v) ^ d / (D v * Cd * M) :=
          div_nonneg (pow_nonneg (le_of_lt (hρ'_bds v).1) d) (by positivity)
        have hb_nn : 0 ≤ D v / A := div_nonneg (le_of_lt (hD_pos v)) (le_of_lt hA_pos)
        have h3 := weighted_amgm_three hd4 ha_nn hb_nn
        have hlhs :
            ((ρ' v) ^ d / (D v * Cd * M)) ^ ((2 : ℝ) / d) * (D v / A) ^ ((2 : ℝ) / d) =
              (ρ' v) ^ 2 / (Cd ^ ((2 : ℝ) / d) * (M * A) ^ ((2 : ℝ) / d)) := by
          have hD_ne : D v ≠ 0 := ne_of_gt (hD_pos v)
          have hprod : (ρ' v) ^ d / (D v * Cd * M) * (D v / A) = (ρ' v) ^ d / (Cd * (M * A)) := by
            field_simp [hD_ne, ne_of_gt hCd_pos, ne_of_gt hM_pos, ne_of_gt hA_pos]
          rw [← Real.mul_rpow ha_nn hb_nn, hprod,
            Real.div_rpow (pow_nonneg (le_of_lt (hρ'_bds v).1) d) (by positivity),
            ← Real.rpow_natCast (ρ' v) d, ← Real.rpow_mul (le_of_lt (hρ'_bds v).1),
            mul_div_cancel₀ 2 (ne_of_gt hd_pos), Real.rpow_two,
            Real.mul_rpow (le_of_lt hCd_pos) (by positivity)]
        rwa [hlhs] at h3
      have hdiv_le1 :
          (∑ v : Fin n, μ v * (ρ' v) ^ 2) / (Cd ^ ((2 : ℝ) / d) * (M * A) ^ ((2 : ℝ) / d)) ≤ 1 := by
        calc
          (∑ v : Fin n, μ v * (ρ' v) ^ 2) / (Cd ^ ((2 : ℝ) / d) * (M * A) ^ ((2 : ℝ) / d))
              = ∑ v : Fin n, μ v *
                  ((ρ' v) ^ 2 / (Cd ^ ((2 : ℝ) / d) * (M * A) ^ ((2 : ℝ) / d))) := by
                rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun v _ => by ring)
          _ ≤ ∑ v : Fin n, μ v *
                (((2 : ℝ) / d) * ((ρ' v) ^ d / (D v * Cd * M)) +
                  ((2 : ℝ) / d) * (D v / A) + (1 - (4 : ℝ) / d)) :=
                Finset.sum_le_sum
                  (fun v _ => mul_le_mul_of_nonneg_left (hpt v) (le_of_lt (μ.pos v)))
          _ = ((2 : ℝ) / d) * ((∑ v : Fin n, μ v * ((1 / D v) * (ρ' v) ^ d)) / (Cd * M)) +
              ((2 : ℝ) / d) * ((∑ v : Fin n, μ v * D v) / A) +
              (1 - (4 : ℝ) / d) * (∑ v : Fin n, μ v) := by
                simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
                congr 1
                · congr 1
                  · rw [Finset.sum_div, Finset.mul_sum]
                    apply Finset.sum_congr rfl; intro v _
                    field_simp [ne_of_gt (hD_pos v), ne_of_gt hCd_pos, ne_of_gt hM_pos]
                  · rw [Finset.sum_div, Finset.mul_sum]
                    apply Finset.sum_congr rfl; intro v _
                    field_simp [ne_of_gt (hD_pos v), ne_of_gt hCd_pos, ne_of_gt hM_pos]
                · ring
          _ ≤ ((2 : ℝ) / d) * ((M * Cd) / (Cd * M)) + ((2 : ℝ) / d) * (A / A) +
                (1 - (4 : ℝ) / d) * 1 := by
                rw [μ.sum_eq_one]
                have hterm1 : ∑ v : Fin n, μ v * ((1 / D v) * (ρ' v) ^ d) ≤ M * Cd := by
                  calc
                    ∑ v : Fin n, μ v * ((1 / D v) * (ρ' v) ^ d)
                        ≤ ∑ v : Fin n, M * ((1 / D v) * (ρ' v) ^ d) :=
                          Finset.sum_le_sum (fun v _ =>
                            mul_le_mul_of_nonneg_right (hM v) (by
                              exact mul_nonneg (le_of_lt (one_div_pos.mpr (hD_pos v)))
                                (pow_nonneg (le_of_lt (hρ'_bds v).1) d)))
                    _ = M * ∑ v : Fin n, (1 / D v) * (ρ' v) ^ d := (Finset.mul_sum _ _ _).symm
                    _ ≤ M * Cd := mul_le_mul_of_nonneg_left hpack (le_of_lt hM_pos)
                have hdiv1 := div_le_div_of_nonneg_right hterm1 (by positivity : 0 ≤ Cd * M)
                have hmul1 := mul_le_mul_of_nonneg_left hdiv1 (by positivity : (0 : ℝ) ≤ 2 / d)
                linarith
          _ = 1 := by
                have hne : Cd * M ≠ 0 := by positivity
                have hf1 : M * Cd / (Cd * M) = 1 := by field_simp [hne]
                have hf2 : A / A = 1 := div_self (ne_of_gt hA_pos)
                rw [hf1, hf2]; ring
      exact (div_le_one hden_pos).mp hdiv_le1
    have h1e_pos : 0 < 1 - ε ^ 2 := by linarith
    have hlam := lambda2Star_le_of_unit_edge_bound hf_unit
      (div_nonneg (by norm_num) (le_of_lt h1e_pos)) (fun v => sq_nonneg (ρ' v)) hedge
    have hCd_le : Cd ^ ((2 : ℝ) / d) ≤ 32768 := cap_const_rpow_le hd2
    have hstep : lambda2Star Γ μ ≤ K / (1 - ε ^ 2) := by
      have h1 : ∑ v : Fin n, μ v * (ρ' v) ^ 2 ≤ 32768 * (M * A) ^ ((2 : ℝ) / d) :=
        hsum_sq.trans (mul_le_mul_of_nonneg_right hCd_le (Real.rpow_nonneg (by positivity) _))
      calc
        lambda2Star Γ μ ≤ (8 / (1 - ε ^ 2)) * ∑ v : Fin n, μ v * (ρ' v) ^ 2 := hlam
        _ ≤ (8 / (1 - ε ^ 2)) * (32768 * (M * A) ^ ((2 : ℝ) / d)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = K / (1 - ε ^ 2) := by dsimp only [K]; ring
    have hgap : K / (1 - ε ^ 2) ≤ K + η := by
      rw [div_le_iff₀ h1e_pos]
      have hε_bound : ε ^ 2 ≤ η / (2 * K + η) := by rw [hεsq_eq]; exact min_le_right _ _
      have h1 : ε ^ 2 * (2 * K + η) ≤ η := (le_div_iff₀ (by linarith)).mp hε_bound
      nlinarith
    exact hstep.trans hgap
  · -- Heavy center fiber `S₀ = {v | c v = q₀}` is a clique with `μ(S₀) > 1/2`, so `M * A > 1/4`.
    push Not at hfiber
    obtain ⟨q₀, hq₀⟩ := hfiber
    let S₀ : Finset (Fin n) := Finset.univ.filter (fun v => c v = q₀)
    have hS₀_card_gt : 1 / 2 < (S₀.card : ℝ) * M := by
      calc
        (1 / 2 : ℝ) < ∑ v ∈ S₀, μ v := hq₀
        _ ≤ ∑ _v ∈ S₀, M := Finset.sum_le_sum (fun v _ => hM v)
        _ = (S₀.card : ℝ) * M := by simp
    have hdeg_S₀ : ∀ v ∈ S₀, (S₀.card : ℝ) ≤ (deg Γ v : ℝ) + 1 := by
      intro v hv
      have hsub : S₀.erase v ⊆ Finset.univ.filter (fun u => Γ.Adj v u) := by
        intro u hu
        rw [Finset.mem_erase] at hu
        rw [Finset.mem_filter]
        have hv' := (Finset.mem_filter.mp hv).2
        have hu' := (Finset.mem_filter.mp hu.2).2
        refine ⟨Finset.mem_univ u, (hadj v u).mpr ⟨hu.1.symm, ?_⟩⟩
        rw [hv', hu', dist_self]
        linarith [hr v, hr u]
      have hcard_le : (S₀.erase v).card ≤ deg Γ v := Finset.card_le_card hsub
      have herase : (S₀.erase v).card + 1 = S₀.card := Finset.card_erase_add_one hv
      exact_mod_cast (by omega : S₀.card ≤ deg Γ v + 1)
    have hA_gt : (S₀.card : ℝ) / 2 < A := by
      have h1 : ∑ v ∈ S₀, μ v * ((deg Γ v : ℝ) + 1) ≤ A :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S₀)
          (fun v _ _ => mul_nonneg (le_of_lt (μ.pos v)) (by positivity))
      have h2 : (S₀.card : ℝ) * (∑ v ∈ S₀, μ v) ≤ ∑ v ∈ S₀, μ v * ((deg Γ v : ℝ) + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro v hv
        have := mul_le_mul_of_nonneg_left (hdeg_S₀ v hv) (le_of_lt (μ.pos v))
        linarith [show (S₀.card : ℝ) * μ v = μ v * (S₀.card : ℝ) by ring]
      have hcard_nn : (0 : ℝ) ≤ (S₀.card : ℝ) := Nat.cast_nonneg _
      have hcard_pos : (0 : ℝ) < (S₀.card : ℝ) := by nlinarith
      nlinarith
    have hMA_gt : 1 / 4 < M * A := by nlinarith
    have hrpow_ge : (1 / 4 : ℝ) ≤ (M * A) ^ ((2 : ℝ) / d) := by
      have h2d_le1 : (2 : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd2)
      calc
        (1 / 4 : ℝ) = (1 / 4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 4 : ℝ) ^ ((2 : ℝ) / d) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h2d_le1
        _ ≤ (M * A) ^ ((2 : ℝ) / d) :=
              Real.rpow_le_rpow (by norm_num) (le_of_lt hMA_gt) (by positivity)
    exact (lambda2Star_le_two Γ μ).trans (by linarith)

/-- **Degree-weighted `γ_∞` bound for general ball graphs in ALL dimensions `2 ≤ d`
(NO ply bound!)**: with vertex capacities `w(v) = (deg_Γ(v) + 1)^{-2/d}` and uniform
measure `π(v) = 1/n` (`2 ≤ n`), `γ_∞(G, π, w) ≤ 524288 · n^{1 - 2/d}`. -/
theorem ballGraph_gammaInfty_degWeighted_le {n m d : ℕ} (hn : 2 ≤ n) (hd2 : 2 ≤ d)
    {G : Digraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (h : IsBallGraph d Γ) {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) :
    let w : Fin n → ℝ := fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d)
    have hw : ∀ v : Fin n, 0 < w v := fun v =>
      Real.rpow_pos_of_pos (by positivity) _
    gammaInfty G π (vertexCostCapacities G w hw) ≤ 524288 * (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
  classical
  intro w hw
  obtain ⟨hd1, c, r, hr, hadj⟩ := h
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1m2d_nn : 0 ≤ 1 - (2 : ℝ) / d := by
    have : (2 : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd2)
    linarith
  by_cases hfiber : ∀ q₀ : EuclideanSpace ℝ (Fin d),
      (∑ v ∈ Finset.univ.filter (fun v => c v = q₀), π v) ≤ 1 / 2
  · apply le_of_forall_pos_le_add
    intro η hη
    set K : ℝ := 524288 * (n : ℝ) ^ (1 - (2 : ℝ) / d)
    have hK_pos : 0 < K := by positivity
    set ε : ℝ := Real.sqrt (min (1 / 2) (η / (2 * K + η)))
    have hεsq_pos : 0 < min (1 / 2) (η / (2 * K + η)) :=
      lt_min (by norm_num) (div_pos hη (by linarith))
    have hε0 : 0 < ε := Real.sqrt_pos.mpr hεsq_pos
    have hεsq_eq : ε ^ 2 = min (1 / 2) (η / (2 * K + η)) := Real.sq_sqrt (le_of_lt hεsq_pos)
    have hεsq_le_half : ε ^ 2 ≤ 1 / 2 := by rw [hεsq_eq]; exact min_le_left _ _
    have hε1 : ε < 1 := by nlinarith
    obtain ⟨a', ρ', f, ha'_norm, hρ'_bds, hf_unit, hply_S, hedge⟩ :=
      exists_spherical_cap_embedding hd1 π c r hr (fun u v huv => ((hadj u v).mp huv).2)
        hfiber hε0 hε1
    let D : Fin n → ℝ := fun v => (deg Γ v : ℝ) + 1
    have hD_pos : ∀ v, 0 < D v := fun v => by dsimp only [D]; positivity
    set Cd : ℝ := 32 * (32 : ℝ) ^ d
    have hCd_pos : 0 < Cd := by positivity
    have hpack : ∑ v : Fin n, (1 / D v) * (ρ' v) ^ d ≤ Cd := by
      have h1 := radialCone_weighted_cap_bound_full ha'_norm
        (fun v => (hρ'_bds v).1) (fun v => le_of_lt (hρ'_bds v).2)
        (w := fun v => 1 / D v) (fun v => le_of_lt (one_div_pos.mpr (hD_pos v)))
        zero_le_one (fun q₀ hq₀ => hply_S (fun v => 1 / D v) 1
          (fun v => le_of_lt (one_div_pos.mpr (hD_pos v)))
          (fun y => ballGraph_invDeg_ply_le_one hadj y) q₀ hq₀)
      simpa [Cd] using h1
    -- Undirected feasible dual pair `y v = (8 / (1 - ε²)) * (ρ' v)²`.
    have h1e_pos : 0 < 1 - ε ^ 2 := by linarith
    let y : Fin n → ℝ := fun v => (8 / (1 - ε ^ 2)) * (ρ' v) ^ 2
    have hy_feas : IsFeasibleDualPair Γ f y := by
      refine ⟨fun v => mul_nonneg (by positivity) (sq_nonneg _), fun u v huv => ?_⟩
      dsimp only [y]
      linarith [hedge u v huv]
    have hcost_le : embedCost G (vertexCostCapacities G w hw) f ≤
        (16 / (1 - ε ^ 2)) * ∑ v : Fin n, w v * (ρ' v) ^ 2 := by
      have h1 := embedCost_le_two_dualPair hbi.adj_of_arc hw hy_feas
      have h2 : 2 * ∑ v : Fin n, w v * y v =
          (16 / (1 - ε ^ 2)) * ∑ v : Fin n, w v * (ρ' v) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro v _; dsimp only [y]; ring
      linarith
    -- 2-term weighted AM-GM: `∑ w_v (ρ'_v)² ≤ Cd^{2/d} n^{1 - 2/d}`.
    have hsum_le : ∑ v : Fin n, w v * (ρ' v) ^ 2 ≤
        Cd ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
      have hden_pos : 0 < Cd ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) := by positivity
      have hpt : ∀ v : Fin n,
          w v * (ρ' v) ^ 2 / (Cd ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d)) ≤
            ((2 : ℝ) / d) * ((1 / D v) * (ρ' v) ^ d / Cd) +
            (1 - (2 : ℝ) / d) * (1 / (n : ℝ)) := by
        intro v
        have ha_nn : 0 ≤ (1 / D v) * (ρ' v) ^ d / Cd :=
          div_nonneg (mul_nonneg (le_of_lt (one_div_pos.mpr (hD_pos v)))
            (pow_nonneg (le_of_lt (hρ'_bds v).1) d)) (le_of_lt hCd_pos)
        have hb_nn : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
        have h2 := weighted_amgm_two hd2 ha_nn hb_nn
        have hlhs :
            ((1 / D v) * (ρ' v) ^ d / Cd) ^ ((2 : ℝ) / d) *
              ((1 : ℝ) / (n : ℝ)) ^ (1 - (2 : ℝ) / d) =
              w v * (ρ' v) ^ 2 / (Cd ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d)) := by
          rw [Real.div_rpow (mul_nonneg (le_of_lt (one_div_pos.mpr (hD_pos v)))
              (pow_nonneg (le_of_lt (hρ'_bds v).1) d)) (le_of_lt hCd_pos),
            Real.mul_rpow (le_of_lt (one_div_pos.mpr (hD_pos v)))
              (pow_nonneg (le_of_lt (hρ'_bds v).1) d),
            one_div, Real.inv_rpow (le_of_lt (hD_pos v)),
            ← Real.rpow_neg (le_of_lt (hD_pos v)),
            ← Real.rpow_natCast (ρ' v) d, ← Real.rpow_mul (le_of_lt (hρ'_bds v).1),
            mul_div_cancel₀ 2 (ne_of_gt hd_pos), Real.rpow_two,
            Real.div_rpow zero_le_one (le_of_lt hn_pos), Real.one_rpow]
          have hneg : -((2 : ℝ) / d) = -(2 : ℝ) / d := by ring
          rw [hneg]
          change (w v * (ρ' v) ^ 2 / Cd ^ ((2 : ℝ) / d)) * (1 / (n : ℝ) ^ (1 - (2 : ℝ) / d)) = _
          ring
        rwa [hlhs] at h2
      have hdiv_le1 :
          (∑ v : Fin n, w v * (ρ' v) ^ 2) /
            (Cd ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d)) ≤ 1 := by
        calc
          (∑ v : Fin n, w v * (ρ' v) ^ 2) /
              (Cd ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d))
              = ∑ v : Fin n, w v * (ρ' v) ^ 2 /
                  (Cd ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d)) := Finset.sum_div _ _ _
          _ ≤ ∑ v : Fin n, (((2 : ℝ) / d) * ((1 / D v) * (ρ' v) ^ d / Cd) +
                (1 - (2 : ℝ) / d) * (1 / (n : ℝ))) :=
                Finset.sum_le_sum (fun v _ => hpt v)
          _ = ((2 : ℝ) / d) * ((∑ v : Fin n, (1 / D v) * (ρ' v) ^ d) / Cd) +
                (1 - (2 : ℝ) / d) * ((n : ℝ) * (1 / (n : ℝ))) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
                  Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
          _ ≤ ((2 : ℝ) / d) * (Cd / Cd) + (1 - (2 : ℝ) / d) * 1 := by
                rw [mul_one_div_cancel (ne_of_gt hn_pos)]
                have hdiv := div_le_div_of_nonneg_right hpack (le_of_lt hCd_pos)
                have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 2 / d)
                linarith
          _ = 1 := by rw [div_self (ne_of_gt hCd_pos)]; ring
      exact (div_le_one hden_pos).mp hdiv_le1
    have hgam := gammaInfty_le_of_unit G π (vertexCostCapacities G w hw) hf_unit
    have hCd_le : Cd ^ ((2 : ℝ) / d) ≤ 32768 := cap_const_rpow_le hd2
    have hstep : gammaInfty G π (vertexCostCapacities G w hw) ≤ K / (1 - ε ^ 2) := by
      have h1 : ∑ v : Fin n, w v * (ρ' v) ^ 2 ≤ 32768 * (n : ℝ) ^ (1 - (2 : ℝ) / d) :=
        hsum_le.trans (mul_le_mul_of_nonneg_right hCd_le (Real.rpow_nonneg (le_of_lt hn_pos) _))
      calc
        gammaInfty G π (vertexCostCapacities G w hw)
            ≤ (16 / (1 - ε ^ 2)) * ∑ v : Fin n, w v * (ρ' v) ^ 2 := hgam.trans hcost_le
        _ ≤ (16 / (1 - ε ^ 2)) * (32768 * (n : ℝ) ^ (1 - (2 : ℝ) / d)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = K / (1 - ε ^ 2) := by dsimp only [K]; ring
    have hgap : K / (1 - ε ^ 2) ≤ K + η := by
      rw [div_le_iff₀ h1e_pos]
      have hε_bound : ε ^ 2 ≤ η / (2 * K + η) := by rw [hεsq_eq]; exact min_le_right _ _
      have h1 : ε ^ 2 * (2 * K + η) ≤ η := (le_div_iff₀ (by linarith)).mp hε_bound
      nlinarith
    exact hstep.trans hgap
  · -- Heavy center fiber `S₀ = {v | c v = q₀}` has `|S₀| > n / 2`; use `cutIndicator π {v₀}`.
    push Not at hfiber
    obtain ⟨q₀, hq₀⟩ := hfiber
    let S₀ : Finset (Fin n) := Finset.univ.filter (fun v => c v = q₀)
    have hS₀_card : (n : ℝ) / 2 < (S₀.card : ℝ) := by
      have hmeas : ∑ v ∈ S₀, π v = (S₀.card : ℝ) / (n : ℝ) := by
        calc
          ∑ v ∈ S₀, π v = ∑ _v ∈ S₀, (1 / (n : ℝ)) := Finset.sum_congr rfl (fun v _ => hπ v)
          _ = (S₀.card : ℝ) / (n : ℝ) := by simp [div_eq_mul_inv]
      rw [hmeas] at hq₀
      have h := (lt_div_iff₀ hn_pos).mp hq₀
      linarith
    have hS₀_ne : S₀.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; rw [hemp, Finset.card_empty] at hS₀_card; simp at hS₀_card; linarith
    obtain ⟨v₀, hv₀⟩ := hS₀_ne
    have hdeg_v₀ : (S₀.card : ℝ) ≤ (deg Γ v₀ : ℝ) + 1 := by
      have hsub : S₀.erase v₀ ⊆ Finset.univ.filter (fun u => Γ.Adj v₀ u) := by
        intro u hu
        rw [Finset.mem_erase] at hu
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ u, (hadj v₀ u).mpr ⟨hu.1.symm, ?_⟩⟩
        rw [(Finset.mem_filter.mp hv₀).2, (Finset.mem_filter.mp hu.2).2, dist_self]
        linarith [hr v₀, hr u]
      have h1 : (S₀.erase v₀).card ≤ deg Γ v₀ := Finset.card_le_card hsub
      have h2 := Finset.card_erase_add_one hv₀
      exact_mod_cast (by omega : S₀.card ≤ deg Γ v₀ + 1)
    have hp_pos : 0 < π.measure ({v₀} : Finset (Fin n)) :=
      π.measure_pos_of_nonempty (Finset.singleton_nonempty v₀)
    have hq_pos : 0 < π.measure (({v₀} : Finset (Fin n))ᶜ) := by
      have h1 : π.measure ({v₀} : Finset (Fin n)) = 1 / (n : ℝ) := by
        simp [ProbMeasure.measure, hπ v₀]
      have h2 := π.measure_compl ({v₀} : Finset (Fin n))
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hle : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
      linarith
    have hf0_unit : IsUnitEmbedding π (cutIndicator π {v₀}) := by
      refine ⟨isCentred_embed1D π _ (cutIndicator1D_centred π {v₀} hp_pos hq_pos), ?_⟩
      rw [cutIndicator, normSq_embed1D]
      exact cutIndicator1D_normSq π {v₀} hp_pos hq_pos
    let y : Fin n → ℝ := fun v => 2 * vecNormSq (cutIndicator π {v₀} v)
    have hy_feas : IsFeasibleDualPair Γ (cutIndicator π {v₀}) y := by
      refine ⟨fun v => mul_nonneg (by norm_num) (vecNormSq_nonneg _), fun u v _ => ?_⟩
      dsimp only [y]
      unfold sqDist vecNormSq
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      nlinarith [sq_nonneg (cutIndicator π {v₀} u j + cutIndicator π {v₀} v j)]
    have hcost := (gammaInfty_le_of_unit G π (vertexCostCapacities G w hw) hf0_unit).trans
      (embedCost_le_two_dualPair hbi.adj_of_arc hw hy_feas)
    have hp_eq : π.measure ({v₀} : Finset (Fin n)) = 1 / (n : ℝ) := by
      simp [ProbMeasure.measure, hπ v₀]
    have hq_eq : π.measure (({v₀} : Finset (Fin n))ᶜ) = ((n : ℝ) - 1) / (n : ℝ) := by
      rw [π.measure_compl, hp_eq]
      field_simp [ne_of_gt hn_pos]
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hv0_norm : vecNormSq (cutIndicator π {v₀} v₀) = (n : ℝ) - 1 := by
      rw [cutIndicator, vecNormSq_embed1D π.pos_n]
      simp only [cutIndicator1D, Finset.mem_singleton, ↓reduceIte, hp_eq, hq_eq]
      rw [Real.sq_sqrt (div_nonneg (by positivity) (by positivity))]
      field_simp [ne_of_gt hn_pos]
    have hother_norm : ∀ v : Fin n, v ≠ v₀ →
        vecNormSq (cutIndicator π {v₀} v) = 1 / ((n : ℝ) - 1) := by
      intro v hv
      rw [cutIndicator, vecNormSq_embed1D π.pos_n]
      simp only [cutIndicator1D, Finset.mem_singleton, hv, ↓reduceIte, neg_sq, hp_eq, hq_eq]
      rw [Real.sq_sqrt (div_nonneg (by positivity) (by positivity))]
      field_simp [ne_of_gt hn_pos, ne_of_gt hnm1_pos]
    have hw_le1 : ∀ v : Fin n, w v ≤ 1 := by
      intro v
      dsimp only [w]
      have hge1 : (1 : ℝ) ≤ (deg Γ v : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (deg Γ v)]
      have hexp : -(2 : ℝ) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hd_pos)
      calc
        ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d) ≤ ((deg Γ v : ℝ) + 1) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hge1 hexp
        _ = 1 := Real.rpow_zero _
    have hw_v0_le : w v₀ ≤ 2 * (n : ℝ) ^ (-(2 : ℝ) / d) := by
      dsimp only [w]
      have hge : (n : ℝ) / 2 ≤ (deg Γ v₀ : ℝ) + 1 := by linarith
      have hexp : -(2 : ℝ) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hd_pos)
      have h1 : ((deg Γ v₀ : ℝ) + 1) ^ (-(2 : ℝ) / d) ≤ ((n : ℝ) / 2) ^ (-(2 : ℝ) / d) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hge hexp
      have h2 :
          ((n : ℝ) / 2) ^ (-(2 : ℝ) / d) = (2 : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (-(2 : ℝ) / d) := by
        rw [Real.div_rpow (le_of_lt hn_pos) (by norm_num)]
        have hneg : -(2 : ℝ) / d = -((2 : ℝ) / d) := by ring
        rw [hneg, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
      have h2d_le1 : (2 : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd2)
      have h3 : (2 : ℝ) ^ ((2 : ℝ) / d) ≤ 2 := by
        calc
          (2 : ℝ) ^ ((2 : ℝ) / d) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h2d_le1
          _ = 2 := Real.rpow_one 2
      have h4 : (2 : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (-(2 : ℝ) / d) ≤
          2 * (n : ℝ) ^ (-(2 : ℝ) / d) :=
        mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (le_of_lt hn_pos) _)
      exact h1.trans (h2.trans_le h4)
    have hsum_wy : ∑ v : Fin n, w v * y v ≤ 4 * (n : ℝ) ^ (1 - (2 : ℝ) / d) + 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
      have hterm0 : w v₀ * y v₀ ≤ 4 * (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
        dsimp only [y]
        rw [hv0_norm]
        have h1 : w v₀ * (2 * ((n : ℝ) - 1)) ≤ 2 * (n : ℝ) ^ (-(2 : ℝ) / d) * (2 * (n : ℝ)) := by
          have ha := mul_le_mul_of_nonneg_right hw_v0_le (by linarith : 0 ≤ 2 * ((n : ℝ) - 1))
          have hb := mul_le_mul_of_nonneg_left (show 2 * ((n : ℝ) - 1) ≤ 2 * (n : ℝ) by linarith)
            (by positivity : 0 ≤ 2 * (n : ℝ) ^ (-(2 : ℝ) / d))
          exact ha.trans hb
        have hrpow : (n : ℝ) ^ (-(2 : ℝ) / d) * (n : ℝ) = (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
          conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]
          congr 1; ring
        linarith [show 2 * (n : ℝ) ^ (-(2 : ℝ) / d) * (2 * (n : ℝ)) =
          4 * ((n : ℝ) ^ (-(2 : ℝ) / d) * (n : ℝ)) by ring, hrpow]
      have hrest : ∑ v ∈ Finset.univ.erase v₀, w v * y v ≤ 2 := by
        calc
          ∑ v ∈ Finset.univ.erase v₀, w v * y v
              ≤ ∑ _v ∈ Finset.univ.erase v₀, (2 / ((n : ℝ) - 1)) := by
                apply Finset.sum_le_sum
                intro v hv
                dsimp only [y]
                rw [hother_norm v (Finset.ne_of_mem_erase hv)]
                have := mul_le_mul_of_nonneg_right (hw_le1 v)
                  (by positivity : 0 ≤ 2 * (1 / ((n : ℝ) - 1)))
                linarith [show 1 * (2 * (1 / ((n : ℝ) - 1))) = 2 / ((n : ℝ) - 1) by ring]
          _ = ((Finset.univ.erase v₀).card : ℝ) * (2 / ((n : ℝ) - 1)) := by simp
          _ = ((n : ℝ) - 1) * (2 / ((n : ℝ) - 1)) := by
                have hcard : (Finset.univ.erase v₀).card = n - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ,
                    Fintype.card_fin]
                rw [hcard, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          _ = 2 := mul_div_cancel₀ 2 (ne_of_gt hnm1_pos)
      linarith
    have hn_rpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      exact Real.one_le_rpow hn1 h1m2d_nn
    linarith

/-! ## Word-RAM Separator Corollaries for `DirectedCutInput.accepts` & `TDirectedSpectralCut` -/

private theorem two_rpow_two_div_le_two {d : ℕ} (hd : 2 ≤ d) :
    (2 : ℝ) ^ ((2 : ℝ) / d) ≤ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h2d_le1 : (2 : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd)
  calc
    (2 : ℝ) ^ ((2 : ℝ) / d) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h2d_le1
    _ = 2 := Real.rpow_one 2

private theorem sqrt_rpow_two_div {a : ℝ} (ha : 0 ≤ a) {d : ℕ} :
    Real.sqrt (a ^ ((2 : ℝ) / d)) = a ^ ((1 : ℝ) / d) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha]
  congr 1; ring

/-- **`p`-ply ball graph separator guarantee for `DirectedCutInput.accepts` (`2 ≤ d`)**:
under uniform measure, vertex capacities, and `κ = 5/3`, yields a constant-fraction
balanced vertex cut with directed vertex expansion
`≤ 2048 · cutExpansionConst · √(2 + ln(1 + 2 p) + d ln 3) · (p / n)^{1/d}`
`+ cutExpansionConst · δ`. -/
theorem accepts_plyBallGraph_separator (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    {d p : ℕ} (hd2 : 2 ≤ d)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hply : IsPlyBallGraph d p Γ)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        2048 * cutExpansionConst *
          Real.sqrt (2 + Real.log (1 + 2 * (p : ℝ)) + (d : ℝ) * Real.log 3) *
          ((p : ℝ) / (x.1.n : ℝ)) ^ ((1 : ℝ) / d) +
          cutExpansionConst * x.1.δ := by
  dsimp only
  set G := x.1.toDigraph
  set π := x.1.toMeasure x.2
  set S : Finset (Fin x.1.n) := Output.cutSet y
  have hn2 : 2 ≤ x.1.n := x.2.n_ge_two
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by exact_mod_cast (by omega : 0 < x.1.n)
  have hpi_half : ∀ v : Fin x.1.n, π v ≤ 1 / 2 := fun v => by
    rw [hπ v]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn2)
  have hhered : ∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * π (ι i)) →
      lambda2Star (Γ.comap ι) μ ≤ 524288 * ((p : ℝ) / (x.1.n : ℝ)) ^ ((2 : ℝ) / d) := by
    intro k ι μ hμ
    have hM : ∀ i : Fin k, μ i ≤ 2 / (x.1.n : ℝ) := by
      intro i; have hi := hμ i; rw [hπ (ι i)] at hi
      linarith [show (2 : ℝ) * (1 / (x.1.n : ℝ)) = 2 / (x.1.n : ℝ) by ring]
    have h1 := plyBallGraph_lambda2Star_le hd2 (hply.comap ι) μ hM
    have h2 : ((p : ℝ) * (2 / (x.1.n : ℝ))) ^ ((2 : ℝ) / d) ≤
        2 * ((p : ℝ) / (x.1.n : ℝ)) ^ ((2 : ℝ) / d) := by
      rw [show (p : ℝ) * (2 / (x.1.n : ℝ)) = 2 * ((p : ℝ) / (x.1.n : ℝ)) by ring,
        Real.mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_right (two_rpow_two_div_le_two hd2)
        (Real.rpow_nonneg (by positivity) _)
    linarith
  obtain ⟨hbal, hexp⟩ := DirectedCutInput.accepts_undirected_of_hereditary_lambda2Star
    x y hacc hbi hc hpi_half hk hκ (by positivity) hhered
  have hXi_le : ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤
      2 + Real.log (1 + 2 * (p : ℝ)) + (d : ℝ) * Real.log 3 := by
    rw [shadowGraph_vertexCapacities_bidirected hbi π]
    exact plyBallGraph_ballEntropy_le hn2 hπ hply
  set B : ℝ := 2 + Real.log (1 + 2 * (p : ℝ)) + (d : ℝ) * Real.log 3
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    have h1 : 0 ≤ Real.log (1 + 2 * (p : ℝ)) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) p])
    have h2 : 0 ≤ (d : ℝ) * Real.log 3 :=
      mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num))
    linarith
  have hsqrt :
      Real.sqrt (524288 * ((p : ℝ) / (x.1.n : ℝ)) ^ ((2 : ℝ) / d) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) ≤
        1024 * Real.sqrt B * ((p : ℝ) / (x.1.n : ℝ)) ^ ((1 : ℝ) / d) := by
    have hprod :
        524288 * ((p : ℝ) / (x.1.n : ℝ)) ^ ((2 : ℝ) / d) *
            ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤
          1048576 * B * ((p : ℝ) / (x.1.n : ℝ)) ^ ((2 : ℝ) / d) := by
      have h1 := mul_le_mul_of_nonneg_left hXi_le (by positivity :
        0 ≤ 524288 * ((p : ℝ) / (x.1.n : ℝ)) ^ ((2 : ℝ) / d))
      have hnn : 0 ≤ B * ((p : ℝ) / (x.1.n : ℝ)) ^ ((2 : ℝ) / d) :=
        mul_nonneg hB_nn (Real.rpow_nonneg (by positivity) _)
      linarith
    calc
      Real.sqrt (524288 * ((p : ℝ) / (x.1.n : ℝ)) ^ ((2 : ℝ) / d) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π)))
          ≤ Real.sqrt (1048576 * B * ((p : ℝ) / (x.1.n : ℝ)) ^ ((2 : ℝ) / d)) :=
            Real.sqrt_le_sqrt hprod
      _ = Real.sqrt (1048576 * B) * Real.sqrt (((p : ℝ) / (x.1.n : ℝ)) ^ ((2 : ℝ) / d)) :=
            Real.sqrt_mul (by positivity) _
      _ = 1024 * Real.sqrt B * ((p : ℝ) / (x.1.n : ℝ)) ^ ((1 : ℝ) / d) := by
            rw [Real.sqrt_mul (by norm_num),
              show Real.sqrt 1048576 = 1024 by
                rw [show (1048576 : ℝ) = 1024 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
              sqrt_rpow_two_div (by positivity)]
  have hc_nn : 0 ≤ cutExpansionConst := by norm_num [cutExpansionConst]
  refine ⟨hbal, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hsqrt (by linarith : 0 ≤ 2 * cutExpansionConst)
  linarith

/-- **Kissing sphere graph separator guarantee for `DirectedCutInput.accepts` (`2 ≤ d`)**:
yields a constant-fraction balanced vertex cut with directed vertex expansion
`≤ 2048 · cutExpansionConst · √(4 + d ln 3) / n^{1/d} + cutExpansionConst · δ`. -/
theorem accepts_kissingSphereGraph_separator (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    {d : ℕ} (hd2 : 2 ≤ d)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hkiss : IsKissingSphereGraph d Γ)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        2048 * cutExpansionConst * Real.sqrt (4 + (d : ℝ) * Real.log 3) /
          (x.1.n : ℝ) ^ ((1 : ℝ) / d) +
          cutExpansionConst * x.1.δ := by
  dsimp only
  obtain ⟨hbal, hexp⟩ := accepts_plyBallGraph_separator x y hacc hd2 hbi hkiss hπ hc hk hκ
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by
    have := x.2.n_ge_two; exact_mod_cast (by omega : 0 < x.1.n)
  have hlog3 : Real.log (1 + 2 * ((1 : ℕ) : ℝ)) ≤ 2 := by
    have heq : (1 + 2 * ((1 : ℕ) : ℝ)) = 3 := by norm_num
    rw [heq]
    have hlt : (3 : ℝ) ≤ Real.exp 2 := by
      have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have hlog := Real.log_le_log (by norm_num) hlt
    rwa [Real.log_exp] at hlog
  have hsqrt_le :
      Real.sqrt (2 + Real.log (1 + 2 * ((1 : ℕ) : ℝ)) + (d : ℝ) * Real.log 3) ≤
        Real.sqrt (4 + (d : ℝ) * Real.log 3) :=
    Real.sqrt_le_sqrt (by linarith)
  have hrpow_eq : (((1 : ℕ) : ℝ) / (x.1.n : ℝ)) ^ ((1 : ℝ) / d) =
      1 / (x.1.n : ℝ) ^ ((1 : ℝ) / d) := by
    rw [Nat.cast_one, Real.div_rpow zero_le_one (le_of_lt hn_pos), Real.one_rpow]
  rw [hrpow_eq] at hexp
  have hc_nn : 0 ≤ cutExpansionConst := by norm_num [cutExpansionConst]
  have hfac_nn : 0 ≤ 2048 * cutExpansionConst * (1 / (x.1.n : ℝ) ^ ((1 : ℝ) / d)) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hsqrt_le hfac_nn
  refine ⟨hbal, ?_⟩
  linarith [show 2048 * cutExpansionConst *
      Real.sqrt (2 + Real.log (1 + 2 * ((1 : ℕ) : ℝ)) + (d : ℝ) * Real.log 3) *
      (1 / (x.1.n : ℝ) ^ ((1 : ℝ) / d)) =
      Real.sqrt (2 + Real.log (1 + 2 * ((1 : ℕ) : ℝ)) + (d : ℝ) * Real.log 3) *
      (2048 * cutExpansionConst * (1 / (x.1.n : ℝ) ^ ((1 : ℝ) / d))) by ring,
    show Real.sqrt (4 + (d : ℝ) * Real.log 3) *
      (2048 * cutExpansionConst * (1 / (x.1.n : ℝ) ^ ((1 : ℝ) / d))) =
      2048 * cutExpansionConst * Real.sqrt (4 + (d : ℝ) * Real.log 3) /
      (x.1.n : ℝ) ^ ((1 : ℝ) / d) by ring]

/-- **General ball-intersection graph separator guarantee for `DirectedCutInput.accepts`
(`4 ≤ d`, NO ply bound, ZERO `d`-dependence in the leading constant!)**:
for a bidirected ball graph `Γ` in `ℝ^d` with `∑ deg ≤ 2 m_undir`, yields a constant-fraction
balanced vertex cut with directed vertex expansion
`≤ 2048 · cutExpansionConst · √(2 + ln(1 + 2 m_undir / n)) · ((2 m_undir + n) / n²)^{1/d} +
cutExpansionConst · δ`. -/
theorem accepts_ballGraph_separator (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    {d : ℕ} (hd4 : 4 ≤ d)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hball : IsBallGraph d Γ)
    {m_undir : ℝ} (hm_nn : 0 ≤ m_undir)
    (hedge : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        2048 * cutExpansionConst *
          Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) *
          ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) +
          cutExpansionConst * x.1.δ := by
  dsimp only
  set G := x.1.toDigraph
  set π := x.1.toMeasure x.2
  set S : Finset (Fin x.1.n) := Output.cutSet y
  have hn2 : 2 ≤ x.1.n := x.2.n_ge_two
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by exact_mod_cast (by omega : 0 < x.1.n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hpi_half : ∀ v : Fin x.1.n, π v ≤ 1 / 2 := fun v => by
    rw [hπ v]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn2)
  have hhered : ∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * π (ι i)) →
      lambda2Star (Γ.comap ι) μ ≤
        524288 * ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d) := by
    intro k ι μ hμ
    have hM : ∀ i : Fin k, μ i ≤ 2 / (x.1.n : ℝ) := by
      intro i; have hi := hμ i; rw [hπ (ι i)] at hi
      linarith [show (2 : ℝ) * (1 / (x.1.n : ℝ)) = 2 / (x.1.n : ℝ) by ring]
    have hdeg_le : ∀ i : Fin k, deg (Γ.comap ι) i ≤ deg Γ (ι i) := by
      classical
      intro i
      unfold deg
      refine Finset.card_le_card_of_injOn ι ?_ (fun a _ b _ hab => ι.injective hab)
      intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    have hsum_deg_sub : ∑ i : Fin k, (deg Γ (ι i) : ℝ) ≤ ∑ v : Fin x.1.n, (deg Γ v : ℝ) := by
      have himg : ∑ i : Fin k, (deg Γ (ι i) : ℝ) =
          ∑ v ∈ Finset.univ.image ι, (deg Γ v : ℝ) := by
        rw [Finset.sum_image (fun a _ b _ hab => ι.injective hab)]
      rw [himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun v _ _ => Nat.cast_nonneg _)
    have hA_le : ∑ i : Fin k, μ i * ((deg (Γ.comap ι) i : ℝ) + 1) ≤
        2 * (2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) := by
      calc
        ∑ i : Fin k, μ i * ((deg (Γ.comap ι) i : ℝ) + 1)
            = (∑ i : Fin k, μ i * (deg (Γ.comap ι) i : ℝ)) + ∑ i : Fin k, μ i := by
              simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
        _ ≤ (∑ i : Fin k, (2 / (x.1.n : ℝ)) * (deg Γ (ι i) : ℝ)) + 1 := by
              rw [μ.sum_eq_one]
              have h1 : ∑ i : Fin k, μ i * (deg (Γ.comap ι) i : ℝ) ≤
                  ∑ i : Fin k, (2 / (x.1.n : ℝ)) * (deg Γ (ι i) : ℝ) := by
                apply Finset.sum_le_sum
                intro i _
                exact mul_le_mul (hM i) (by exact_mod_cast hdeg_le i)
                  (Nat.cast_nonneg _) (by positivity)
              linarith
        _ = (2 / (x.1.n : ℝ)) * (∑ i : Fin k, (deg Γ (ι i) : ℝ)) + 1 := by
              rw [← Finset.mul_sum]
        _ ≤ (2 / (x.1.n : ℝ)) * (2 * m_undir) + 1 := by
              have h1 := mul_le_mul_of_nonneg_left (hsum_deg_sub.trans hedge)
                (by positivity : 0 ≤ 2 / (x.1.n : ℝ))
              linarith
        _ ≤ 2 * (2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) := by
              have hrew : (2 / (x.1.n : ℝ)) * (2 * m_undir) + 1 =
                  (4 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) := by
                field_simp [ne_of_gt hn_pos]; ring
              rw [hrew]
              apply div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
    have hMA_le :
        (2 / (x.1.n : ℝ)) * (∑ i : Fin k, μ i * ((deg (Γ.comap ι) i : ℝ) + 1)) ≤
          4 * ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hA_le (by positivity : 0 ≤ 2 / (x.1.n : ℝ))
      linarith [show (2 / (x.1.n : ℝ)) * (2 * (2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ)) =
        4 * ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) by ring]
    have h4pow : (4 : ℝ) ^ ((2 : ℝ) / d) ≤ 2 := by
      have h2d_le_half : (2 : ℝ) / d ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hd_pos (by norm_num)]
        have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
        linarith
      calc
        (4 : ℝ) ^ ((2 : ℝ) / d) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h2d_le_half
        _ = 2 := by
              rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h1 := ballGraph_lambda2Star_le hd4 (hball.comap ι) μ hM
    have h2 :
        ((2 / (x.1.n : ℝ)) * (∑ i : Fin k, μ i * ((deg (Γ.comap ι) i : ℝ) + 1))) ^ ((2 : ℝ) / d) ≤
          2 * ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d) := by
      calc
        ((2 / (x.1.n : ℝ)) * (∑ i : Fin k, μ i * ((deg (Γ.comap ι) i : ℝ) + 1))) ^ ((2 : ℝ) / d)
            ≤ (4 * ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2)) ^ ((2 : ℝ) / d) :=
              Real.rpow_le_rpow (mul_nonneg (by positivity)
                (Finset.sum_nonneg (fun i _ => mul_nonneg (le_of_lt (μ.pos i)) (by positivity))))
                hMA_le (by positivity)
        _ = (4 : ℝ) ^ ((2 : ℝ) / d) *
              ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d) :=
              Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d) :=
              mul_le_mul_of_nonneg_right h4pow (Real.rpow_nonneg (by positivity) _)
    linarith
  obtain ⟨hbal, hexp⟩ := DirectedCutInput.accepts_undirected_of_hereditary_lambda2Star
    x y hacc hbi hc hpi_half hk hκ (by positivity) hhered
  have hXi_le : ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤
      2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ)) := by
    rw [shadowGraph_vertexCapacities_bidirected hbi π]
    have hedge' : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * (m_undir / (x.1.n : ℝ)) * (x.1.n : ℝ) := by
      have heq : 2 * (m_undir / (x.1.n : ℝ)) * (x.1.n : ℝ) = 2 * m_undir := by
        field_simp [ne_of_gt hn_pos]
      linarith
    have h1 := ballEntropyProfile_uniform_le_two_add_log hn2 hπ Γ (by positivity) hedge'
    have harg : 1 + 2 * (m_undir / (x.1.n : ℝ)) = 1 + 2 * m_undir / (x.1.n : ℝ) := by ring
    rwa [harg] at h1
  set B : ℝ := 2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    have h1 : 0 ≤ Real.log (1 + 2 * m_undir / (x.1.n : ℝ)) :=
      Real.log_nonneg (by
        have hnn : 0 ≤ 2 * m_undir / (x.1.n : ℝ) := by positivity
        linarith)
    linarith
  have hsqrt :
      Real.sqrt (524288 * ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) ≤
        1024 * Real.sqrt B * ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) := by
    have hprod :
        524288 * ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d) *
            ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤
          1048576 * B * ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d) := by
      have h1 := mul_le_mul_of_nonneg_left hXi_le (by positivity :
        0 ≤ 524288 * ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d))
      have hnn : 0 ≤ B * ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d) :=
        mul_nonneg hB_nn (Real.rpow_nonneg (by positivity) _)
      linarith
    calc
      Real.sqrt (524288 * ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π)))
          ≤ Real.sqrt (1048576 * B *
              ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d)) :=
            Real.sqrt_le_sqrt hprod
      _ = Real.sqrt (1048576 * B) *
            Real.sqrt (((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d)) :=
            Real.sqrt_mul (by positivity) _
      _ = 1024 * Real.sqrt B *
            ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) := by
            rw [Real.sqrt_mul (by norm_num),
              show Real.sqrt 1048576 = 1024 by
                rw [show (1048576 : ℝ) = 1024 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
              sqrt_rpow_two_div (by positivity)]
  have hc_nn : 0 ≤ cutExpansionConst := by norm_num [cutExpansionConst]
  refine ⟨hbal, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hsqrt (by linarith : 0 ≤ 2 * cutExpansionConst)
  linarith

/-! ## Word-RAM Lifts for `TDirectedSpectralCut` -/

/-- Word-RAM `p`-ply ball graph separator corollary for `TDirectedSpectralCut`. -/
theorem tDirectedSpectralCut_plyBallGraph_separator (a : ℕ) (h : TDirectedSpectralCut a) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {d p : ℕ}, 2 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ → IsPlyBallGraph d p Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        3 / (5 * cutBalanceConst) ≤
            min ((x.1.toMeasure x.2).measure (Output.cutSet y))
              ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
          directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
            2048 * cutExpansionConst *
              Real.sqrt (2 + Real.log (1 + 2 * (p : ℝ)) + (d : ℝ) * Real.log 3) *
              ((p : ℝ) / (x.1.n : ℝ)) ^ ((1 : ℝ) / d) +
              cutExpansionConst * x.1.δ) a :=
  h.mono (fun x y hacc => ⟨hacc, fun {_d _p} hd2 {_Γ} hbi hply hπ hc hk hκ =>
    accepts_plyBallGraph_separator x y hacc hd2 hbi hply hπ hc hk hκ⟩)

/-- Word-RAM kissing sphere graph separator corollary for `TDirectedSpectralCut`. -/
theorem tDirectedSpectralCut_kissingSphereGraph_separator (a : ℕ) (h : TDirectedSpectralCut a) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {d : ℕ}, 2 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ → IsKissingSphereGraph d Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        3 / (5 * cutBalanceConst) ≤
            min ((x.1.toMeasure x.2).measure (Output.cutSet y))
              ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
          directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
            2048 * cutExpansionConst * Real.sqrt (4 + (d : ℝ) * Real.log 3) /
              (x.1.n : ℝ) ^ ((1 : ℝ) / d) +
              cutExpansionConst * x.1.δ) a :=
  h.mono (fun x y hacc => ⟨hacc, fun {_d} hd2 {_Γ} hbi hkiss hπ hc hk hκ =>
    accepts_kissingSphereGraph_separator x y hacc hd2 hbi hkiss hπ hc hk hκ⟩)

/-- Word-RAM general ball-intersection graph separator corollary for `TDirectedSpectralCut`
(`4 ≤ d`, no ply bound, zero `d`-dependence in the leading constant). -/
theorem tDirectedSpectralCut_ballGraph_separator (a : ℕ) (h : TDirectedSpectralCut a) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {d : ℕ}, 4 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ → IsBallGraph d Γ →
        ∀ {m_undir : ℝ}, 0 ≤ m_undir →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
          (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
          x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
          x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              2048 * cutExpansionConst *
                Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) *
                ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) +
                cutExpansionConst * x.1.δ) a :=
  h.mono (fun x y hacc => ⟨hacc, fun {_d} hd4 {_Γ} hbi hball {_m} hm hedge hπ hc hk hκ =>
    accepts_ballGraph_separator x y hacc hd4 hbi hball hm hedge hπ hc hk hκ⟩)

end Formalgo.Algorithms.DirectedSpectralCuts.Math
