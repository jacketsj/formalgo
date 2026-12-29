import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MobiusCentering
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.BallGraphs
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.SpecialClasses
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.Transfer

set_option linter.all false

/-!
# Mixed Ball–Sphere Graphs: Nesting Poset, Mirsky Fractional Ply, and Spectral Cuts

This module establishes self-contained, dimension-independent spectral and balanced-separator
theorems for **mixed ball–sphere graphs** and **sphere graphs** in `ℝ^d`:

1. **Definitions & hereditary closure:**
   `mixedObj`, `IsMixedBallSphereGraph`, `IsSphereGraph`, inclusions
   `IsSphereGraph.isMixedBallSphereGraph` and `IsBallGraph.isMixedBallSphereGraph`, and
   hereditary closure under induced subgraphs (`.comap`).
2. **Strict nesting poset & Mirsky fractional ply:**
   `NestLT`, `HasNestingHeight`, the algebraic antichain-clique lemma (`mixedObj_inter_of_incomp`),
   Mirsky's chain-height coloring (`mirsky_coloring_of_chain_bound`), and fractional ply
   `mirsky_fractionalPly_mixed` (`∑_{q ∈ B(c_v, r_v)} 1 / (deg_Γ(v) + 1) ≤ L`).
3. **Spectral & balanced-separator bounds (ZERO hidden `d`-dependent constants!):**
   - `mixedBallSphere_nested_gamma_balanced_le` (all `2 ≤ d`, `4 ≤ n`):
     `γ_{5/3}(G, π, (deg + 1)^{-2/d}) ≤ 1048576 · L^{2/d} · n^{1 - 2/d}`.
   - `ballGraph_gamma_balanced_degWeighted_le` (`L = 1` specialization for general ball graphs):
     `γ_{5/3}(G, π, (deg + 1)^{-2/d}) ≤ 1048576 · n^{1 - 2/d}`.
   - `mixedBallSphere_nested_lambda2Star_le` (`4 ≤ d`, any `μ` with `μ v ≤ M`):
     `λ₂*(Γ, μ) ≤ 262144 · L^{2/d} · (M · ∑_v μ(v)(deg_Γ(v) + 1))^{2/d}`.
   - `accepts_mixedBallSphere_nested_separator` and
     `tDirectedSpectralCut_mixedBallSphere_nested_separator`: direct word-RAM balanced vertex
     separator guarantees for `tDirectedSpectralCut` with explicit constants.
4. **Jordan sphere separation & geometric-growth sequence lemma:**
   - `sphere_closedNbhd_separates` (`2 ≤ d`): removing a sphere vertex `v` and its neighbors
     disconnects its strictly nested interior `NestLT · v` from the exterior.
   - `seq_geometric_growth_min`: any sequence `a_i ≥ 1` with `∑ a_i ≤ M` admits an index `i₀`
     with `a_{i₀} ≤ ((2 ln M + 2) / r) · ∑_{j ≤ i₀} a_j`.
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

open scoped BigOperators RealInnerProductSpace
open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Word

/-! ### Part 1: Definitions & Hereditary Closure -/

/-- A geometric object in `ℝ^d`: a closed Euclidean ball when `isBall = true`, or a Euclidean
sphere when `isBall = false`. -/
def mixedObj {d : ℕ} (isBall : Bool) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  if isBall then Metric.closedBall c r else Metric.sphere c r

lemma mixedObj_subset_closedBall {d : ℕ} (isBall : Bool)
    (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    mixedObj isBall c r ⊆ Metric.closedBall c r := by
  cases isBall with
  | true => exact subset_rfl
  | false => exact Metric.sphere_subset_closedBall

/-- A simple graph `Γ` on `Fin n` is a **mixed ball–sphere graph** in `ℝ^d` (`1 ≤ d`) if each
vertex `v` is represented by either a closed ball or a sphere of radius `r v > 0` centered at
`c v`, and two distinct vertices are adjacent iff their objects intersect. -/
def IsMixedBallSphereGraph {n : ℕ} (d : ℕ) (Γ : SimpleGraph (Fin n)) : Prop :=
  1 ≤ d ∧
    ∃ (isBall : Fin n → Bool) (c : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ),
      (∀ v, 0 < r v) ∧
      (∀ u v, Γ.Adj u v ↔
        u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)

/-- A simple graph `Γ` on `Fin n` is a **sphere graph** in `ℝ^d` (`1 ≤ d`) if each vertex `v` is
represented by a Euclidean sphere `∂B(c v, r v)` (`r v > 0`) and two distinct vertices are
adjacent iff their spheres intersect. -/
def IsSphereGraph {n : ℕ} (d : ℕ) (Γ : SimpleGraph (Fin n)) : Prop :=
  1 ≤ d ∧
    ∃ (c : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ),
      (∀ v, 0 < r v) ∧
      (∀ u v, Γ.Adj u v ↔
        u ≠ v ∧ (Metric.sphere (c u) (r u) ∩ Metric.sphere (c v) (r v)).Nonempty)

/-- Every sphere graph is a mixed ball–sphere graph (with `isBall = fun _ => false`). -/
theorem IsSphereGraph.isMixedBallSphereGraph {n d : ℕ} {Γ : SimpleGraph (Fin n)}
    (h : IsSphereGraph d Γ) : IsMixedBallSphereGraph d Γ := by
  obtain ⟨hd, c, r, hr, hadj⟩ := h
  exact ⟨hd, fun _ => false, c, r, hr, fun u v => by simpa [mixedObj] using hadj u v⟩

/-- Two closed Euclidean balls intersect iff the distance between their centers is at most the sum
of their radii. -/
private lemma closedBall_inter_closedBall_nonempty_iff {d : ℕ}
    {cu cv : EuclideanSpace ℝ (Fin d)} {ru rv : ℝ} (hru : 0 < ru) (hrv : 0 < rv) :
    (Metric.closedBall cu ru ∩ Metric.closedBall cv rv).Nonempty ↔ dist cu cv ≤ ru + rv := by
  constructor
  · rintro ⟨z, hzu, hzv⟩
    rw [Metric.mem_closedBall] at hzu hzv
    calc
      dist cu cv ≤ dist cu z + dist z cv := dist_triangle cu z cv
      _ = dist z cu + dist z cv := by rw [dist_comm cu z]
      _ ≤ ru + rv := add_le_add hzu hzv
  · intro hdist
    have hsum_pos : 0 < ru + rv := by linarith
    let t : ℝ := ru / (ru + rv)
    let z : EuclideanSpace ℝ (Fin d) := (1 - t) • cu + t • cv
    have ht_nn : 0 ≤ t := div_nonneg (le_of_lt hru) (le_of_lt hsum_pos)
    have h1mt_nn : 0 ≤ 1 - t := by
      have ht_le : t ≤ 1 := (div_le_one hsum_pos).mpr (by linarith)
      linarith
    have hzu : dist z cu ≤ ru := by
      rw [dist_eq_norm]
      have hsub : z - cu = t • (cv - cu) := by dsimp only [z]; module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nn, ← dist_eq_norm, dist_comm]
      have h1 : t * dist cu cv ≤ t * (ru + rv) := mul_le_mul_of_nonneg_left hdist ht_nn
      have h2 : t * (ru + rv) = ru := div_mul_cancel₀ ru (ne_of_gt hsum_pos)
      linarith
    have hzv : dist z cv ≤ rv := by
      rw [dist_eq_norm]
      have hsub : z - cv = (1 - t) • (cu - cv) := by dsimp only [z]; module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1mt_nn, ← dist_eq_norm]
      have h1 : (1 - t) * dist cu cv ≤ (1 - t) * (ru + rv) :=
        mul_le_mul_of_nonneg_left hdist h1mt_nn
      have h2 : (1 - t) * (ru + rv) = rv := by
        dsimp only [t]
        field_simp [ne_of_gt hsum_pos]
        ring
      linarith
    exact ⟨z, Metric.mem_closedBall.mpr hzu, Metric.mem_closedBall.mpr hzv⟩

/-- Every ball graph is a mixed ball–sphere graph (with `isBall = fun _ => true`). -/
theorem IsBallGraph.isMixedBallSphereGraph {n d : ℕ} {Γ : SimpleGraph (Fin n)}
    (h : IsBallGraph d Γ) : IsMixedBallSphereGraph d Γ := by
  obtain ⟨hd, c, r, hr, hadj⟩ := h
  refine ⟨hd, fun _ => true, c, r, hr, fun u v => ?_⟩
  rw [hadj u v]
  simp only [mixedObj, ↓reduceIte]
  exact and_congr_right fun _ => (closedBall_inter_closedBall_nonempty_iff (hr u) (hr v)).symm

/-- Mixed ball–sphere graphs are hereditary under induced subgraphs. -/
theorem IsMixedBallSphereGraph.comap {n k d : ℕ} {Γ : SimpleGraph (Fin n)}
    (h : IsMixedBallSphereGraph d Γ) (ι : Fin k ↪ Fin n) :
    IsMixedBallSphereGraph d (Γ.comap ι) := by
  obtain ⟨hd, isBall, c, r, hr, hadj⟩ := h
  refine ⟨hd, fun i => isBall (ι i), fun i => c (ι i), fun i => r (ι i),
    fun i => hr (ι i), fun i j => ?_⟩
  change Γ.Adj (ι i) (ι j) ↔ _
  rw [hadj (ι i) (ι j), ι.injective.ne_iff]

/-- Sphere graphs are hereditary under induced subgraphs. -/
theorem IsSphereGraph.comap {n k d : ℕ} {Γ : SimpleGraph (Fin n)}
    (h : IsSphereGraph d Γ) (ι : Fin k ↪ Fin n) :
    IsSphereGraph d (Γ.comap ι) := by
  obtain ⟨hd, c, r, hr, hadj⟩ := h
  refine ⟨hd, fun i => c (ι i), fun i => r (ι i), fun i => hr (ι i), fun i j => ?_⟩
  change Γ.Adj (ι i) (ι j) ↔ _
  rw [hadj (ι i) (ι j), ι.injective.ne_iff]

/-! ### Part 2: Strict Nesting Poset, Algebraic Intersection Lemmas, and Mirsky Fractional Ply -/

/-- Strict nesting relation on a mixed ball–sphere realization: `u` is strictly nested inside `v`
if `v` is a sphere (`isBall v = false`) and the closed ball of `u` is contained in the open ball
of `v`. -/
def NestLT {n d : ℕ} (isBall : Fin n → Bool) (c : Fin n → EuclideanSpace ℝ (Fin d))
    (r : Fin n → ℝ) (u v : Fin n) : Prop :=
  isBall v = false ∧ Metric.closedBall (c u) (r u) ⊆ Metric.ball (c v) (r v)

/-- A mixed ball–sphere realization has **nesting height at most `L`** if every strictly ascending
`NestLT`-chain has at most `L` elements. -/
def HasNestingHeight {n d : ℕ} (isBall : Fin n → Bool) (c : Fin n → EuclideanSpace ℝ (Fin d))
    (r : Fin n → ℝ) (L : ℕ) : Prop :=
  ∀ (k : ℕ) (f : Fin k → Fin n),
    (∀ i j : Fin k, i < j → NestLT isBall c r (f i) (f j)) → k ≤ L

/-- Nesting height is hereditary under vertex embeddings `ι : Fin k ↪ Fin n`. -/
theorem HasNestingHeight.comap {n k d L : ℕ} {isBall : Fin n → Bool}
    {c : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    (h : HasNestingHeight isBall c r L) (ι : Fin k ↪ Fin n) :
    HasNestingHeight (fun i => isBall (ι i)) (fun i => c (ι i)) (fun i => r (ι i)) L := by
  intro m f hf
  exact h m (fun i => ι (f i)) (fun i j hij => hf i j hij)

/-- Standard unit coordinate vector `e_idx` in `ℝ^d`. -/
private def stdUnit {d : ℕ} (idx : Fin d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d => if i = idx then (1 : ℝ) else 0)

private lemma stdUnit_norm {d : ℕ} (idx : Fin d) : ‖stdUnit idx‖ = 1 := by
  have hsq : ‖stdUnit idx‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rw [Finset.sum_eq_single idx]
    · simp [stdUnit]
    · intro i _ hi
      simp [stdUnit, hi]
    · intro h; exact absurd (Finset.mem_univ idx) h
  nlinarith [norm_nonneg (stdUnit idx)]

/-- In `ℝ^d` (`1 ≤ d`), `closedBall cu ru ⊆ ball cv rv` holds iff `dist cu cv + ru < rv`. -/
private lemma closedBall_subset_ball_iff {d : ℕ} (hd : 1 ≤ d)
    {cu cv : EuclideanSpace ℝ (Fin d)} {ru rv : ℝ} (hru : 0 < ru) :
    Metric.closedBall cu ru ⊆ Metric.ball cv rv ↔ dist cu cv + ru < rv := by
  constructor
  · intro hsub
    by_cases hcc : cu = cv
    · subst hcc
      let e₀ : EuclideanSpace ℝ (Fin d) := stdUnit ⟨0, hd⟩
      let x : EuclideanSpace ℝ (Fin d) := cu + ru • e₀
      have hxu : dist x cu ≤ ru := by
        rw [dist_eq_norm]
        have h1 : x - cu = ru • e₀ := by dsimp only [x]; abel
        rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hru, stdUnit_norm, mul_one]
      have hxv : dist x cu < rv := Metric.mem_ball.mp (hsub (Metric.mem_closedBall.mpr hxu))
      have h1 : dist x cu = ru := by
        rw [dist_eq_norm]
        have h2 : x - cu = ru • e₀ := by dsimp only [x]; abel
        rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos hru, stdUnit_norm, mul_one]
      rw [dist_self, zero_add]
      linarith
    · set D : ℝ := dist cu cv
      have hD_pos : 0 < D := dist_pos.mpr hcc
      let e : EuclideanSpace ℝ (Fin d) := (1 / D) • (cu - cv)
      have he_norm : ‖e‖ = 1 := by
        dsimp only [e]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hD_pos), ← dist_eq_norm]
        exact one_div_mul_cancel (ne_of_gt hD_pos)
      let x : EuclideanSpace ℝ (Fin d) := cu + ru • e
      have hxu : dist x cu ≤ ru := by
        rw [dist_eq_norm]
        have h1 : x - cu = ru • e := by dsimp only [x]; abel
        rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hru, he_norm, mul_one]
      have hxv : dist x cv < rv := Metric.mem_ball.mp (hsub (Metric.mem_closedBall.mpr hxu))
      have hxv_eq : dist x cv = D + ru := by
        rw [dist_eq_norm]
        have h1 : x - cv = (1 + ru / D) • (cu - cv) := by
          dsimp only [x, e]
          have hsc : (1 + ru / D) • (cu - cv) = (cu - cv) + (ru * (1 / D)) • (cu - cv) := by
            rw [add_smul, one_smul, mul_one_div]
          rw [hsc, ← smul_smul]
          abel
        rw [h1, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity : 0 < 1 + ru / D), ← dist_eq_norm]
        change (1 + ru / D) * D = D + ru
        field_simp [ne_of_gt hD_pos]
      linarith
  · intro hlt x hx
    rw [Metric.mem_closedBall] at hx
    rw [Metric.mem_ball]
    calc
      dist x cv ≤ dist x cu + dist cu cv := dist_triangle x cu cv
      _ < rv := by linarith

lemma nestLT_irrefl {n d : ℕ} (hd : 1 ≤ d) {isBall : Fin n → Bool}
    {c : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ} (hr : ∀ v, 0 < r v) (u : Fin n) :
    ¬ NestLT isBall c r u u := by
  intro h
  have h1 := (closedBall_subset_ball_iff hd (hr u)).mp h.2
  rw [dist_self] at h1
  linarith

lemma nestLT_trans {n d : ℕ} {isBall : Fin n → Bool}
    {c : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ} {u v w : Fin n}
    (huv : NestLT isBall c r u v) (hvw : NestLT isBall c r v w) :
    NestLT isBall c r u w :=
  ⟨hvw.1, huv.2.trans (Metric.ball_subset_closedBall.trans hvw.2)⟩

/-- Explicit algebraic ball–sphere intersection: in `ℝ^d` (`1 ≤ d`), if `dist cu cv ≤ ru + rv`
and `rv ≤ dist cu cv + ru`, then `closedBall cu ru ∩ sphere cv rv` is nonempty. -/
private lemma closedBall_inter_sphere_nonempty_of_bounds {d : ℕ} (hd : 1 ≤ d)
    {cu cv : EuclideanSpace ℝ (Fin d)} {ru rv : ℝ} (hrv : 0 < rv)
    (h1 : dist cu cv ≤ ru + rv) (h2 : rv ≤ dist cu cv + ru) :
    (Metric.closedBall cu ru ∩ Metric.sphere cv rv).Nonempty := by
  by_cases hcc : cu = cv
  · subst hcc
    rw [dist_self, zero_add] at h2
    let z : EuclideanSpace ℝ (Fin d) := cu + rv • stdUnit ⟨0, hd⟩
    refine ⟨z, Metric.mem_closedBall.mpr ?_, Metric.mem_sphere.mpr ?_⟩
    · rw [dist_eq_norm]
      have hsub : z - cu = rv • stdUnit ⟨0, hd⟩ := by dsimp only [z]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hrv, stdUnit_norm, mul_one]
      exact h2
    · rw [dist_eq_norm]
      have hsub : z - cu = rv • stdUnit ⟨0, hd⟩ := by dsimp only [z]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hrv, stdUnit_norm, mul_one]
  · set D : ℝ := dist cu cv
    have hD_pos : 0 < D := dist_pos.mpr hcc
    let e : EuclideanSpace ℝ (Fin d) := (1 / D) • (cu - cv)
    have he_norm : ‖e‖ = 1 := by
      dsimp only [e]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hD_pos), ← dist_eq_norm]
      exact one_div_mul_cancel (ne_of_gt hD_pos)
    let z : EuclideanSpace ℝ (Fin d) := cv + rv • e
    refine ⟨z, Metric.mem_closedBall.mpr ?_, Metric.mem_sphere.mpr ?_⟩
    · rw [dist_eq_norm]
      have hsub : z - cu = (rv - D) • e := by
        dsimp only [z, e]
        have hD_smul : D • ((1 / D) • (cu - cv)) = cu - cv := by
          rw [smul_smul, mul_one_div_cancel (ne_of_gt hD_pos), one_smul]
        rw [sub_smul, hD_smul]
        abel
      rw [hsub, norm_smul, Real.norm_eq_abs, he_norm, mul_one, abs_le]
      exact ⟨by linarith, by linarith⟩
    · rw [dist_eq_norm]
      have hsub : z - cv = rv • e := by dsimp only [z]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hrv, he_norm, mul_one]

/-- In `ℝ^d` (`2 ≤ d`), every vector `e₁` admits a unit vector `e₂` orthogonal to `e₁`. -/
private lemma exists_unit_orthogonal {d : ℕ} (hd2 : 2 ≤ d)
    (e₁ : EuclideanSpace ℝ (Fin d)) :
    ∃ e₂ : EuclideanSpace ℝ (Fin d), ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; norm_num [i0, i1] at this
  set a : ℝ := e₁.ofLp i0
  set b : ℝ := e₁.ofLp i1
  by_cases hab : a = 0 ∧ b = 0
  · refine ⟨stdUnit i0, stdUnit_norm i0, ?_⟩
    rw [PiLp.inner_apply, Finset.sum_eq_single i0]
    · simp [stdUnit, RCLike.inner_apply, a, hab.1]
    · intro i _ hi
      simp [stdUnit, hi]
    · intro h; exact absurd (Finset.mem_univ i0) h
  · let v : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i : Fin d => if i = i0 then -b else if i = i1 then a else 0)
    have hv_sq : ‖v‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have h1 : ∀ i : Fin d, i ∉ ({i0, i1} : Finset (Fin d)) → ‖v.ofLp i‖ ^ 2 = 0 := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [v, hi.1, hi.2]
      rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin d)))
        (fun i _ hi => h1 i hi)]
      rw [Finset.sum_pair hi01]
      simp [v, hi01.symm]
      ring
    have hv_pos : 0 < ‖v‖ := by
      have hab_pos : 0 < a ^ 2 + b ^ 2 := by
        by_contra hle; push Not at hle
        have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        exact hab ⟨ha0, hb0⟩
      have hsq_pos : 0 < ‖v‖ ^ 2 := by linarith
      nlinarith [norm_nonneg v]
    have hv_orth : ⟪e₁, v⟫ = 0 := by
      rw [PiLp.inner_apply]
      have h1 : ∀ i : Fin d, i ∉ ({i0, i1} : Finset (Fin d)) →
          inner ℝ (e₁.ofLp i) (v.ofLp i) = 0 := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [v, hi.1, hi.2]
      rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin d)))
        (fun i _ hi => h1 i hi)]
      rw [Finset.sum_pair hi01]
      simp only [v, ↓reduceIte, hi01.symm, RCLike.inner_apply, conj_trivial]
      change (-b) * a + a * b = 0
      ring
    refine ⟨(1 / ‖v‖) • v, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hv_pos)]
      exact one_div_mul_cancel (ne_of_gt hv_pos)
    · rw [real_inner_smul_right, hv_orth, mul_zero]

/-- Explicit algebraic sphere–sphere intersection: in `ℝ^d` (`2 ≤ d`), two spheres of positive
radii `ru, rv` intersect whenever `|ru - rv| ≤ dist cu cv ≤ ru + rv`. -/
private lemma sphere_inter_sphere_nonempty_of_bounds {d : ℕ} (hd2 : 2 ≤ d)
    {cu cv : EuclideanSpace ℝ (Fin d)} {ru rv : ℝ} (hru : 0 < ru) (hrv : 0 < rv)
    (h1 : dist cu cv ≤ ru + rv) (h2 : rv ≤ dist cu cv + ru) (h3 : ru ≤ dist cu cv + rv) :
    (Metric.sphere cu ru ∩ Metric.sphere cv rv).Nonempty := by
  by_cases hcc : cu = cv
  · subst hcc
    rw [dist_self, zero_add] at h2 h3
    have hreq : ru = rv := le_antisymm h3 h2
    let z : EuclideanSpace ℝ (Fin d) := cu + ru • stdUnit ⟨0, by omega⟩
    have hz : dist z cu = ru := by
      rw [dist_eq_norm]
      have hsub : z - cu = ru • stdUnit ⟨0, by omega⟩ := by dsimp only [z]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hru, stdUnit_norm, mul_one]
    exact ⟨z, Metric.mem_sphere.mpr hz, Metric.mem_sphere.mpr (by rw [← hreq]; exact hz)⟩
  · set D : ℝ := dist cu cv
    have hD_pos : 0 < D := dist_pos.mpr hcc
    let e₁ : EuclideanSpace ℝ (Fin d) := (1 / D) • (cv - cu)
    have he₁_norm : ‖e₁‖ = 1 := by
      dsimp only [e₁]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hD_pos),
        ← dist_eq_norm, dist_comm]
      exact one_div_mul_cancel (ne_of_gt hD_pos)
    obtain ⟨e₂, he₂_norm, he_orth⟩ := exists_unit_orthogonal hd2 e₁
    set α : ℝ := (D ^ 2 + ru ^ 2 - rv ^ 2) / (2 * D)
    have hrad_nn : 0 ≤ ru ^ 2 - α ^ 2 := by
      have hfac : ru ^ 2 - α ^ 2 =
          (rv - D + ru) * (rv + D - ru) * (D + ru - rv) * (D + ru + rv) / (4 * D ^ 2) := by
        dsimp only [α]
        field_simp [ne_of_gt hD_pos]
        ring
      rw [hfac]
      have f1 : 0 ≤ rv - D + ru := by linarith
      have f2 : 0 ≤ rv + D - ru := by linarith
      have f3 : 0 ≤ D + ru - rv := by linarith
      have f4 : 0 ≤ D + ru + rv := by linarith
      positivity
    set β : ℝ := Real.sqrt (ru ^ 2 - α ^ 2)
    let z : EuclideanSpace ℝ (Fin d) := cu + α • e₁ + β • e₂
    have horth_sq : ∀ (s t : ℝ), ‖s • e₁ + t • e₂‖ ^ 2 = s ^ 2 + t ^ 2 := by
      intro s t
      have hns : ‖s • e₁‖ = |s| := by rw [norm_smul, Real.norm_eq_abs, he₁_norm, mul_one]
      have hnt : ‖t • e₂‖ = |t| := by rw [norm_smul, Real.norm_eq_abs, he₂_norm, mul_one]
      rw [norm_add_sq_real, hns, hnt, sq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right, he_orth]
      ring
    have hzu : dist z cu = ru := by
      have hsq : dist z cu ^ 2 = ru ^ 2 := by
        rw [dist_eq_norm]
        have hsub : z - cu = α • e₁ + β • e₂ := by dsimp only [z]; abel
        rw [hsub, horth_sq, Real.sq_sqrt hrad_nn]
        ring
      nlinarith [dist_nonneg (x := z) (y := cu), hru]
    have hzv : dist z cv = rv := by
      have hsq : dist z cv ^ 2 = rv ^ 2 := by
        rw [dist_eq_norm]
        have hD_smul : D • e₁ = cv - cu := by
          dsimp only [e₁]
          rw [smul_smul, mul_one_div_cancel (ne_of_gt hD_pos), one_smul]
        have hsub : z - cv = (α - D) • e₁ + β • e₂ := by
          dsimp only [z]
          rw [sub_smul, hD_smul]
          abel
        rw [hsub, horth_sq, Real.sq_sqrt hrad_nn]
        have h2D : 2 * D * α = D ^ 2 + ru ^ 2 - rv ^ 2 := by
          dsimp only [α]
          exact mul_div_cancel₀ _ (by positivity)
        linarith [show (α - D) ^ 2 + (ru ^ 2 - α ^ 2) = D ^ 2 + ru ^ 2 - 2 * D * α by ring]
      nlinarith [dist_nonneg (x := z) (y := cv), hrv]
    exact ⟨z, Metric.mem_sphere.mpr hzu, Metric.mem_sphere.mpr hzv⟩

/-- **Antichain-clique lemma**: in a mixed ball–sphere realization in `ℝ^d` (`2 ≤ d`), if two
distinct objects `u ≠ v` share a point `q ∈ closedBall (c u) (r u) ∩ closedBall (c v) (r v)`
and are `NestLT`-incomparable, then `mixedObj u` and `mixedObj v` intersect (hence `Γ.Adj u v`). -/
theorem mixedObj_inter_of_incomp {n d : ℕ} (hd2 : 2 ≤ d)
    {isBall : Fin n → Bool} {c : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    (hr : ∀ v, 0 < r v) {u v : Fin n} {q : EuclideanSpace ℝ (Fin d)}
    (hqu : q ∈ Metric.closedBall (c u) (r u)) (hqv : q ∈ Metric.closedBall (c v) (r v))
    (hnuv : ¬ NestLT isBall c r u v) (hnvu : ¬ NestLT isBall c r v u) :
    (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty := by
  have hd1 : 1 ≤ d := by omega
  have hdist : dist (c u) (c v) ≤ r u + r v :=
    (closedBall_inter_closedBall_nonempty_iff (hr u) (hr v)).mp ⟨q, hqu, hqv⟩
  cases hbu : isBall u with
  | true =>
    cases hbv : isBall v with
    | true =>
      simp only [mixedObj, ↓reduceIte]
      exact ⟨q, hqu, hqv⟩
    | false =>
      simp only [mixedObj, ↓reduceIte, Bool.false_eq_true]
      have hnot_sub : ¬ Metric.closedBall (c u) (r u) ⊆ Metric.ball (c v) (r v) :=
        fun hsub => hnuv ⟨hbv, hsub⟩
      have hrv_le : r v ≤ dist (c u) (c v) + r u := by
        by_contra hlt; push Not at hlt
        exact hnot_sub ((closedBall_subset_ball_iff hd1 (hr u)).mpr hlt)
      exact closedBall_inter_sphere_nonempty_of_bounds hd1 (hr v) hdist hrv_le
  | false =>
    cases hbv : isBall v with
    | true =>
      simp only [mixedObj, ↓reduceIte, Bool.false_eq_true]
      have hnot_sub : ¬ Metric.closedBall (c v) (r v) ⊆ Metric.ball (c u) (r u) :=
        fun hsub => hnvu ⟨hbu, hsub⟩
      have hru_le : r u ≤ dist (c v) (c u) + r v := by
        by_contra hlt; push Not at hlt
        exact hnot_sub ((closedBall_subset_ball_iff hd1 (hr v)).mpr hlt)
      obtain ⟨z, hzv, hzu⟩ := closedBall_inter_sphere_nonempty_of_bounds hd1 (hr u)
        (by rw [dist_comm]; linarith) hru_le
      exact ⟨z, hzu, hzv⟩
    | false =>
      simp only [mixedObj, Bool.false_eq_true, ↓reduceIte]
      have hrv_le : r v ≤ dist (c u) (c v) + r u := by
        by_contra hlt; push Not at hlt
        exact hnuv ⟨hbv, (closedBall_subset_ball_iff hd1 (hr u)).mpr hlt⟩
      have hru_le : r u ≤ dist (c u) (c v) + r v := by
        by_contra hlt; push Not at hlt
        rw [dist_comm] at hlt
        exact hnvu ⟨hbu, (closedBall_subset_ball_iff hd1 (hr v)).mpr hlt⟩
      exact sphere_inter_sphere_nonempty_of_bounds hd2 (hr u) (hr v) hdist hrv_le hru_le

/-- **Mirsky's theorem for the nesting poset**: if every strictly ascending `NestLT`-chain has
length at most `L` (`1 ≤ L`), then there exists a coloring `col : Fin n → Fin L` such that
`NestLT u v → col u ≠ col v`. -/
theorem mirsky_coloring_of_chain_bound {n d L : ℕ} (hL : 1 ≤ L)
    {isBall : Fin n → Bool} {c : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    (hh : HasNestingHeight isBall c r L) :
    ∃ col : Fin n → Fin L, ∀ u v : Fin n, NestLT isBall c r u v → col u ≠ col v := by
  classical
  let chainLens : Fin n → Finset ℕ := fun v =>
    (Finset.range L).filter fun m =>
      ∃ f : Fin (m + 1) → Fin n,
        (∀ i j : Fin (m + 1), i < j → NestLT isBall c r (f i) (f j)) ∧
        f ⟨m, Nat.lt_succ_self m⟩ = v
  have hzero_mem : ∀ v : Fin n, 0 ∈ chainLens v := by
    intro v
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr hL, fun _ => v, ?_, rfl⟩
    intro i j hij
    omega
  have hne : ∀ v : Fin n, (chainLens v).Nonempty := fun v => ⟨0, hzero_mem v⟩
  let col : Fin n → Fin L := fun v =>
    ⟨(chainLens v).max' (hne v),
      Finset.mem_range.mp (Finset.mem_filter.mp ((chainLens v).max'_mem (hne v))).1⟩
  refine ⟨col, fun u v huv => ?_⟩
  set m : ℕ := (col u).val
  have hm_mem : m ∈ chainLens u := (chainLens u).max'_mem (hne u)
  obtain ⟨f, hf_mono, hf_end⟩ := (Finset.mem_filter.mp hm_mem).2
  let f' : Fin (m + 2) → Fin n := Fin.snoc f v
  have hf'_mono : ∀ i j : Fin (m + 2), i < j → NestLT isBall c r (f' i) (f' j) := by
    intro i j hij
    by_cases hj : j.val < m + 1
    · have hi : i.val < m + 1 := lt_trans hij hj
      have hi_eq : f' i = f ⟨i.val, hi⟩ := by
        dsimp only [f', Fin.snoc]; simp only [hi, ↓reduceDIte]; rfl
      have hj_eq : f' j = f ⟨j.val, hj⟩ := by
        dsimp only [f', Fin.snoc]; simp only [hj, ↓reduceDIte]; rfl
      rw [hi_eq, hj_eq]
      exact hf_mono ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
    · have hj_last : j = Fin.last (m + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
      have hi : i.val < m + 1 := by omega
      have hj_eq : f' j = v := by rw [hj_last]; dsimp only [f', Fin.snoc]; simp
      have hi_eq : f' i = f ⟨i.val, hi⟩ := by
        dsimp only [f', Fin.snoc]; simp only [hi, ↓reduceDIte]; rfl
      rw [hi_eq, hj_eq]
      by_cases him : i.val = m
      · have : (⟨i.val, hi⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him
        rw [this, hf_end]
        exact huv
      · have hlt : (⟨i.val, hi⟩ : Fin (m + 1)) < ⟨m, Nat.lt_succ_self m⟩ := by
          change i.val < m; omega
        have hiu := hf_mono ⟨i.val, hi⟩ ⟨m, Nat.lt_succ_self m⟩ hlt
        rw [hf_end] at hiu
        exact nestLT_trans hiu huv
  have hm2_le : m + 2 ≤ L := hh (m + 2) f' hf'_mono
  have hm1_mem : m + 1 ∈ chainLens v := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr (by omega), f', hf'_mono, ?_⟩
    dsimp only [f', Fin.snoc]; simp
  have hle : m + 1 ≤ (col v).val := Finset.le_max' (chainLens v) (m + 1) hm1_mem
  intro heq
  have := congrArg Fin.val heq
  change m = (col v).val at this
  omega

/-- **Mirsky fractional ply for `L`-nested mixed ball–sphere graphs (`2 ≤ d`)**:
at every point `q ∈ ℝ^d`,
`∑_{v : dist q (c v) < r v} 1 / (deg_Γ(v) + 1) ≤ L`. -/
theorem mirsky_fractionalPly_mixed {n d L : ℕ} (hd2 : 2 ≤ d) (hL : 1 ≤ L)
    {Γ : SimpleGraph (Fin n)}
    {isBall : Fin n → Bool} {c : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    (hr : ∀ v, 0 < r v)
    (hadj : ∀ u v, Γ.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    (hh : HasNestingHeight isBall c r L) (q : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ Finset.univ.filter (fun v => dist q (c v) < r v),
      (1 : ℝ) / ((deg Γ v : ℝ) + 1)) ≤ (L : ℝ) := by
  classical
  obtain ⟨col, hcol⟩ := mirsky_coloring_of_chain_bound hL hh
  let S : Finset (Fin n) := Finset.univ.filter (fun v => dist q (c v) < r v)
  let part : Fin L → Finset (Fin n) := fun j => S.filter (fun v => col v = j)
  have hpart_disj : ∀ j₁ j₂ : Fin L, j₁ ≠ j₂ → Disjoint (part j₁) (part j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
  have hpart_union : Finset.univ.biUnion part = S := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, part, Finset.mem_filter]
    exact ⟨fun ⟨_, hv, _⟩ => hv, fun hv => ⟨col v, hv, rfl⟩⟩
  have hpart_le1 : ∀ j : Fin L,
      (∑ v ∈ part j, (1 : ℝ) / ((deg Γ v : ℝ) + 1)) ≤ 1 := by
    intro j
    by_cases hne : (part j).Nonempty
    · have hcard_pos : (0 : ℝ) < ((part j).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
      have hdeg_ge : ∀ v ∈ part j, ((part j).card : ℝ) ≤ (deg Γ v : ℝ) + 1 := by
        intro v hv
        have hsub : (part j).erase v ⊆ Finset.univ.filter (fun u => Γ.Adj v u) := by
          intro u hu
          rw [Finset.mem_erase] at hu
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ u, (hadj v u).mpr ⟨hu.1.symm, ?_⟩⟩
          have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
          have huS : u ∈ S := (Finset.mem_filter.mp hu.2).1
          have hv_col : col v = j := (Finset.mem_filter.mp hv).2
          have hu_col : col u = j := (Finset.mem_filter.mp hu.2).2
          exact mixedObj_inter_of_incomp hd2 hr
            (Metric.mem_closedBall.mpr (le_of_lt (Finset.mem_filter.mp hvS).2))
            (Metric.mem_closedBall.mpr (le_of_lt (Finset.mem_filter.mp huS).2))
            (fun h => hcol v u h (hv_col.trans hu_col.symm))
            (fun h => hcol u v h (hu_col.trans hv_col.symm))
        have h1 : ((part j).erase v).card ≤ deg Γ v := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one hv
        exact_mod_cast (by omega : (part j).card ≤ deg Γ v + 1)
      calc
        ∑ v ∈ part j, (1 : ℝ) / ((deg Γ v : ℝ) + 1)
            ≤ ∑ _v ∈ part j, (1 : ℝ) / ((part j).card : ℝ) :=
              Finset.sum_le_sum (fun v hv => one_div_le_one_div_of_le hcard_pos (hdeg_ge v hv))
        _ = ((part j).card : ℝ) * ((1 : ℝ) / ((part j).card : ℝ)) := by simp
        _ = 1 := mul_one_div_cancel (ne_of_gt hcard_pos)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty]; norm_num
  change ∑ v ∈ S, (1 : ℝ) / ((deg Γ v : ℝ) + 1) ≤ (L : ℝ)
  rw [← hpart_union, Finset.sum_biUnion (fun j₁ _ j₂ _ hne => hpart_disj j₁ j₂ hne)]
  calc
    ∑ j : Fin L, ∑ v ∈ part j, (1 : ℝ) / ((deg Γ v : ℝ) + 1)
        ≤ ∑ _j : Fin L, (1 : ℝ) := Finset.sum_le_sum (fun j _ => hpart_le1 j)
    _ = (L : ℝ) := by simp

/-! ### Part 3: Spherical-Cap Embedding Helpers & Weighted AM-GM -/

/-- Explicit inverse of `stereoProj` on `S^d \ {northPole}`. -/
private lemma stereoProj_surj_of_last_lt_one {d : ℕ}
    {p : EuclideanSpace ℝ (Fin (d + 1))} (hp : ‖p‖ = 1) (hlast : p.ofLp (Fin.last d) < 1) :
    ∃ y : EuclideanSpace ℝ (Fin d), stereoProj y = p := by
  have hden_pos : 0 < 1 - p.ofLp (Fin.last d) := by linarith
  have hden_ne : 1 - p.ofLp (Fin.last d) ≠ 0 := ne_of_gt hden_pos
  let y : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d => p.ofLp (Fin.castSucc i) / (1 - p.ofLp (Fin.last d)))
  have hp_sq : (∑ i : Fin d, (p.ofLp (Fin.castSucc i)) ^ 2) +
      (p.ofLp (Fin.last d)) ^ 2 = 1 := by
    have h1 : ‖p‖ ^ 2 = 1 := by rw [hp]; norm_num
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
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
    field_simp [hden_ne]
  have hy_sq_plus : ‖y‖ ^ 2 + 1 = 2 / (1 - p.ofLp (Fin.last d)) := by
    rw [hy_sq]; field_simp [hden_ne]; ring
  refine ⟨y, ?_⟩
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp only [stereoProj, Fin.snoc_last, hy_sq]
    field_simp [hden_ne]; ring
  · intro i
    simp only [stereoProj, Fin.snoc_castSucc, hy_sq_plus, y]
    field_simp [hden_ne]

/-- Pointwise open-cap ply transfers from `ℝ^d` to all of `S^d`
(including `mobiusMap x northPole`). -/
private lemma exists_stereoProj_in_open_caps {d n : ℕ} (hd : 1 ≤ d)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : ‖x‖ < 1)
    {a : Fin n → EuclideanSpace ℝ (Fin (d + 1))} {ρ : Fin n → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin (d + 1))} (hq₀ : ‖q₀‖ = 1)
    {S : Finset (Fin n)} (hS : ∀ v ∈ S, ‖q₀ - a v‖ < ρ v) :
    ∃ y : EuclideanSpace ℝ (Fin d), ∀ v ∈ S, ‖mobiusMap x (stereoProj y) - a v‖ < ρ v := by
  let p₀ : EuclideanSpace ℝ (Fin (d + 1)) := mobiusMap (-x) q₀
  have hnx : ‖-x‖ < 1 := by rwa [norm_neg]
  have hp₀_norm : ‖p₀‖ = 1 := mobiusMap_norm_eq_one hnx hq₀
  have hmob_p₀ : mobiusMap x p₀ = q₀ := by
    dsimp only [p₀]
    have := mobiusMap_involutive hnx hq₀
    rwa [neg_neg] at this
  by_cases hlast : p₀.ofLp (Fin.last d) < 1
  · obtain ⟨y, hy⟩ := stereoProj_surj_of_last_lt_one hp₀_norm hlast
    exact ⟨y, fun v hv => by rw [hy, hmob_p₀]; exact hS v hv⟩
  · push Not at hlast
    have hlast_eq : p₀.ofLp (Fin.last d) = 1 := by
      have hle : |p₀.ofLp (Fin.last d)| ≤ ‖p₀‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p₀ (Fin.last d)
      rw [hp₀_norm] at hle
      linarith [(abs_le.mp hle).2]
    have hother_zero : ∀ i : Fin d, p₀.ofLp (Fin.castSucc i) = 0 := by
      have hsq :
          (∑ i : Fin d, (p₀.ofLp (Fin.castSucc i)) ^ 2) + (p₀.ofLp (Fin.last d)) ^ 2 = 1 := by
        have h1 : ‖p₀‖ ^ 2 = 1 := by rw [hp₀_norm]; norm_num
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1
      rw [hlast_eq] at hsq
      have hsum0 : ∑ i : Fin d, (p₀.ofLp (Fin.castSucc i)) ^ 2 = 0 := by linarith
      intro i
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum0 i
        (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp h0
    have hpx_ne : p₀ - x ≠ 0 := by
      intro h0
      have hpeq : p₀ = x := sub_eq_zero.mp h0
      linarith [hp₀_norm, hx, show ‖p₀‖ = ‖x‖ from congrArg norm hpeq]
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
      rw [hmob_p₀]; exact hopen.mem_nhds hS
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds hnhds)
    set R : ℝ := 2 / δ + 1
    have hR_pos : 0 < R := by positivity
    let y : EuclideanSpace ℝ (Fin d) := R • stdUnit ⟨0, hd⟩
    have hy_norm : ‖y‖ = R := by
      dsimp only [y]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, stdUnit_norm, mul_one]
    have hdist_sq : ‖stereoProj y - p₀‖ ^ 2 = 4 / (R ^ 2 + 1) := by
      rw [norm_sub_sq_real, stereoProj_norm_sq, hp₀_norm]
      have hinner : ⟪stereoProj y, p₀⟫ = (R ^ 2 - 1) / (R ^ 2 + 1) := by
        rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
        have hzero : ∑ i : Fin d,
            inner ℝ ((stereoProj y).ofLp (Fin.castSucc i)) (p₀.ofLp (Fin.castSucc i)) = 0 :=
          Finset.sum_eq_zero (fun i _ => by rw [hother_zero i, inner_zero_right])
        rw [hzero, zero_add, hlast_eq]
        simp only [stereoProj, Fin.snoc_last, hy_norm, RCLike.inner_apply, conj_trivial, one_mul]
      rw [hinner]
      field_simp [show R ^ 2 + 1 ≠ 0 by positivity]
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

/-- Push-forward Möbius centering for arbitrary (possibly coinciding) centers whose fiber masses
are all `≤ 1 / 2`. -/
private theorem exists_mobius_approx_centered_fibers' {d n : ℕ}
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
    exact hij (e.injective (Subtype.ext
      ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)))
  have hfiber_biUnion : Finset.univ.biUnion fiber = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, fiber, Finset.mem_filter]
    exact ⟨e.symm ⟨c v, Finset.mem_image_of_mem c (Finset.mem_univ v)⟩, by simp⟩
  let μ' : ProbMeasure k :=
    { weight := fun i => ∑ v ∈ fiber i, μ v
      pos := fun i => Finset.sum_pos (fun v _ => μ.pos v) (hfiber_ne i)
      sum_eq_one := by
        rw [← Finset.sum_biUnion (fun i _ j _ hij => hfiber_disj i j hij), hfiber_biUnion]
        exact μ.sum_eq_one }
  let p' : Fin k → EuclideanSpace ℝ (Fin (d + 1)) := fun i => stereoProj (e i).1
  obtain ⟨x, hx, hcent⟩ := exists_mobius_approx_centered
    (fun i => stereoProj_norm_eq_one (e i).1)
    (fun i j hij => e.injective (Subtype.ext (stereoProj_injective hij)))
    μ' (fun i => hfiber (e i).1) hε
  refine ⟨x, hx, ?_⟩
  have hsum_eq : ∑ v : Fin n, μ v • mobiusMap x (stereoProj (c v)) =
      ∑ i : Fin k, μ' i • mobiusMap x (p' i) := by
    rw [← hfiber_biUnion, Finset.sum_biUnion (fun i _ j _ hij => hfiber_disj i j hij)]
    apply Finset.sum_congr rfl
    intro i _
    calc
      ∑ v ∈ fiber i, μ v • mobiusMap x (stereoProj (c v))
          = ∑ v ∈ fiber i, μ v • mobiusMap x (p' i) :=
            Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2])
      _ = (∑ v ∈ fiber i, μ v) • mobiusMap x (p' i) := (Finset.sum_smul).symm
  rwa [hsum_eq]

/-- Spherical-cap unit embedding for any graph with `Γ.Adj u v → dist (c u) (c v) ≤ r u + r v`
and center-fiber masses `≤ 1/2`. -/
private theorem exists_spherical_cap_embedding' {n d : ℕ} (hd : 1 ≤ d)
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
  obtain ⟨x, hx, hcent⟩ := exists_mobius_approx_centered_fibers' c μ hfiber hε0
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
  have h1e_pos : 0 < 1 - ε ^ 2 := by nlinarith
  have hS_gt : 1 - ε ^ 2 < S := by
    rw [hS_eq]; nlinarith [norm_nonneg mq]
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
      rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun v _ => by ring)
    rw [h1]
    have h2 : ∑ v : Fin n, μ v * (q' v).ofLp j = 0 := by
      have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin (d + 1)) => z.ofLp j) hq'_cent
      simpa using hcoord
    rw [h2, zero_div]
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
  · intro w P hw hply_R q₀ hq₀
    let T : Finset (Fin n) := Finset.univ.filter (fun v => ‖q₀ - a' v‖ < ρ' v)
    obtain ⟨y, hy⟩ := exists_stereoProj_in_open_caps hd hx hq₀ (S := T)
      (fun v hv => (Finset.mem_filter.mp hv).2)
    have hsub : T ⊆ Finset.univ.filter (fun v => dist y (c v) < r v) := by
      intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (hcap_lt v y).mpr (hy v hv)⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hw v)).trans (hply_R y)
  · intro u v huv
    rw [hf_dist u v, hb_dist u v]
    obtain ⟨z, hzu, hzv⟩ :=
      (closedBall_inter_closedBall_nonempty_iff (hr u) (hr v)).mpr (hadj u v huv)
    let qz : EuclideanSpace ℝ (Fin (d + 1)) := mobiusMap x (stereoProj z)
    have hqzu : ‖qz - a' u‖ ≤ ρ' u := (hcap_le u z).mp (Metric.mem_closedBall.mp hzu)
    have hqzv : ‖qz - a' v‖ ≤ ρ' v := (hcap_le v z).mp (Metric.mem_closedBall.mp hzv)
    have hqu : ‖q u - a' u‖ < ρ' u := (hcap_lt u (c u)).mp (by rw [dist_self]; exact hr u)
    have hqv : ‖q v - a' v‖ < ρ' v := (hcap_lt v (c v)).mp (by rw [dist_self]; exact hr v)
    have hdu : ‖q u - qz‖ ≤ 2 * ρ' u := by
      have h1 : q u - qz = (q u - a' u) - (qz - a' u) := by abel
      rw [h1]
      exact (norm_sub_le _ _).trans (by linarith)
    have hdv : ‖qz - q v‖ ≤ 2 * ρ' v := by
      have h1 : qz - q v = (qz - a' v) - (q v - a' v) := by abel
      rw [h1]
      exact (norm_sub_le _ _).trans (by linarith)
    have hduv : ‖q u - q v‖ ≤ 2 * ρ' u + 2 * ρ' v := by
      have h1 : q u - q v = (q u - qz) + (qz - q v) := by abel
      rw [h1]
      exact (norm_add_le _ _).trans (add_le_add hdu hdv)
    have hsq : ‖q u - q v‖ ^ 2 ≤ 8 * ((ρ' u) ^ 2 + (ρ' v) ^ 2) := by
      nlinarith [norm_nonneg (q u - q v), sq_nonneg (ρ' u - ρ' v)]
    calc
      ‖q u - q v‖ ^ 2 / S ≤ (8 * ((ρ' u) ^ 2 + (ρ' v) ^ 2)) / S :=
        div_le_div_of_nonneg_right hsq (le_of_lt hS_pos)
      _ ≤ (8 * ((ρ' u) ^ 2 + (ρ' v) ^ 2)) / (1 - ε ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) h1e_pos (le_of_lt hS_gt)
      _ = (8 / (1 - ε ^ 2)) * ((ρ' u) ^ 2 + (ρ' v) ^ 2) := by ring

/-- Sharp full-radius radial-cone packing bound from `radialCone_weighted_cap_bound_sharp`:
`∑ w_i (ρ_i)^d ≤ 16 · 16^d · P`. -/
private lemma radialCone_sharp_full {d m : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin (d + 1))} (ha : ∀ i, ‖a i‖ = 1)
    {ρ : Fin m → ℝ} (hρ0 : ∀ i, 0 < ρ i) (hρ2 : ∀ i, ρ i ≤ 2)
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    {P : ℝ} (hP : 0 ≤ P)
    (hply : ∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
      (∑ i ∈ Finset.univ.filter (fun i => ‖q - a i‖ < ρ i), w i) ≤ P) :
    ∑ i : Fin m, w i * (ρ i) ^ d ≤ 16 * (16 : ℝ) ^ d * P := by
  have h1 := radialCone_weighted_cap_bound_sharp ha hρ0 hw hP hply
  have hstep : ∑ i : Fin m, w i * (ρ i) ^ d ≤
      (2 : ℝ) ^ d * ∑ i : Fin m, w i * (min (ρ i) 1) ^ d := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hle : ρ i ≤ 2 * min (ρ i) 1 := by
      rcases le_total (ρ i) 1 with h | h
      · rw [min_eq_left h]; linarith [hρ0 i]
      · rw [min_eq_right h]; linarith [hρ2 i]
    have hpow : (ρ i) ^ d ≤ (2 : ℝ) ^ d * (min (ρ i) 1) ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (le_of_lt (hρ0 i)) hle d
    calc
      w i * (ρ i) ^ d ≤ w i * ((2 : ℝ) ^ d * (min (ρ i) 1) ^ d) :=
        mul_le_mul_of_nonneg_left hpow (hw i)
      _ = (2 : ℝ) ^ d * (w i * (min (ρ i) 1) ^ d) := by ring
  calc
    ∑ i : Fin m, w i * (ρ i) ^ d
        ≤ (2 : ℝ) ^ d * (16 * (8 : ℝ) ^ d * P) :=
          hstep.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    _ = 16 * ((2 : ℝ) * 8) ^ d * P := by rw [mul_pow]; ring
    _ = 16 * (16 : ℝ) ^ d * P := by norm_num

/-- For `2 ≤ d`, `(16 · 16^d)^{2/d} ≤ 4096` (pure absolute constant). -/
private lemma sharp_cap_const_rpow_le {d : ℕ} (hd2 : 2 ≤ d) :
    (16 * (16 : ℝ) ^ d) ^ ((2 : ℝ) / d) ≤ 4096 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h2d_le1 : (2 : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd2)
  rw [Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_natCast (16 : ℝ) d, ← Real.rpow_mul (by norm_num),
    mul_div_cancel₀ 2 (ne_of_gt hd_pos), Real.rpow_two]
  have h16 : (16 : ℝ) ^ ((2 : ℝ) / d) ≤ 16 := by
    calc
      (16 : ℝ) ^ ((2 : ℝ) / d) ≤ (16 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h2d_le1
      _ = 16 := Real.rpow_one 16
  linarith [mul_le_mul_of_nonneg_right h16 (by norm_num : (0 : ℝ) ≤ 16 ^ 2)]

/-- Two-term weighted AM-GM for `2 ≤ d`: `a^{2/d} ≤ (2/d) a + (1 - 2/d)` for `a ≥ 0`. -/
private lemma weighted_amgm_two' {d : ℕ} (hd2 : 2 ≤ d) {a : ℝ} (ha : 0 ≤ a) :
    a ^ ((2 : ℝ) / d) ≤ ((2 : ℝ) / d) * a + (1 - (2 : ℝ) / d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hw1 : 0 ≤ (2 : ℝ) / d := by positivity
  have hw2 : 0 ≤ 1 - (2 : ℝ) / d := by
    have : (2 : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd2)
    linarith
  have h := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 ha zero_le_one (by ring)
  simpa using h

/-- Three-term weighted AM-GM for `4 ≤ d`:
`a^{2/d} · b^{2/d} ≤ (2/d) a + (2/d) b + (1 - 4/d)` for `a, b ≥ 0`. -/
private lemma weighted_amgm_three' {d : ℕ} (hd4 : 4 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ ((2 : ℝ) / d) * b ^ ((2 : ℝ) / d) ≤
      ((2 : ℝ) / d) * a + ((2 : ℝ) / d) * b + (1 - (4 : ℝ) / d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h4d_le1 : (4 : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd4)
  have hab := Real.geom_mean_le_arith_mean2_weighted (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) ha hb (by norm_num)
  have hpow : (a ^ ((1 : ℝ) / 2) * b ^ ((1 : ℝ) / 2)) ^ ((4 : ℝ) / d) ≤
      ((a + b) / 2) ^ ((4 : ℝ) / d) := by
    refine Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)) ?_
      (by positivity)
    linarith
  have hlhs : (a ^ ((1 : ℝ) / 2) * b ^ ((1 : ℝ) / 2)) ^ ((4 : ℝ) / d) =
      a ^ ((2 : ℝ) / d) * b ^ ((2 : ℝ) / d) := by
    rw [Real.mul_rpow (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _),
      ← Real.rpow_mul ha, ← Real.rpow_mul hb]
    have hmul : ((1 : ℝ) / 2) * ((4 : ℝ) / d) = (2 : ℝ) / d := by ring
    rw [hmul]
  rw [hlhs] at hpow
  have h2 := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ (4 : ℝ) / d)
    (by linarith : 0 ≤ 1 - (4 : ℝ) / d) (by linarith : 0 ≤ (a + b) / 2) zero_le_one (by ring)
  simp only [Real.one_rpow, mul_one] at h2
  linarith [hpow.trans h2, show ((4 : ℝ) / d) * ((a + b) / 2) =
    ((2 : ℝ) / d) * a + ((2 : ℝ) / d) * b by ring]

/-- From a unit embedding `f` with `sqDist f u v ≤ C * (ϕ u + ϕ v)` on edges,
`lambda2Star Γ μ ≤ C * ∑ v, μ v * ϕ v`. -/
private lemma lambda2Star_le_of_unit_edge_bound' {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {μ : ProbMeasure n} {f : Fin n → Fin n → ℝ} (hf : IsUnitEmbedding μ f)
    {C : ℝ} (hC : 0 ≤ C) {ϕ : Fin n → ℝ} (hϕ : ∀ v, 0 ≤ ϕ v)
    (hedge : ∀ u v, Γ.Adj u v → sqDist f u v ≤ C * (ϕ u + ϕ v)) :
    lambda2Star Γ μ ≤ C * ∑ v : Fin n, μ v * ϕ v := by
  let G := bidirectedDigraph Γ
  have hbi : IsBidirectedOf G Γ := isBidirectedOf_bidirectedDigraph Γ
  have hcost := gammaInfty_le_of_unit G μ (vertexCapacities G μ) hf
  rw [gammaInfty_eq_two_lambda2Star hbi μ] at hcost
  let y : Fin n → ℝ := fun v => C * ϕ v
  have hy_feas : IsFeasibleDualPair Γ f y := by
    refine ⟨fun v => mul_nonneg hC (hϕ v), fun u v huv => ?_⟩
    dsimp only [y]
    linarith [hedge u v huv]
  have hdual := embedCost_le_two_dualPair hbi.adj_of_arc μ.pos hy_feas
  have hsum : ∑ v : Fin n, μ v * y v = C * ∑ v : Fin n, μ v * ϕ v := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun v _ => by dsimp only [y]; ring)
  have h2 := hcost.trans hdual
  rw [hsum] at h2
  linarith

/-! ### Part 4: Spectral Bounds for `L`-Nested Mixed Ball–Sphere Graphs (ZERO `d`-Dependence!) -/

/-- Light-fiber branch of `mixedBallSphere_nested_hereditary_gammaInfty_le`:
all center fibers have `μ`-mass `≤ 1 / 2`. -/
private theorem mixedBallSphere_nested_hereditary_gammaInfty_light {n k d L : ℕ}
    (hn : 4 ≤ n) (hd2 : 2 ≤ d) (hL : 1 ≤ L)
    {Γ : SimpleGraph (Fin n)}
    {isBall : Fin n → Bool} {c : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    (hr : ∀ v, 0 < r v)
    (hadj : ∀ u v, Γ.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    (hh : HasNestingHeight isBall c r L)
    (ι : Fin k ↪ Fin n) (μ : ProbMeasure k)
    (hM_le : ∀ i : Fin k, μ i ≤ 2 / (n : ℝ))
    (hfiber : ∀ q₀ : EuclideanSpace ℝ (Fin d),
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => c (ι i) = q₀), μ i) ≤ 1 / 2) :
    let w_sub : Fin k → ℝ := fun i => (n : ℝ) * μ i * ((deg Γ (ι i) : ℝ) + 1) ^ (-(2 : ℝ) / d)
    have hw_sub : ∀ i : Fin k, 0 < w_sub i := fun i =>
      mul_pos (mul_pos (by exact_mod_cast (by omega : 0 < n)) (μ.pos i))
        (Real.rpow_pos_of_pos (by positivity) _)
    gammaInfty (bidirectedDigraph (Γ.comap ι)) μ (vertexCostCapacities _ w_sub hw_sub) ≤
      524288 * (L : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
  classical
  intro w_sub hw_sub
  let Γ' : SimpleGraph (Fin k) := Γ.comap ι
  let G' := bidirectedDigraph Γ'
  have hbi' : IsBidirectedOf G' Γ' := isBidirectedOf_bidirectedDigraph Γ'
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have h2d_le1 : (2 : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd2)
  have hadj' : ∀ i j : Fin k, Γ'.Adj i j ↔
      i ≠ j ∧ (mixedObj (isBall (ι i)) (c (ι i)) (r (ι i)) ∩
        mixedObj (isBall (ι j)) (c (ι j)) (r (ι j))).Nonempty := by
    intro i j
    change Γ.Adj (ι i) (ι j) ↔ _
    rw [hadj (ι i) (ι j), ι.injective.ne_iff]
  have hh' : HasNestingHeight (fun i => isBall (ι i)) (fun i => c (ι i))
      (fun i => r (ι i)) L := hh.comap ι
  have hdeg_le : ∀ i : Fin k, deg Γ' i ≤ deg Γ (ι i) := by
    intro i
    have hsub : (Finset.univ.filter (fun j : Fin k => Γ'.Adj i j)).image ι ⊆
        Finset.univ.filter (fun u : Fin n => Γ.Adj (ι i) u) := by
      intro u hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ ι.injective] at h1
    exact h1
  have hadj'_dist : ∀ i j : Fin k, Γ'.Adj i j → dist (c (ι i)) (c (ι j)) ≤ r (ι i) + r (ι j) := by
    intro i j hij
    obtain ⟨z, hzi, hzj⟩ := ((hadj' i j).mp hij).2
    exact (closedBall_inter_closedBall_nonempty_iff (hr (ι i)) (hr (ι j))).mp
      ⟨z, mixedObj_subset_closedBall _ _ _ hzi, mixedObj_subset_closedBall _ _ _ hzj⟩
  apply le_of_forall_pos_le_add
  intro η hη
  set K : ℝ := 524288 * (L : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d)
  have hK_pos : 0 < K := by positivity
  set ε : ℝ := Real.sqrt (min (1 / 2) (η / (2 * K + η)))
  have hεsq_pos : 0 < min (1 / 2) (η / (2 * K + η)) :=
    lt_min (by norm_num) (div_pos hη (by linarith))
  have hε0 : 0 < ε := Real.sqrt_pos.mpr hεsq_pos
  have hεsq_eq : ε ^ 2 = min (1 / 2) (η / (2 * K + η)) := Real.sq_sqrt (le_of_lt hεsq_pos)
  have hεsq_le_half : ε ^ 2 ≤ 1 / 2 := by rw [hεsq_eq]; exact min_le_left _ _
  have hε1 : ε < 1 := by nlinarith
  have h1e_pos : 0 < 1 - ε ^ 2 := by linarith
  obtain ⟨a', ρ', f, ha'_norm, hρ'_bds, hf_unit, hply_S, hedge⟩ :=
    exists_spherical_cap_embedding' hd1 μ (fun i => c (ι i)) (fun i => r (ι i))
      (fun i => hr (ι i)) hadj'_dist hfiber hε0 hε1
  let D : Fin k → ℝ := fun i => (deg Γ' i : ℝ) + 1
  have hD_pos : ∀ i, 0 < D i := fun i => by dsimp only [D]; positivity
  set Cd : ℝ := 16 * (16 : ℝ) ^ d
  have hCd_pos : 0 < Cd := by positivity
  have hpack : ∑ i : Fin k, (1 / D i) * (ρ' i) ^ d ≤ Cd * (L : ℝ) := by
    have h1 := radialCone_sharp_full ha'_norm
      (fun i => (hρ'_bds i).1) (fun i => le_of_lt (hρ'_bds i).2)
      (w := fun i => 1 / D i) (fun i => le_of_lt (one_div_pos.mpr (hD_pos i)))
      (le_of_lt hL_pos)
      (fun q₀ hq₀ => hply_S (fun i => 1 / D i) (L : ℝ)
        (fun i => le_of_lt (one_div_pos.mpr (hD_pos i)))
        (fun y => mirsky_fractionalPly_mixed hd2 hL (fun i => hr (ι i)) hadj' hh' y) q₀ hq₀)
    simpa [Cd] using h1
  let y : Fin k → ℝ := fun i => (8 / (1 - ε ^ 2)) * (ρ' i) ^ 2
  have hy_feas : IsFeasibleDualPair Γ' f y := by
    refine ⟨fun i => mul_nonneg (by positivity) (sq_nonneg _), fun i j hij => ?_⟩
    dsimp only [y]
    linarith [hedge i j hij]
  have hcost := (gammaInfty_le_of_unit G' μ (vertexCostCapacities G' w_sub hw_sub) hf_unit).trans
    (embedCost_le_two_dualPair hbi'.adj_of_arc hw_sub hy_feas)
  set M : ℝ := 2 / (n : ℝ)
  have hM_pos : 0 < M := by positivity
  set Sden : ℝ := (Cd * (L : ℝ) * M) ^ ((2 : ℝ) / d)
  have hSden_pos : 0 < Sden := by positivity
  have hpt : ∀ i : Fin k,
      ((deg Γ (ι i) : ℝ) + 1) ^ (-(2 : ℝ) / d) * (ρ' i) ^ 2 / Sden ≤
        ((2 : ℝ) / d) * ((ρ' i) ^ d / (D i * Cd * (L : ℝ) * M)) + (1 - (2 : ℝ) / d) := by
    intro i
    have hD_le_big : D i ≤ (deg Γ (ι i) : ℝ) + 1 := by
      dsimp only [D]; exact_mod_cast Nat.add_le_add_right (hdeg_le i) 1
    have hinv_le : ((deg Γ (ι i) : ℝ) + 1) ^ (-(2 : ℝ) / d) ≤ (D i) ^ (-(2 : ℝ) / d) :=
      Real.rpow_le_rpow_of_nonpos (hD_pos i) hD_le_big
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hd_pos))
    have ha_nn : 0 ≤ (ρ' i) ^ d / (D i * Cd * (L : ℝ) * M) :=
      div_nonneg (pow_nonneg (le_of_lt (hρ'_bds i).1) d) (by positivity)
    have h2 := weighted_amgm_two' hd2 ha_nn
    have hlhs : ((ρ' i) ^ d / (D i * Cd * (L : ℝ) * M)) ^ ((2 : ℝ) / d) =
        (D i) ^ (-(2 : ℝ) / d) * (ρ' i) ^ 2 / Sden := by
      have hmul_eq : D i * Cd * (L : ℝ) * M = D i * (Cd * (L : ℝ) * M) := by ring
      rw [hmul_eq,
        Real.div_rpow (pow_nonneg (le_of_lt (hρ'_bds i).1) d) (by positivity),
        ← Real.rpow_natCast (ρ' i) d, ← Real.rpow_mul (le_of_lt (hρ'_bds i).1),
        mul_div_cancel₀ 2 (ne_of_gt hd_pos), Real.rpow_two,
        Real.mul_rpow (le_of_lt (hD_pos i)) (by positivity)]
      have hneg : (D i) ^ (-(2 : ℝ) / d) = ((D i) ^ ((2 : ℝ) / d))⁻¹ := by
        rw [show -(2 : ℝ) / d = -((2 : ℝ) / d) by ring, Real.rpow_neg (le_of_lt (hD_pos i))]
      rw [hneg]
      dsimp only [Sden]
      have h1 : (D i) ^ ((2 : ℝ) / d) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (hD_pos i) _)
      have h2' : (Cd * (L : ℝ) * M) ^ ((2 : ℝ) / d) ≠ 0 :=
        ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)
      field_simp [h1, h2']
    have hmono : ((deg Γ (ι i) : ℝ) + 1) ^ (-(2 : ℝ) / d) * (ρ' i) ^ 2 / Sden ≤
        (D i) ^ (-(2 : ℝ) / d) * (ρ' i) ^ 2 / Sden :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)) (le_of_lt hSden_pos)
    exact hmono.trans (by rwa [hlhs] at h2)
  have hsum_div :
      (∑ i : Fin k, μ i * (((deg Γ (ι i) : ℝ) + 1) ^ (-(2 : ℝ) / d) * (ρ' i) ^ 2)) / Sden ≤ 1 := by
    calc
      (∑ i : Fin k, μ i * (((deg Γ (ι i) : ℝ) + 1) ^ (-(2 : ℝ) / d) * (ρ' i) ^ 2)) / Sden
          = ∑ i : Fin k, μ i *
              (((deg Γ (ι i) : ℝ) + 1) ^ (-(2 : ℝ) / d) * (ρ' i) ^ 2 / Sden) := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun i _ => by ring)
      _ ≤ ∑ i : Fin k, μ i * (((2 : ℝ) / d) * ((ρ' i) ^ d / (D i * Cd * (L : ℝ) * M)) +
            (1 - (2 : ℝ) / d)) :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hpt i) (le_of_lt (μ.pos i)))
      _ = ((2 : ℝ) / d) * ((∑ i : Fin k, μ i * ((1 / D i) * (ρ' i) ^ d)) /
            (Cd * (L : ℝ) * M)) + (1 - (2 : ℝ) / d) * (∑ i : Fin k, μ i) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
            congr 1
            · rw [Finset.sum_div, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro i _
              field_simp [ne_of_gt (hD_pos i), ne_of_gt hCd_pos, ne_of_gt hL_pos, ne_of_gt hM_pos]
            · ring
      _ ≤ ((2 : ℝ) / d) * ((M * (Cd * (L : ℝ))) / (Cd * (L : ℝ) * M)) +
            (1 - (2 : ℝ) / d) * 1 := by
            rw [μ.sum_eq_one]
            have hterm : ∑ i : Fin k, μ i * ((1 / D i) * (ρ' i) ^ d) ≤ M * (Cd * (L : ℝ)) := by
              calc
                ∑ i : Fin k, μ i * ((1 / D i) * (ρ' i) ^ d)
                    ≤ ∑ i : Fin k, M * ((1 / D i) * (ρ' i) ^ d) :=
                      Finset.sum_le_sum (fun i _ =>
                        mul_le_mul_of_nonneg_right (hM_le i)
                          (mul_nonneg (le_of_lt (one_div_pos.mpr (hD_pos i)))
                            (pow_nonneg (le_of_lt (hρ'_bds i).1) d)))
                _ = M * ∑ i : Fin k, (1 / D i) * (ρ' i) ^ d := (Finset.mul_sum _ _ _).symm
                _ ≤ M * (Cd * (L : ℝ)) := mul_le_mul_of_nonneg_left hpack (le_of_lt hM_pos)
            have hdiv := div_le_div_of_nonneg_right hterm (by positivity : 0 ≤ Cd * (L : ℝ) * M)
            have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 2 / d)
            linarith
      _ = 1 := by
            have hne : Cd * (L : ℝ) * M ≠ 0 := by positivity
            have hf : M * (Cd * (L : ℝ)) / (Cd * (L : ℝ) * M) = 1 := by field_simp [hne]
            rw [hf]; ring
  have hsum_le :
      ∑ i : Fin k, μ i * (((deg Γ (ι i) : ℝ) + 1) ^ (-(2 : ℝ) / d) * (ρ' i) ^ 2) ≤ Sden :=
    (div_le_one hSden_pos).mp hsum_div
  have hSden_le : Sden ≤ 8192 * (L : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (-(2 : ℝ) / d) := by
    dsimp only [Sden, M]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (le_of_lt hCd_pos) (le_of_lt hL_pos),
      Real.div_rpow (by norm_num) (le_of_lt hn_pos)]
    have hCd_le : Cd ^ ((2 : ℝ) / d) ≤ 4096 := sharp_cap_const_rpow_le hd2
    have h2_le : (2 : ℝ) ^ ((2 : ℝ) / d) ≤ 2 := by
      calc
        (2 : ℝ) ^ ((2 : ℝ) / d) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h2d_le1
        _ = 2 := Real.rpow_one 2
    have hinv : (n : ℝ) ^ (-(2 : ℝ) / d) = ((n : ℝ) ^ ((2 : ℝ) / d))⁻¹ := by
      rw [show -(2 : ℝ) / d = -((2 : ℝ) / d) by ring, Real.rpow_neg (le_of_lt hn_pos)]
    rw [hinv, div_eq_mul_inv]
    have hprod : Cd ^ ((2 : ℝ) / d) * (2 : ℝ) ^ ((2 : ℝ) / d) ≤ 8192 := by
      have := mul_le_mul hCd_le h2_le (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      linarith
    have hnn : 0 ≤ (L : ℝ) ^ ((2 : ℝ) / d) * ((n : ℝ) ^ ((2 : ℝ) / d))⁻¹ := by positivity
    calc
      Cd ^ ((2 : ℝ) / d) * (L : ℝ) ^ ((2 : ℝ) / d) *
          ((2 : ℝ) ^ ((2 : ℝ) / d) * ((n : ℝ) ^ ((2 : ℝ) / d))⁻¹)
          = (Cd ^ ((2 : ℝ) / d) * (2 : ℝ) ^ ((2 : ℝ) / d)) *
              ((L : ℝ) ^ ((2 : ℝ) / d) * ((n : ℝ) ^ ((2 : ℝ) / d))⁻¹) := by ring
      _ ≤ 8192 * ((L : ℝ) ^ ((2 : ℝ) / d) * ((n : ℝ) ^ ((2 : ℝ) / d))⁻¹) :=
          mul_le_mul_of_nonneg_right hprod hnn
      _ = 8192 * (L : ℝ) ^ ((2 : ℝ) / d) * ((n : ℝ) ^ ((2 : ℝ) / d))⁻¹ := by ring
  have hrpow_n : (n : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / d) = (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
    conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]
    congr 1; ring
  have hwy_eq : 2 * ∑ i : Fin k, w_sub i * y i =
      (16 / (1 - ε ^ 2)) * (n : ℝ) *
        ∑ i : Fin k, μ i * (((deg Γ (ι i) : ℝ) + 1) ^ (-(2 : ℝ) / d) * (ρ' i) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [w_sub, y]
    ring
  have hstep : 2 * ∑ i : Fin k, w_sub i * y i ≤ K / (1 - ε ^ 2) := by
    rw [hwy_eq]
    have h1 : (16 / (1 - ε ^ 2)) * (n : ℝ) *
        ∑ i : Fin k, μ i * (((deg Γ (ι i) : ℝ) + 1) ^ (-(2 : ℝ) / d) * (ρ' i) ^ 2) ≤
        (16 / (1 - ε ^ 2)) * (n : ℝ) *
          (8192 * (L : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (-(2 : ℝ) / d)) :=
      mul_le_mul_of_nonneg_left (hsum_le.trans hSden_le) (by positivity)
    have h2 : (16 / (1 - ε ^ 2)) * (n : ℝ) *
        (8192 * (L : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (-(2 : ℝ) / d)) =
        131072 * (L : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) / (1 - ε ^ 2) := by
      rw [← hrpow_n]; ring
    have h3 : 131072 * (L : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) / (1 - ε ^ 2) ≤
        K / (1 - ε ^ 2) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt h1e_pos)
      dsimp only [K]
      have hnn : 0 ≤ (L : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) := by positivity
      linarith
    exact h1.trans (h2.trans_le h3)
  have hgap : K / (1 - ε ^ 2) ≤ K + η := by
    rw [div_le_iff₀ h1e_pos]
    have hε_bound : ε ^ 2 ≤ η / (2 * K + η) := by rw [hεsq_eq]; exact min_le_right _ _
    have h1 : ε ^ 2 * (2 * K + η) ≤ η := (le_div_iff₀ (by linarith)).mp hε_bound
    nlinarith
  exact hcost.trans (hstep.trans hgap)

/-- Heavy-fiber branch of `mixedBallSphere_nested_hereditary_gammaInfty_le`:
some center fiber has `μ`-mass `> 1 / 2`. -/
private theorem mixedBallSphere_nested_hereditary_gammaInfty_heavy {n k d L : ℕ}
    (hn : 4 ≤ n) (hd2 : 2 ≤ d) (hL : 1 ≤ L)
    {Γ : SimpleGraph (Fin n)}
    {isBall : Fin n → Bool} {c : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    (hr : ∀ v, 0 < r v)
    (hadj : ∀ u v, Γ.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    (hh : HasNestingHeight isBall c r L)
    (ι : Fin k ↪ Fin n) (μ : ProbMeasure k)
    (hM_le : ∀ i : Fin k, μ i ≤ 2 / (n : ℝ))
    {q₀ : EuclideanSpace ℝ (Fin d)}
    (hq₀ : 1 / 2 < ∑ i ∈ Finset.univ.filter (fun i : Fin k => c (ι i) = q₀), μ i) :
    let w_sub : Fin k → ℝ := fun i => (n : ℝ) * μ i * ((deg Γ (ι i) : ℝ) + 1) ^ (-(2 : ℝ) / d)
    have hw_sub : ∀ i : Fin k, 0 < w_sub i := fun i =>
      mul_pos (mul_pos (by exact_mod_cast (by omega : 0 < n)) (μ.pos i))
        (Real.rpow_pos_of_pos (by positivity) _)
    gammaInfty (bidirectedDigraph (Γ.comap ι)) μ (vertexCostCapacities _ w_sub hw_sub) ≤
      524288 * (L : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
  classical
  intro w_sub hw_sub
  let Γ' : SimpleGraph (Fin k) := Γ.comap ι
  let G' := bidirectedDigraph Γ'
  have hbi' : IsBidirectedOf G' Γ' := isBidirectedOf_bidirectedDigraph Γ'
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have h2d_le1 : (2 : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd2)
  have h1m2d_nn : 0 ≤ 1 - (2 : ℝ) / d := by linarith
  have hadj' : ∀ i j : Fin k, Γ'.Adj i j ↔
      i ≠ j ∧ (mixedObj (isBall (ι i)) (c (ι i)) (r (ι i)) ∩
        mixedObj (isBall (ι j)) (c (ι j)) (r (ι j))).Nonempty := by
    intro i j
    change Γ.Adj (ι i) (ι j) ↔ _
    rw [hadj (ι i) (ι j), ι.injective.ne_iff]
  have hh' : HasNestingHeight (fun i => isBall (ι i)) (fun i => c (ι i))
      (fun i => r (ι i)) L := hh.comap ι
  have hdeg_le : ∀ i : Fin k, deg Γ' i ≤ deg Γ (ι i) := by
    intro i
    have hsub : (Finset.univ.filter (fun j : Fin k => Γ'.Adj i j)).image ι ⊆
        Finset.univ.filter (fun u : Fin n => Γ.Adj (ι i) u) := by
      intro u hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ ι.injective] at h1
    exact h1
  let S₀ : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => c (ι i) = q₀)
  obtain ⟨col, hcol⟩ := mirsky_coloring_of_chain_bound hL hh'
  let part : Fin L → Finset (Fin k) := fun j => S₀.filter (fun i => col i = j)
  have hpart_disj : ∀ j₁ j₂ : Fin L, j₁ ≠ j₂ → Disjoint (part j₁) (part j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    exact hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
  have hpart_union : Finset.univ.biUnion part = S₀ := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, part, Finset.mem_filter]
    exact ⟨fun ⟨_, hi, _⟩ => hi, fun hi => ⟨col i, hi, rfl⟩⟩
  have hex_j : ∃ j₀ : Fin L, (1 : ℝ) / (2 * (L : ℝ)) < ∑ i ∈ part j₀, μ i := by
    by_contra hall; push Not at hall
    have hsum : ∑ i ∈ S₀, μ i ≤ 1 / 2 := by
      rw [← hpart_union, Finset.sum_biUnion (fun j₁ _ j₂ _ hne => hpart_disj j₁ j₂ hne)]
      calc
        ∑ j : Fin L, ∑ i ∈ part j, μ i
            ≤ ∑ _j : Fin L, (1 : ℝ) / (2 * (L : ℝ)) := Finset.sum_le_sum (fun j _ => hall j)
        _ = (L : ℝ) * ((1 : ℝ) / (2 * (L : ℝ))) := by simp
        _ = 1 / 2 := by field_simp [ne_of_gt hL_pos]
    linarith
  obtain ⟨j₀, hj₀⟩ := hex_j
  have hcard_gt : (n : ℝ) / (4 * (L : ℝ)) < ((part j₀).card : ℝ) := by
    have hup : ∑ i ∈ part j₀, μ i ≤ ((part j₀).card : ℝ) * (2 / (n : ℝ)) := by
      calc
        ∑ i ∈ part j₀, μ i ≤ ∑ _i ∈ part j₀, (2 / (n : ℝ)) :=
          Finset.sum_le_sum (fun i _ => hM_le i)
        _ = ((part j₀).card : ℝ) * (2 / (n : ℝ)) := by simp
    have h1 : (1 : ℝ) / (2 * (L : ℝ)) < ((part j₀).card : ℝ) * (2 / (n : ℝ)) :=
      lt_of_lt_of_le hj₀ hup
    have h2 := mul_lt_mul_of_pos_right h1 (show 0 < (n : ℝ) / 2 by positivity)
    have hL2 : (1 : ℝ) / (2 * (L : ℝ)) * ((n : ℝ) / 2) = (n : ℝ) / (4 * (L : ℝ)) := by ring
    have hR2 : ((part j₀).card : ℝ) * (2 / (n : ℝ)) * ((n : ℝ) / 2) = ((part j₀).card : ℝ) := by
      field_simp [ne_of_gt hn_pos]
    linarith
  have hj₀_ne : (part j₀).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty, Finset.card_empty, Nat.cast_zero] at hcard_gt
    have : (0 : ℝ) < (n : ℝ) / (4 * (L : ℝ)) := by positivity
    linarith
  obtain ⟨i₀, hi₀⟩ := hj₀_ne
  have hdeg_i₀ : ((part j₀).card : ℝ) ≤ (deg Γ (ι i₀) : ℝ) + 1 := by
    have hsub : (part j₀).erase i₀ ⊆ Finset.univ.filter (fun j : Fin k => Γ'.Adj i₀ j) := by
      intro j hj
      rw [Finset.mem_erase] at hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ j, (hadj' i₀ j).mpr ⟨hj.1.symm, ?_⟩⟩
      have hi₀_c : c (ι i₀) = q₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₀).1).2
      have hj_c : c (ι j) = q₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj.2).1).2
      have hi₀_col : col i₀ = j₀ := (Finset.mem_filter.mp hi₀).2
      have hj_col : col j = j₀ := (Finset.mem_filter.mp hj.2).2
      exact mixedObj_inter_of_incomp hd2 (fun a => hr (ι a))
        (Metric.mem_closedBall.mpr (by rw [hi₀_c, dist_self]; exact le_of_lt (hr (ι i₀))))
        (Metric.mem_closedBall.mpr (by rw [hj_c, dist_self]; exact le_of_lt (hr (ι j))))
        (fun h => hcol i₀ j h (hi₀_col.trans hj_col.symm))
        (fun h => hcol j i₀ h (hj_col.trans hi₀_col.symm))
    have h1 : ((part j₀).erase i₀).card ≤ deg Γ' i₀ := Finset.card_le_card hsub
    have h2 := Finset.card_erase_add_one hi₀
    have h3 := hdeg_le i₀
    exact_mod_cast (by omega : (part j₀).card ≤ deg Γ (ι i₀) + 1)
  have hp_pos : 0 < μ.measure ({i₀} : Finset (Fin k)) :=
    μ.measure_pos_of_nonempty (Finset.singleton_nonempty i₀)
  have hp_eq : μ.measure ({i₀} : Finset (Fin k)) = μ i₀ := by simp [ProbMeasure.measure]
  have hp_le_half : μ i₀ ≤ 1 / 2 := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2n : 2 / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
    exact (hM_le i₀).trans h2n
  have hq_eq : μ.measure (({i₀} : Finset (Fin k))ᶜ) = 1 - μ i₀ := by
    rw [μ.measure_compl, hp_eq]
  have hq_ge_half : 1 / 2 ≤ 1 - μ i₀ := by linarith
  have hq_pos : 0 < μ.measure (({i₀} : Finset (Fin k))ᶜ) := by linarith
  have hf0_unit : IsUnitEmbedding μ (cutIndicator μ {i₀}) := by
    refine ⟨isCentred_embed1D μ _ (cutIndicator1D_centred μ {i₀} hp_pos hq_pos), ?_⟩
    rw [cutIndicator, normSq_embed1D]
    exact cutIndicator1D_normSq μ {i₀} hp_pos hq_pos
  let y : Fin k → ℝ := fun i => 2 * vecNormSq (cutIndicator μ {i₀} i)
  have hy_feas : IsFeasibleDualPair Γ' (cutIndicator μ {i₀}) y := by
    refine ⟨fun i => mul_nonneg (by norm_num) (vecNormSq_nonneg _), fun i j _ => ?_⟩
    dsimp only [y]
    unfold sqDist vecNormSq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t _
    nlinarith [sq_nonneg (cutIndicator μ {i₀} i t + cutIndicator μ {i₀} j t)]
  have hcost := (gammaInfty_le_of_unit G' μ (vertexCostCapacities G' w_sub hw_sub) hf0_unit).trans
    (embedCost_le_two_dualPair hbi'.adj_of_arc hw_sub hy_feas)
  have hi0_norm : vecNormSq (cutIndicator μ {i₀} i₀) = (1 - μ i₀) / μ i₀ := by
    rw [cutIndicator, vecNormSq_embed1D μ.pos_n]
    simp only [cutIndicator1D, Finset.mem_singleton, ↓reduceIte, hp_eq, hq_eq]
    exact Real.sq_sqrt (div_nonneg (by linarith) (le_of_lt (μ.pos i₀)))
  have hother_norm : ∀ i : Fin k, i ≠ i₀ →
      vecNormSq (cutIndicator μ {i₀} i) = μ i₀ / (1 - μ i₀) := by
    intro i hi
    rw [cutIndicator, vecNormSq_embed1D μ.pos_n]
    simp only [cutIndicator1D, Finset.mem_singleton, hi, ↓reduceIte, neg_sq, hp_eq, hq_eq]
    exact Real.sq_sqrt (div_nonneg (le_of_lt (μ.pos i₀)) (by linarith))
  have hterm0 : w_sub i₀ * y i₀ ≤
      8 * (L : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
    dsimp only [w_sub, y]
    rw [hi0_norm]
    have hge : (n : ℝ) / (4 * (L : ℝ)) ≤ (deg Γ (ι i₀) : ℝ) + 1 := by linarith
    have hexp : -(2 : ℝ) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hd_pos)
    have hw0 : ((deg Γ (ι i₀) : ℝ) + 1) ^ (-(2 : ℝ) / d) ≤
        4 * (L : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (-(2 : ℝ) / d) := by
      have h1 : ((deg Γ (ι i₀) : ℝ) + 1) ^ (-(2 : ℝ) / d) ≤
          ((n : ℝ) / (4 * (L : ℝ))) ^ (-(2 : ℝ) / d) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hge hexp
      have h2 : ((n : ℝ) / (4 * (L : ℝ))) ^ (-(2 : ℝ) / d) =
          (4 : ℝ) ^ ((2 : ℝ) / d) * (L : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (-(2 : ℝ) / d) := by
        rw [Real.div_rpow (le_of_lt hn_pos) (by positivity),
          show -(2 : ℝ) / d = -((2 : ℝ) / d) by ring,
          Real.rpow_neg (by positivity : 0 ≤ 4 * (L : ℝ)), div_inv_eq_mul,
          Real.mul_rpow (by norm_num) (le_of_lt hL_pos),
          ← show -(2 : ℝ) / d = -((2 : ℝ) / d) by ring]
        ring
      have h4_le : (4 : ℝ) ^ ((2 : ℝ) / d) ≤ 4 := by
        calc
          (4 : ℝ) ^ ((2 : ℝ) / d) ≤ (4 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h2d_le1
          _ = 4 := Real.rpow_one 4
      have h3 := mul_le_mul_of_nonneg_right h4_le
        (by positivity : 0 ≤ (L : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (-(2 : ℝ) / d))
      linarith [h1.trans_eq h2]
    have hcancel : (n : ℝ) * μ i₀ * ((deg Γ (ι i₀) : ℝ) + 1) ^ (-(2 : ℝ) / d) *
        (2 * ((1 - μ i₀) / μ i₀)) =
        2 * (1 - μ i₀) * (n : ℝ) * ((deg Γ (ι i₀) : ℝ) + 1) ^ (-(2 : ℝ) / d) := by
      field_simp [ne_of_gt (μ.pos i₀)]
    rw [hcancel]
    have h1m_le : 1 - μ i₀ ≤ 1 := by linarith [μ.pos i₀]
    have hstep1 : 2 * (1 - μ i₀) * (n : ℝ) * ((deg Γ (ι i₀) : ℝ) + 1) ^ (-(2 : ℝ) / d) ≤
        2 * 1 * (n : ℝ) * (4 * (L : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (-(2 : ℝ) / d)) := by
      have ha : 2 * (1 - μ i₀) * (n : ℝ) ≤ 2 * 1 * (n : ℝ) := by nlinarith
      exact mul_le_mul ha hw0 (Real.rpow_nonneg (by positivity) _) (by positivity)
    have hrpow_n : (n : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / d) = (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
      conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      congr 1; ring
    have hrhs_eq :
        2 * 1 * (n : ℝ) * (4 * (L : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (-(2 : ℝ) / d)) =
        8 * (L : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
      rw [← hrpow_n]; ring
    exact hstep1.trans_eq hrhs_eq
  have hrest : ∑ i ∈ Finset.univ.erase i₀, w_sub i * y i ≤ 8 := by
    have hw_le1 : ∀ i : Fin k, ((deg Γ (ι i) : ℝ) + 1) ^ (-(2 : ℝ) / d) ≤ 1 := by
      intro i
      have hge1 : (1 : ℝ) ≤ (deg Γ (ι i) : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) (deg Γ (ι i))]
      calc
        ((deg Γ (ι i) : ℝ) + 1) ^ (-(2 : ℝ) / d) ≤ ((deg Γ (ι i) : ℝ) + 1) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hge1
            (div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hd_pos))
        _ = 1 := Real.rpow_zero _
    have hμ_div : μ i₀ / (1 - μ i₀) ≤ 4 / (n : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      have hmi := hM_le i₀
      have hhalf : (4 / (n : ℝ)) * (1 / 2) ≤ (4 / (n : ℝ)) * (1 - μ i₀) :=
        mul_le_mul_of_nonneg_left hq_ge_half (by positivity)
      have h2n : (4 / (n : ℝ)) * (1 / 2) = 2 / (n : ℝ) := by ring
      linarith
    calc
      ∑ i ∈ Finset.univ.erase i₀, w_sub i * y i
          ≤ ∑ i ∈ Finset.univ.erase i₀, 8 * μ i := by
            apply Finset.sum_le_sum
            intro i hi
            dsimp only [w_sub, y]
            rw [hother_norm i (Finset.ne_of_mem_erase hi)]
            have h1 : (n : ℝ) * μ i * ((deg Γ (ι i) : ℝ) + 1) ^ (-(2 : ℝ) / d) ≤
                (n : ℝ) * μ i := by
              have := mul_le_mul_of_nonneg_left (hw_le1 i)
                (mul_nonneg (le_of_lt hn_pos) (le_of_lt (μ.pos i)))
              linarith
            have h2 : 2 * (μ i₀ / (1 - μ i₀)) ≤ 8 / (n : ℝ) := by
              have h2mul := mul_le_mul_of_nonneg_left hμ_div (by norm_num : (0 : ℝ) ≤ 2)
              linarith [show 2 * (4 / (n : ℝ)) = 8 / (n : ℝ) by ring]
            have h2_nn : 0 ≤ 2 * (μ i₀ / (1 - μ i₀)) :=
              mul_nonneg (by norm_num) (div_nonneg (le_of_lt (μ.pos i₀)) (by linarith))
            have h3 := mul_le_mul h1 h2 h2_nn
              (mul_nonneg (le_of_lt hn_pos) (le_of_lt (μ.pos i)))
            have h4 : (n : ℝ) * μ i * (8 / (n : ℝ)) = 8 * μ i := by
              field_simp [ne_of_gt hn_pos]
            linarith
      _ = 8 * ∑ i ∈ Finset.univ.erase i₀, μ i := (Finset.mul_sum _ _ _).symm
      _ ≤ 8 * ∑ i : Fin k, μ i :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i₀ _)
                (fun i _ _ => le_of_lt (μ.pos i))) (by norm_num)
      _ = 8 := by rw [μ.sum_eq_one, mul_one]
  set P : ℝ := (L : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d)
  have hP_ge1 : (1 : ℝ) ≤ P :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by exact_mod_cast hL) (by positivity))
      (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) h1m2d_nn)
  have hsum_wy : ∑ i : Fin k, w_sub i * y i ≤ 16 * P := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have ht : w_sub i₀ * y i₀ ≤ 8 * P := by dsimp only [P]; linarith only [hterm0]
    linarith only [ht, hrest, hP_ge1]
  have htwo : 2 * ∑ i : Fin k, w_sub i * y i ≤ 524288 * P := by
    linarith only [hsum_wy, hP_ge1]
  have hgoal_eq : 524288 * P = 524288 * (L : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
    dsimp only [P]; ring
  exact hcost.trans (htwo.trans_eq hgoal_eq)

/-- Hereditary `γ_∞` bound for `L`-nested mixed ball–sphere graphs (`2 ≤ d`, `4 ≤ n`) under
degree-weighted vertex costs `w_sub i = n · μ i · (deg_Γ(ι i) + 1)^{-2/d}`. -/
private theorem mixedBallSphere_nested_hereditary_gammaInfty_le {n k d L : ℕ}
    (hn : 4 ≤ n) (hd2 : 2 ≤ d) (hL : 1 ≤ L)
    {Γ : SimpleGraph (Fin n)}
    {isBall : Fin n → Bool} {c : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    (hr : ∀ v, 0 < r v)
    (hadj : ∀ u v, Γ.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    (hh : HasNestingHeight isBall c r L)
    (ι : Fin k ↪ Fin n) (μ : ProbMeasure k)
    (hμ : ∀ i : Fin k, μ i ≤ 2 * (1 / (n : ℝ))) :
    let w_sub : Fin k → ℝ := fun i => (n : ℝ) * μ i * ((deg Γ (ι i) : ℝ) + 1) ^ (-(2 : ℝ) / d)
    have hw_sub : ∀ i : Fin k, 0 < w_sub i := fun i =>
      mul_pos (mul_pos (by exact_mod_cast (by omega : 0 < n)) (μ.pos i))
        (Real.rpow_pos_of_pos (by positivity) _)
    gammaInfty (bidirectedDigraph (Γ.comap ι)) μ (vertexCostCapacities _ w_sub hw_sub) ≤
      524288 * (L : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
  classical
  have hM_le : ∀ i : Fin k, μ i ≤ 2 / (n : ℝ) := fun i => by
    have hi := hμ i
    rwa [mul_one_div] at hi
  by_cases hfiber : ∀ q₀ : EuclideanSpace ℝ (Fin d),
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => c (ι i) = q₀), μ i) ≤ 1 / 2
  · exact mixedBallSphere_nested_hereditary_gammaInfty_light hn hd2 hL hr hadj hh ι μ hM_le hfiber
  · push Not at hfiber
    obtain ⟨q₀, hq₀⟩ := hfiber
    exact mixedBallSphere_nested_hereditary_gammaInfty_heavy hn hd2 hL hr hadj hh ι μ hM_le hq₀

/-- **Balanced `γ_{5/3}` bound for `L`-nested mixed ball–sphere graphs (`2 ≤ d`, `4 ≤ n`)**:
with degree-weighted vertex costs `w v = (deg_Γ(v) + 1)^{-2/d}` and uniform `π`,
`γ_{5/3}(G, π, w) ≤ 1048576 · L^{2/d} · n^{1 - 2/d}` (ZERO `d`-dependence!). -/
theorem mixedBallSphere_nested_gamma_balanced_le {n m d L : ℕ}
    (hn : 4 ≤ n) (hd2 : 2 ≤ d) (hL : 1 ≤ L)
    {G : Digraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    {isBall : Fin n → Bool} {c : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    (hr : ∀ v, 0 < r v)
    (hadj : ∀ u v, Γ.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    (hh : HasNestingHeight isBall c r L)
    {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) :
    let w : Fin n → ℝ := fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d)
    have hw : ∀ v : Fin n, 0 < w v := fun v =>
      Real.rpow_pos_of_pos (by positivity) _
    gammaKappa G π (vertexCostCapacities G w hw) (5 / 3) ≤
      1048576 * (L : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
  intro w hw
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpi_half : ∀ v : Fin n, π v ≤ 1 / 2 := by
    intro v; rw [hπ v]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
  set lam : ℝ := 524288 * (L : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d)
  have hlam_nn : 0 ≤ lam := by positivity
  have hhered : ∀ (k : ℕ) (ι : Fin k ↪ Fin n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * π (ι i)) →
      gammaInfty (bidirectedDigraph (Γ.comap ι)) μ
        (vertexCostCapacities _
          (fun i => w (ι i) * μ i / π (ι i))
          (fun i => div_pos (mul_pos (hw (ι i)) (μ.pos i)) (π.pos (ι i)))) ≤ lam := by
    intro k ι μ hμ
    have hμ' : ∀ i : Fin k, μ i ≤ 2 * (1 / (n : ℝ)) := fun i => by simpa [hπ (ι i)] using hμ i
    have hsub := mixedBallSphere_nested_hereditary_gammaInfty_le hn hd2 hL hr hadj hh ι μ hμ'
    have hcap_eq :
        vertexCostCapacities (bidirectedDigraph (Γ.comap ι))
          (fun i => w (ι i) * μ i / π (ι i))
          (fun i => div_pos (mul_pos (hw (ι i)) (μ.pos i)) (π.pos (ι i))) =
        vertexCostCapacities (bidirectedDigraph (Γ.comap ι))
          (fun i => (n : ℝ) * μ i * ((deg Γ (ι i) : ℝ) + 1) ^ (-(2 : ℝ) / d))
          (fun i => mul_pos (mul_pos (by exact_mod_cast (by omega : 0 < n)) (μ.pos i))
            (Real.rpow_pos_of_pos (by positivity) _)) := by
      have hfn_eq :
          (fun i : Fin k => w (ι i) * μ i / π (ι i)) =
          (fun i : Fin k => (n : ℝ) * μ i * ((deg Γ (ι i) : ℝ) + 1) ^ (-(2 : ℝ) / d)) := by
        funext i
        dsimp only [w]
        rw [hπ (ι i)]
        field_simp [ne_of_gt hn_pos]
      simp only [vertexCostCapacities]
      congr 1
      funext i
      congr 1
      exact congrFun hfn_eq i
    rw [hcap_eq]
    exact hsub
  have hbal := gamma_balanced_le_two_of_hereditary_gammaInfty hbi π hpi_half hw hlam_nn hhered
  linarith [show 2 * lam = 1048576 * (L : ℝ) ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) by
    dsimp only [lam]; ring]

/-- **Balanced `γ_{5/3}` bound for general ball graphs in `ℝ^d` (`2 ≤ d`, `4 ≤ n`, NO ply bound!)**:
specialization of `mixedBallSphere_nested_gamma_balanced_le` at `L = 1` (since closed balls have
no strict sphere nesting), giving `γ_{5/3}(G, π, (deg + 1)^{-2/d}) ≤ 1048576 · n^{1 - 2/d}`. -/
theorem ballGraph_gamma_balanced_degWeighted_le {n m d : ℕ}
    (hn : 4 ≤ n) (hd2 : 2 ≤ d)
    {G : Digraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (h : IsBallGraph d Γ) {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) :
    let w : Fin n → ℝ := fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d)
    have hw : ∀ v : Fin n, 0 < w v := fun v =>
      Real.rpow_pos_of_pos (by positivity) _
    gammaKappa G π (vertexCostCapacities G w hw) (5 / 3) ≤
      1048576 * (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
  obtain ⟨_, c, r, hr, hadj⟩ := h
  have hadj_mix : ∀ u v, Γ.Adj u v ↔
      u ≠ v ∧ (mixedObj true (c u) (r u) ∩ mixedObj true (c v) (r v)).Nonempty := by
    intro u v
    rw [hadj u v]
    simp only [mixedObj, ↓reduceIte]
    exact and_congr_right fun _ => (closedBall_inter_closedBall_nonempty_iff (hr u) (hr v)).symm
  have hh1 : HasNestingHeight (fun _ => true) c r 1 := by
    intro k f hf
    by_contra hgt; push Not at hgt
    have hlt : (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩ := by change 0 < 1; omega
    have hnest := hf ⟨0, by omega⟩ ⟨1, by omega⟩ hlt
    exact Bool.noConfusion hnest.1
  have hmain := mixedBallSphere_nested_gamma_balanced_le hn hd2 (le_refl 1) hbi hr hadj_mix hh1 hπ
  simpa using hmain

/-- **Reweighted eigenvalue bound for `L`-nested mixed ball–sphere graphs (`4 ≤ d`, NO ply bound)**:
with pure absolute constant `262144` (ZERO `d`-dependence!),
`λ₂*(Γ, μ) ≤ 262144 · L^{2/d} · (M · ∑_v μ(v)(deg_Γ(v) + 1))^{2/d}`. -/
theorem mixedBallSphere_nested_lambda2Star_le {n d L : ℕ} (hd4 : 4 ≤ d) (hL : 1 ≤ L)
    {Γ : SimpleGraph (Fin n)}
    {isBall : Fin n → Bool} {c : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    (hr : ∀ v, 0 < r v)
    (hadj : ∀ u v, Γ.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    (hh : HasNestingHeight isBall c r L)
    (μ : ProbMeasure n) {M : ℝ} (hM : ∀ v : Fin n, μ v ≤ M) :
    lambda2Star Γ μ ≤
      262144 * (L : ℝ) ^ ((2 : ℝ) / d) *
        (M * ∑ v : Fin n, μ v * ((deg Γ v : ℝ) + 1)) ^ ((2 : ℝ) / d) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hM_pos : 0 < M := lt_of_lt_of_le (μ.pos ⟨0, μ.pos_n⟩) (hM ⟨0, μ.pos_n⟩)
  set A : ℝ := ∑ v : Fin n, μ v * ((deg Γ v : ℝ) + 1)
  have hA_ge1 : 1 ≤ A := by
    calc
      (1 : ℝ) = ∑ v : Fin n, μ v * 1 := by simp [μ.sum_eq_one]
      _ ≤ A := Finset.sum_le_sum (fun v _ =>
            mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) (deg Γ v)])
              (le_of_lt (μ.pos v)))
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_ge1
  have hadj_dist : ∀ u v : Fin n, Γ.Adj u v → dist (c u) (c v) ≤ r u + r v := by
    intro u v huv
    obtain ⟨z, hzu, hzv⟩ := ((hadj u v).mp huv).2
    exact (closedBall_inter_closedBall_nonempty_iff (hr u) (hr v)).mp
      ⟨z, mixedObj_subset_closedBall _ _ _ hzu, mixedObj_subset_closedBall _ _ _ hzv⟩
  by_cases hfiber : ∀ q₀ : EuclideanSpace ℝ (Fin d),
      (∑ v ∈ Finset.univ.filter (fun v => c v = q₀), μ v) ≤ 1 / 2
  · apply le_of_forall_pos_le_add
    intro η hη
    set K : ℝ := 262144 * (L : ℝ) ^ ((2 : ℝ) / d) * (M * A) ^ ((2 : ℝ) / d)
    have hK_pos : 0 < K := by positivity
    set ε : ℝ := Real.sqrt (min (1 / 2) (η / (2 * K + η)))
    have hεsq_pos : 0 < min (1 / 2) (η / (2 * K + η)) :=
      lt_min (by norm_num) (div_pos hη (by linarith))
    have hε0 : 0 < ε := Real.sqrt_pos.mpr hεsq_pos
    have hεsq_eq : ε ^ 2 = min (1 / 2) (η / (2 * K + η)) := Real.sq_sqrt (le_of_lt hεsq_pos)
    have hεsq_le_half : ε ^ 2 ≤ 1 / 2 := by rw [hεsq_eq]; exact min_le_left _ _
    have hε1 : ε < 1 := by nlinarith
    have h1e_pos : 0 < 1 - ε ^ 2 := by linarith
    obtain ⟨a', ρ', f, ha'_norm, hρ'_bds, hf_unit, hply_S, hedge⟩ :=
      exists_spherical_cap_embedding' hd1 μ c r hr hadj_dist hfiber hε0 hε1
    let D : Fin n → ℝ := fun v => (deg Γ v : ℝ) + 1
    have hD_pos : ∀ v, 0 < D v := fun v => by dsimp only [D]; positivity
    set Cd : ℝ := 16 * (16 : ℝ) ^ d
    have hCd_pos : 0 < Cd := by positivity
    have hpack : ∑ v : Fin n, (1 / D v) * (ρ' v) ^ d ≤ Cd * (L : ℝ) := by
      have h1 := radialCone_sharp_full ha'_norm
        (fun v => (hρ'_bds v).1) (fun v => le_of_lt (hρ'_bds v).2)
        (w := fun v => 1 / D v) (fun v => le_of_lt (one_div_pos.mpr (hD_pos v)))
        (le_of_lt hL_pos)
        (fun q₀ hq₀ => hply_S (fun v => 1 / D v) (L : ℝ)
          (fun v => le_of_lt (one_div_pos.mpr (hD_pos v)))
          (fun y => mirsky_fractionalPly_mixed hd2 hL hr hadj hh y) q₀ hq₀)
      simpa [Cd] using h1
    set Sden : ℝ := Cd ^ ((2 : ℝ) / d) * (L : ℝ) ^ ((2 : ℝ) / d) * (M * A) ^ ((2 : ℝ) / d)
    have hSden_pos : 0 < Sden := by positivity
    have hpt : ∀ v : Fin n,
        (ρ' v) ^ 2 / Sden ≤
          ((2 : ℝ) / d) * ((ρ' v) ^ d / (D v * Cd * (L : ℝ) * M)) +
          ((2 : ℝ) / d) * (D v / A) + (1 - (4 : ℝ) / d) := by
      intro v
      have ha_nn : 0 ≤ (ρ' v) ^ d / (D v * Cd * (L : ℝ) * M) :=
        div_nonneg (pow_nonneg (le_of_lt (hρ'_bds v).1) d) (by positivity)
      have hb_nn : 0 ≤ D v / A := div_nonneg (le_of_lt (hD_pos v)) (le_of_lt hA_pos)
      have h3 := weighted_amgm_three' hd4 ha_nn hb_nn
      have hlhs :
          ((ρ' v) ^ d / (D v * Cd * (L : ℝ) * M)) ^ ((2 : ℝ) / d) * (D v / A) ^ ((2 : ℝ) / d) =
            (ρ' v) ^ 2 / Sden := by
        have hprod : (ρ' v) ^ d / (D v * Cd * (L : ℝ) * M) * (D v / A) =
            (ρ' v) ^ d / ((Cd * (L : ℝ)) * (M * A)) := by
          field_simp [ne_of_gt (hD_pos v), ne_of_gt hCd_pos, ne_of_gt hL_pos,
            ne_of_gt hM_pos, ne_of_gt hA_pos]
        rw [← Real.mul_rpow ha_nn hb_nn, hprod,
          Real.div_rpow (pow_nonneg (le_of_lt (hρ'_bds v).1) d) (by positivity),
          ← Real.rpow_natCast (ρ' v) d, ← Real.rpow_mul (le_of_lt (hρ'_bds v).1),
          mul_div_cancel₀ 2 (ne_of_gt hd_pos), Real.rpow_two,
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (le_of_lt hCd_pos) (le_of_lt hL_pos)]
      rwa [hlhs] at h3
    have hdiv_le1 : (∑ v : Fin n, μ v * (ρ' v) ^ 2) / Sden ≤ 1 := by
      calc
        (∑ v : Fin n, μ v * (ρ' v) ^ 2) / Sden
            = ∑ v : Fin n, μ v * ((ρ' v) ^ 2 / Sden) := by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun v _ => by ring)
        _ ≤ ∑ v : Fin n, μ v *
              (((2 : ℝ) / d) * ((ρ' v) ^ d / (D v * Cd * (L : ℝ) * M)) +
                ((2 : ℝ) / d) * (D v / A) + (1 - (4 : ℝ) / d)) :=
              Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hpt v) (le_of_lt (μ.pos v)))
        _ = ((2 : ℝ) / d) * ((∑ v : Fin n, μ v * ((1 / D v) * (ρ' v) ^ d)) /
              (Cd * (L : ℝ) * M)) +
            ((2 : ℝ) / d) * ((∑ v : Fin n, μ v * D v) / A) +
            (1 - (4 : ℝ) / d) * (∑ v : Fin n, μ v) := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
              congr 1
              · congr 1
                · rw [Finset.sum_div, Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro v _
                  field_simp [ne_of_gt (hD_pos v), ne_of_gt hCd_pos,
                    ne_of_gt hL_pos, ne_of_gt hM_pos]
                · rw [Finset.sum_div, Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro v _
                  field_simp [ne_of_gt hA_pos]
              · ring
        _ ≤ ((2 : ℝ) / d) * ((M * (Cd * (L : ℝ))) / (Cd * (L : ℝ) * M)) +
            ((2 : ℝ) / d) * (A / A) + (1 - (4 : ℝ) / d) * 1 := by
              rw [μ.sum_eq_one]
              have hterm1 : ∑ v : Fin n, μ v * ((1 / D v) * (ρ' v) ^ d) ≤ M * (Cd * (L : ℝ)) := by
                calc
                  ∑ v : Fin n, μ v * ((1 / D v) * (ρ' v) ^ d)
                      ≤ ∑ v : Fin n, M * ((1 / D v) * (ρ' v) ^ d) :=
                        Finset.sum_le_sum (fun v _ =>
                          mul_le_mul_of_nonneg_right (hM v)
                            (mul_nonneg (le_of_lt (one_div_pos.mpr (hD_pos v)))
                              (pow_nonneg (le_of_lt (hρ'_bds v).1) d)))
                  _ = M * ∑ v : Fin n, (1 / D v) * (ρ' v) ^ d := (Finset.mul_sum _ _ _).symm
                  _ ≤ M * (Cd * (L : ℝ)) := mul_le_mul_of_nonneg_left hpack (le_of_lt hM_pos)
              have hdiv1 := div_le_div_of_nonneg_right hterm1
                (by positivity : 0 ≤ Cd * (L : ℝ) * M)
              have hmul1 := mul_le_mul_of_nonneg_left hdiv1 (by positivity : (0 : ℝ) ≤ 2 / d)
              linarith
        _ = 1 := by
              have hne : Cd * (L : ℝ) * M ≠ 0 := by positivity
              have hf1 : M * (Cd * (L : ℝ)) / (Cd * (L : ℝ) * M) = 1 := by field_simp [hne]
              have hf2 : A / A = 1 := div_self (ne_of_gt hA_pos)
              rw [hf1, hf2]; ring
    have hsum_sq : ∑ v : Fin n, μ v * (ρ' v) ^ 2 ≤ Sden := (div_le_one hSden_pos).mp hdiv_le1
    have hlam := lambda2Star_le_of_unit_edge_bound' hf_unit
      (div_nonneg (by norm_num) (le_of_lt h1e_pos)) (fun v => sq_nonneg (ρ' v)) hedge
    have hCd_le : Cd ^ ((2 : ℝ) / d) ≤ 4096 := sharp_cap_const_rpow_le hd2
    have hSden_le : Sden ≤ 4096 * (L : ℝ) ^ ((2 : ℝ) / d) * (M * A) ^ ((2 : ℝ) / d) := by
      dsimp only [Sden]
      have hnn : 0 ≤ (L : ℝ) ^ ((2 : ℝ) / d) * (M * A) ^ ((2 : ℝ) / d) := by positivity
      have := mul_le_mul_of_nonneg_right hCd_le hnn
      linarith [show Cd ^ ((2 : ℝ) / d) * (L : ℝ) ^ ((2 : ℝ) / d) * (M * A) ^ ((2 : ℝ) / d) =
        Cd ^ ((2 : ℝ) / d) * ((L : ℝ) ^ ((2 : ℝ) / d) * (M * A) ^ ((2 : ℝ) / d)) by ring]
    have hstep : lambda2Star Γ μ ≤ K / (1 - ε ^ 2) := by
      have h1 : lambda2Star Γ μ ≤
          (8 / (1 - ε ^ 2)) * (4096 * (L : ℝ) ^ ((2 : ℝ) / d) * (M * A) ^ ((2 : ℝ) / d)) :=
        hlam.trans (mul_le_mul_of_nonneg_left (hsum_sq.trans hSden_le) (by positivity))
      have h2 : (8 / (1 - ε ^ 2)) * (4096 * (L : ℝ) ^ ((2 : ℝ) / d) * (M * A) ^ ((2 : ℝ) / d)) ≤
          K / (1 - ε ^ 2) := by
        dsimp only [K]
        have hnn : 0 ≤ (L : ℝ) ^ ((2 : ℝ) / d) * (M * A) ^ ((2 : ℝ) / d) / (1 - ε ^ 2) := by
          positivity
        linarith [show (8 / (1 - ε ^ 2)) *
            (4096 * (L : ℝ) ^ ((2 : ℝ) / d) * (M * A) ^ ((2 : ℝ) / d)) =
            32768 * ((L : ℝ) ^ ((2 : ℝ) / d) * (M * A) ^ ((2 : ℝ) / d) / (1 - ε ^ 2)) by ring,
          show 262144 * (L : ℝ) ^ ((2 : ℝ) / d) * (M * A) ^ ((2 : ℝ) / d) / (1 - ε ^ 2) =
            262144 * ((L : ℝ) ^ ((2 : ℝ) / d) * (M * A) ^ ((2 : ℝ) / d) / (1 - ε ^ 2)) by ring]
      exact h1.trans h2
    have hgap : K / (1 - ε ^ 2) ≤ K + η := by
      rw [div_le_iff₀ h1e_pos]
      have hε_bound : ε ^ 2 ≤ η / (2 * K + η) := by rw [hεsq_eq]; exact min_le_right _ _
      have h1 : ε ^ 2 * (2 * K + η) ≤ η := (le_div_iff₀ (by linarith)).mp hε_bound
      nlinarith
    exact hstep.trans hgap
  · -- Heavy center fiber `S₀`: Cauchy-Schwarz + `mirsky_fractionalPly_mixed` gives `1/4 < L M A`.
    push Not at hfiber
    obtain ⟨q₀, hq₀⟩ := hfiber
    let S₀ : Finset (Fin n) := Finset.univ.filter (fun v => c v = q₀)
    have hS₀_sub : S₀ ⊆ Finset.univ.filter (fun v => dist q₀ (c v) < r v) := by
      intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ v, ?_⟩
      rw [hv.2, dist_self]
      exact hr v
    have hply_S₀ : (∑ v ∈ S₀, (1 : ℝ) / ((deg Γ v : ℝ) + 1)) ≤ (L : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hS₀_sub (fun v _ _ => by positivity)).trans
        (mirsky_fractionalPly_mixed hd2 hL hr hadj hh q₀)
    have hcs : (∑ v ∈ S₀, μ v) ^ 2 ≤
        (∑ v ∈ S₀, μ v / ((deg Γ v : ℝ) + 1)) * (∑ v ∈ S₀, μ v * ((deg Γ v : ℝ) + 1)) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq S₀
        (fun v => Real.sqrt (μ v / ((deg Γ v : ℝ) + 1)))
        (fun v => Real.sqrt (μ v * ((deg Γ v : ℝ) + 1)))
      have hlhs : ∑ v ∈ S₀, Real.sqrt (μ v / ((deg Γ v : ℝ) + 1)) *
          Real.sqrt (μ v * ((deg Γ v : ℝ) + 1)) = ∑ v ∈ S₀, μ v := by
        apply Finset.sum_congr rfl
        intro v _
        have hD_pos : (0 : ℝ) < (deg Γ v : ℝ) + 1 := by positivity
        rw [← Real.sqrt_mul (div_nonneg (le_of_lt (μ.pos v)) (le_of_lt hD_pos))]
        have hmul : μ v / ((deg Γ v : ℝ) + 1) * (μ v * ((deg Γ v : ℝ) + 1)) = (μ v) ^ 2 := by
          field_simp [ne_of_gt hD_pos]
        rw [hmul, Real.sqrt_sq (le_of_lt (μ.pos v))]
      have hr1 : ∑ v ∈ S₀, (Real.sqrt (μ v / ((deg Γ v : ℝ) + 1))) ^ 2 =
          ∑ v ∈ S₀, μ v / ((deg Γ v : ℝ) + 1) :=
        Finset.sum_congr rfl (fun v _ =>
          Real.sq_sqrt (div_nonneg (le_of_lt (μ.pos v)) (by positivity)))
      have hr2 : ∑ v ∈ S₀, (Real.sqrt (μ v * ((deg Γ v : ℝ) + 1))) ^ 2 =
          ∑ v ∈ S₀, μ v * ((deg Γ v : ℝ) + 1) :=
        Finset.sum_congr rfl (fun v _ =>
          Real.sq_sqrt (mul_nonneg (le_of_lt (μ.pos v)) (by positivity)))
      rwa [hlhs, hr1, hr2] at h1
    have hfac1 : ∑ v ∈ S₀, μ v / ((deg Γ v : ℝ) + 1) ≤ M * (L : ℝ) := by
      calc
        ∑ v ∈ S₀, μ v / ((deg Γ v : ℝ) + 1)
            ≤ ∑ v ∈ S₀, M * ((1 : ℝ) / ((deg Γ v : ℝ) + 1)) :=
              Finset.sum_le_sum (fun v _ => by
                rw [mul_one_div]
                exact div_le_div_of_nonneg_right (hM v) (by positivity))
        _ = M * ∑ v ∈ S₀, (1 : ℝ) / ((deg Γ v : ℝ) + 1) := (Finset.mul_sum _ _ _).symm
        _ ≤ M * (L : ℝ) := mul_le_mul_of_nonneg_left hply_S₀ (le_of_lt hM_pos)
    have hfac2 : ∑ v ∈ S₀, μ v * ((deg Γ v : ℝ) + 1) ≤ A :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S₀)
        (fun v _ _ => mul_nonneg (le_of_lt (μ.pos v)) (by positivity))
    have hLMA_gt : 1 / 4 < (L : ℝ) * (M * A) := by
      have hsq_gt : 1 / 4 < (∑ v ∈ S₀, μ v) ^ 2 := by
        have hnn : 0 ≤ ∑ v ∈ S₀, μ v := Finset.sum_nonneg (fun v _ => le_of_lt (μ.pos v))
        nlinarith
      have hprod := mul_le_mul hfac1 hfac2
        (Finset.sum_nonneg (fun v _ => mul_nonneg (le_of_lt (μ.pos v)) (by positivity)))
        (by positivity)
      linarith [hsq_gt.trans_le (hcs.trans hprod)]
    have h2d_le1 : (2 : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd2)
    have hrpow_ge : 1 / 4 ≤ ((L : ℝ) * (M * A)) ^ ((2 : ℝ) / d) := by
      calc
        (1 / 4 : ℝ) = (1 / 4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 4 : ℝ) ^ ((2 : ℝ) / d) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h2d_le1
        _ ≤ ((L : ℝ) * (M * A)) ^ ((2 : ℝ) / d) :=
            Real.rpow_le_rpow (by norm_num) (le_of_lt hLMA_gt) (by positivity)
    rw [Real.mul_rpow (le_of_lt hL_pos) (by positivity)] at hrpow_ge
    calc
      lambda2Star Γ μ ≤ 2 := lambda2Star_le_two Γ μ
      _ ≤ 262144 * (L : ℝ) ^ ((2 : ℝ) / d) * (M * A) ^ ((2 : ℝ) / d) := by linarith

/-- **Balanced vertex separator for `L`-nested mixed ball–sphere graphs (`4 ≤ d`, NO ply bound!)**
from `DirectedCutInput.accepts` at uniform `π`, `c = vertexCapacities G π`, `κ = 5/3`:
ZERO `d`-dependence in the leading constant! -/
theorem accepts_mixedBallSphere_nested_separator (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    {d L : ℕ} (hd4 : 4 ≤ d) (hL : 1 ≤ L)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    {isBall : Fin x.1.n → Bool} {c : Fin x.1.n → EuclideanSpace ℝ (Fin d)}
    {r : Fin x.1.n → ℝ} (hr : ∀ v, 0 < r v)
    (hadj : ∀ u v, Γ.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    (hh : HasNestingHeight isBall c r L)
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
        2048 * cutExpansionConst * (L : ℝ) ^ ((1 : ℝ) / d) *
          Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) *
          ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) +
          cutExpansionConst * x.1.δ := by
  classical
  dsimp only
  set G := x.1.toDigraph
  set π := x.1.toMeasure x.2
  set S : Finset (Fin x.1.n) := Output.cutSet y
  have hn2 : 2 ≤ x.1.n := x.2.n_ge_two
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by exact_mod_cast (by omega : 0 < x.1.n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hpi_half : ∀ v : Fin x.1.n, π v ≤ 1 / 2 := by
    intro v; rw [hπ v]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn2)
  have hhered : ∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * π (ι i)) →
      lambda2Star (Γ.comap ι) μ ≤
        524288 * (L : ℝ) ^ ((2 : ℝ) / d) *
          ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d) := by
    intro k ι μ hμ
    have hM : ∀ i : Fin k, μ i ≤ 2 / (x.1.n : ℝ) := by
      intro i; have hi := hμ i; rw [hπ (ι i), mul_one_div] at hi; exact hi
    have hadj' : ∀ i j : Fin k, (Γ.comap ι).Adj i j ↔
        i ≠ j ∧ (mixedObj (isBall (ι i)) (c (ι i)) (r (ι i)) ∩
          mixedObj (isBall (ι j)) (c (ι j)) (r (ι j))).Nonempty := by
      intro i j
      change Γ.Adj (ι i) (ι j) ↔ _
      rw [hadj (ι i) (ι j), ι.injective.ne_iff]
    have hbase := mixedBallSphere_nested_lambda2Star_le hd4 hL (fun i => hr (ι i))
      hadj' (hh.comap ι) μ hM
    have hdeg_le : ∀ i : Fin k, (deg (Γ.comap ι) i : ℝ) ≤ (deg Γ (ι i) : ℝ) := by
      intro i
      have hsub : (Finset.univ.filter (fun j : Fin k => (Γ.comap ι).Adj i j)).image ι ⊆
          Finset.univ.filter (fun u : Fin x.1.n => Γ.Adj (ι i) u) := by
        intro u hu
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ ι.injective] at h1
      exact_mod_cast h1
    have hA_le : ∑ i : Fin k, μ i * ((deg (Γ.comap ι) i : ℝ) + 1) ≤
        (2 / (x.1.n : ℝ)) * (2 * m_undir + (x.1.n : ℝ)) := by
      calc
        ∑ i : Fin k, μ i * ((deg (Γ.comap ι) i : ℝ) + 1)
            ≤ ∑ i : Fin k, (2 / (x.1.n : ℝ)) * ((deg Γ (ι i) : ℝ) + 1) :=
              Finset.sum_le_sum (fun i _ =>
                mul_le_mul (hM i) (by linarith [hdeg_le i]) (by positivity) (by positivity))
        _ = (2 / (x.1.n : ℝ)) * ∑ i : Fin k, ((deg Γ (ι i) : ℝ) + 1) :=
              (Finset.mul_sum _ _ _).symm
        _ = (2 / (x.1.n : ℝ)) * ∑ v ∈ Finset.univ.image ι, ((deg Γ v : ℝ) + 1) := by
              rw [Finset.sum_image (fun a _ b _ h => ι.injective h)]
        _ ≤ (2 / (x.1.n : ℝ)) * ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun v _ _ => by positivity)) (by positivity)
        _ ≤ (2 / (x.1.n : ℝ)) * (2 * m_undir + (x.1.n : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_one]
              linarith
    have hMA_le : (2 / (x.1.n : ℝ)) * ∑ i : Fin k, μ i * ((deg (Γ.comap ι) i : ℝ) + 1) ≤
        4 * ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) := by
      calc
        (2 / (x.1.n : ℝ)) * ∑ i : Fin k, μ i * ((deg (Γ.comap ι) i : ℝ) + 1)
            ≤ (2 / (x.1.n : ℝ)) * ((2 / (x.1.n : ℝ)) * (2 * m_undir + (x.1.n : ℝ))) :=
              mul_le_mul_of_nonneg_left hA_le (by positivity)
        _ = 4 * ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) := by ring
    have hpow_le :
        ((2 / (x.1.n : ℝ)) * ∑ i : Fin k, μ i * ((deg (Γ.comap ι) i : ℝ) + 1)) ^ ((2 : ℝ) / d) ≤
          2 * ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d) := by
      have h1 := Real.rpow_le_rpow
        (mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ =>
          mul_nonneg (le_of_lt (μ.pos i)) (by positivity)))) hMA_le
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) / d)
      have h2 : (4 * ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2)) ^ ((2 : ℝ) / d) =
          (4 : ℝ) ^ ((2 : ℝ) / d) *
            ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d) :=
        Real.mul_rpow (by norm_num) (by positivity)
      rw [h2] at h1
      have h4_le : (4 : ℝ) ^ ((2 : ℝ) / d) ≤ 2 := by
        have h2d : (2 : ℝ) / d ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hd_pos (by norm_num)]
          have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
          linarith
        calc
          (4 : ℝ) ^ ((2 : ℝ) / d) ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h2d
          _ = Real.sqrt 4 := (Real.sqrt_eq_rpow 4).symm
          _ = 2 := by norm_num
      exact h1.trans (mul_le_mul_of_nonneg_right h4_le (Real.rpow_nonneg (by positivity) _))
    have hmul := mul_le_mul_of_nonneg_left hpow_le
      (by positivity : 0 ≤ 262144 * (L : ℝ) ^ ((2 : ℝ) / d))
    exact hbase.trans (by linarith)
  obtain ⟨hbal, hexp⟩ := DirectedCutInput.accepts_undirected_of_hereditary_lambda2Star
    x y hacc hbi hc hpi_half hk hκ (by positivity) hhered
  have hXi_le : ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤
      2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ)) := by
    rw [shadowGraph_vertexCapacities_bidirected hbi π]
    have hedge' : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤
        2 * (m_undir / (x.1.n : ℝ)) * (x.1.n : ℝ) := by
      have heq : 2 * (m_undir / (x.1.n : ℝ)) * (x.1.n : ℝ) = 2 * m_undir := by
        field_simp [ne_of_gt hn_pos]
      linarith
    have h1 := ballEntropyProfile_uniform_le_two_add_log hn2 hπ Γ (by positivity) hedge'
    have harg : 1 + 2 * (m_undir / (x.1.n : ℝ)) = 1 + 2 * m_undir / (x.1.n : ℝ) := by ring
    rwa [harg] at h1
  set B : ℝ := 2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    have hnn : 0 ≤ 2 * m_undir / (x.1.n : ℝ) := by positivity
    have h1 : 0 ≤ Real.log (1 + 2 * m_undir / (x.1.n : ℝ)) := Real.log_nonneg (by linarith)
    linarith
  have hsqrt :
      Real.sqrt (524288 * (L : ℝ) ^ ((2 : ℝ) / d) *
          ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) ≤
        1024 * (L : ℝ) ^ ((1 : ℝ) / d) * Real.sqrt B *
          ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) := by
    have hprod :
        524288 * (L : ℝ) ^ ((2 : ℝ) / d) *
            ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d) *
            ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤
          1048576 * B * (L : ℝ) ^ ((2 : ℝ) / d) *
            ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d) := by
      have h1 := mul_le_mul_of_nonneg_left hXi_le (by positivity :
        0 ≤ 524288 * (L : ℝ) ^ ((2 : ℝ) / d) *
          ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d))
      have hnn : 0 ≤ B * (L : ℝ) ^ ((2 : ℝ) / d) *
          ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d) := by positivity
      linarith
    have hL_sq : Real.sqrt ((L : ℝ) ^ ((2 : ℝ) / d)) = (L : ℝ) ^ ((1 : ℝ) / d) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hL_pos)]
      congr 1; ring
    have hR_sq : Real.sqrt (((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d)) =
        ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    calc
      Real.sqrt (524288 * (L : ℝ) ^ ((2 : ℝ) / d) *
          ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π)))
          ≤ Real.sqrt (1048576 * B * (L : ℝ) ^ ((2 : ℝ) / d) *
              ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d)) :=
            Real.sqrt_le_sqrt hprod
      _ = Real.sqrt (1048576 * B * (L : ℝ) ^ ((2 : ℝ) / d)) *
            Real.sqrt (((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d)) :=
            Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (1048576 * B) * Real.sqrt ((L : ℝ) ^ ((2 : ℝ) / d)) *
            Real.sqrt (((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d)) := by
            rw [Real.sqrt_mul (by positivity)]
      _ = 1024 * (L : ℝ) ^ ((1 : ℝ) / d) * Real.sqrt B *
            ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 1048576 = 1024 by
              rw [show (1048576 : ℝ) = 1024 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num),
              hL_sq, hR_sq]
            ring
  refine ⟨hbal, ?_⟩
  have hc_nn : 0 ≤ cutExpansionConst := by norm_num [cutExpansionConst]
  have hmul := mul_le_mul_of_nonneg_left hsqrt (by linarith : 0 ≤ 2 * cutExpansionConst)
  linarith

/-- Near-linear word-RAM balanced vertex separator guarantee for `tDirectedSpectralCut` on
`L`-nested mixed ball–sphere graphs in `ℝ^d` (`4 ≤ d`, NO ply bound, ZERO `d`-dependence in the
leading constant). -/
theorem tDirectedSpectralCut_mixedBallSphere_nested_separator (a : ℕ)
    (h : TDirectedSpectralCut a) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {d L : ℕ}, 4 ≤ d → 1 ≤ L → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        ∀ {isBall : Fin x.1.n → Bool} {c : Fin x.1.n → EuclideanSpace ℝ (Fin d)}
          {r : Fin x.1.n → ℝ}, (∀ v, 0 < r v) →
          (∀ u v, Γ.Adj u v ↔ u ≠ v ∧
            (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty) →
          HasNestingHeight isBall c r L →
          ∀ {m_undir : ℝ}, 0 ≤ m_undir →
            (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
            (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
            x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
            x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
            3 / (5 * cutBalanceConst) ≤
                min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                  ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
              directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
                2048 * cutExpansionConst * (L : ℝ) ^ ((1 : ℝ) / d) *
                  Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) *
                  ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) +
                  cutExpansionConst * x.1.δ) a :=
  h.mono fun x y hacc =>
    ⟨hacc, fun {_ _} hd4 hL {_} hbi {_ _ _} hr hadj hh {_} hm_nn hedge hπ hc hk hκ =>
      accepts_mixedBallSphere_nested_separator x y hacc hd4 hL hbi hr hadj hh
        hm_nn hedge hπ hc hk hκ⟩

/-! ### Part 5: Jordan Sphere Separation & Geometric-Growth Sequence Lemma -/

/-- **Jordan sphere separation (`2 ≤ d`)**: in a mixed ball–sphere graph, for any sphere vertex
`v` (`isBall v = false`), there is NO edge between its strictly nested interior
`{u | NestLT isBall c r u v}` and its non-adjacent exterior
`{w | w ≠ v ∧ ¬ Γ.Adj w v ∧ ¬ NestLT isBall c r w v}`. -/
theorem sphere_closedNbhd_separates {n d : ℕ} (hd2 : 2 ≤ d)
    {Γ : SimpleGraph (Fin n)}
    {isBall : Fin n → Bool} {c : Fin n → EuclideanSpace ℝ (Fin d)} {r : Fin n → ℝ}
    (hr : ∀ v, 0 < r v)
    (hadj : ∀ u v, Γ.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    {v u w : Fin n} (hv_sph : isBall v = false)
    (hu_in : NestLT isBall c r u v)
    (hw_ne : w ≠ v) (hw_nadj : ¬ Γ.Adj w v) (hw_nout : ¬ NestLT isBall c r w v) :
    ¬ Γ.Adj u w := by
  have hd1 : 1 ≤ d := by omega
  intro huw
  obtain ⟨z, hzu, hzw⟩ := ((hadj u w).mp huw).2
  have hz_ball_v : dist z (c v) < r v :=
    Metric.mem_ball.mp (hu_in.2 (mixedObj_subset_closedBall _ _ _ hzu))
  have hz_closed_w : dist z (c w) ≤ r w :=
    Metric.mem_closedBall.mp (mixedObj_subset_closedBall _ _ _ hzw)
  have hdist_le : dist (c w) (c v) ≤ r w + r v := by
    calc
      dist (c w) (c v) ≤ dist (c w) z + dist z (c v) := dist_triangle (c w) z (c v)
      _ = dist z (c w) + dist z (c v) := by rw [dist_comm (c w) z]
      _ ≤ r w + r v := by linarith
  have hrv_le : r v ≤ dist (c w) (c v) + r w := by
    by_contra hlt; push Not at hlt
    exact hw_nout ⟨hv_sph, (closedBall_subset_ball_iff hd1 (hr w)).mpr hlt⟩
  have hinter : (mixedObj (isBall w) (c w) (r w) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty := by
    cases hbw : isBall w with
    | true =>
      simp only [mixedObj, ↓reduceIte, hv_sph, Bool.false_eq_true]
      exact closedBall_inter_sphere_nonempty_of_bounds hd1 (hr v) hdist_le hrv_le
    | false =>
      simp only [mixedObj, hv_sph, Bool.false_eq_true, ↓reduceIte]
      have hz_sph_w : dist z (c w) = r w :=
        Metric.mem_sphere.mp (by simpa [mixedObj, hbw] using hzw)
      have hrw_le : r w ≤ dist (c w) (c v) + r v := by
        calc
          r w = dist z (c w) := hz_sph_w.symm
          _ ≤ dist z (c v) + dist (c v) (c w) := dist_triangle z (c v) (c w)
          _ = dist (c w) (c v) + dist z (c v) := by rw [dist_comm (c v) (c w)]; ring
          _ ≤ dist (c w) (c v) + r v := by linarith
      exact sphere_inter_sphere_nonempty_of_bounds hd2 (hr w) (hr v) hdist_le hrv_le hrw_le
  exact hw_nadj ((hadj w v).mpr ⟨hw_ne, hinter⟩)

/-- **Geometric-growth sequence lemma**: for any `1 ≤ r`, `1 ≤ M`, and sequence `a : Fin r → ℝ`
with `∀ i, 1 ≤ a i` and `∑ i, a i ≤ M`, there exists `i₀ : Fin r` such that
`a i₀ ≤ ((2 * Real.log M + 2) / r) * ∑_{j ≤ i₀} a j`. -/
theorem seq_geometric_growth_min {r : ℕ} (hr : 1 ≤ r) {M : ℝ} (hM : 1 ≤ M)
    (a : Fin r → ℝ) (ha_ge1 : ∀ i : Fin r, 1 ≤ a i) (hsum : (∑ i : Fin r, a i) ≤ M) :
    ∃ i₀ : Fin r,
      a i₀ ≤ ((2 * Real.log M + 2) / (r : ℝ)) *
        (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val ≤ i₀.val), a j) := by
  classical
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  set θ : ℝ := (2 * Real.log M + 2) / (r : ℝ)
  let pref : Fin r → ℝ := fun i =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val ≤ i.val), a j
  by_cases hθ1 : 1 ≤ θ
  · refine ⟨⟨0, hr⟩, ?_⟩
    have hpref0 : pref ⟨0, hr⟩ = a ⟨0, hr⟩ := by
      dsimp only [pref]
      have hfilt : Finset.univ.filter (fun j : Fin r => j.val ≤ 0) = {⟨0, hr⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_singleton]
    change a ⟨0, hr⟩ ≤ θ * pref ⟨0, hr⟩
    rw [hpref0]
    have ha0 : 0 ≤ a ⟨0, hr⟩ := by linarith [ha_ge1 ⟨0, hr⟩]
    nlinarith
  · push Not at hθ1
    have hlog_nn : 0 ≤ Real.log M := Real.log_nonneg hM
    have hθ_pos : 0 < θ := div_pos (by linarith) hr_pos
    have h1mθ_pos : 0 < 1 - θ := by linarith
    have hr2 : 2 ≤ r := by
      by_contra hlt; push Not at hlt
      have hr_eq1 : r = 1 := by omega
      have hθ_ge2 : 2 ≤ θ := by
        dsimp only [θ]; rw [hr_eq1, Nat.cast_one, div_one]; linarith
      linarith
    by_contra hall; push Not at hall
    have hpref_step : ∀ k (hk : k + 1 < r),
        pref ⟨k, by omega⟩ < (1 - θ) * pref ⟨k + 1, hk⟩ := by
      intro k hk
      have hsplit : pref ⟨k + 1, hk⟩ = pref ⟨k, by omega⟩ + a ⟨k + 1, hk⟩ := by
        dsimp only [pref]
        have hdisj : Disjoint
            (Finset.univ.filter (fun j : Fin r => j.val ≤ k)) {⟨k + 1, hk⟩} := by
          simp only [Finset.disjoint_singleton_right, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hunion : Finset.univ.filter (fun j : Fin r => j.val ≤ k + 1) =
            Finset.univ.filter (fun j : Fin r => j.val ≤ k) ∪ {⟨k + 1, hk⟩} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton]
      have hgt := hall ⟨k + 1, hk⟩
      change θ * pref ⟨k + 1, hk⟩ < a ⟨k + 1, hk⟩ at hgt
      linarith
    have hgeom : ∀ k (hk : k < r),
        pref ⟨0, hr⟩ ≤ (1 - θ) ^ k * pref ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hstep := le_of_lt (hpref_step k hk)
        have hmul := mul_le_mul_of_nonneg_left hstep (pow_nonneg (le_of_lt h1mθ_pos) k)
        have hpow : (1 - θ) ^ k * ((1 - θ) * pref ⟨k + 1, hk⟩) =
            (1 - θ) ^ (k + 1) * pref ⟨k + 1, hk⟩ := by rw [pow_succ]; ring
        linarith
    have hpref0_ge1 : 1 ≤ pref ⟨0, hr⟩ := by
      have hmem : (⟨0, hr⟩ : Fin r) ∈ Finset.univ.filter (fun j : Fin r => j.val ≤ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl 0⟩
      calc
        (1 : ℝ) ≤ a ⟨0, hr⟩ := ha_ge1 ⟨0, hr⟩
        _ ≤ pref ⟨0, hr⟩ :=
          Finset.single_le_sum (fun j _ => by linarith [ha_ge1 j]) hmem
    have hprefr_le : pref ⟨r - 1, by omega⟩ ≤ M := by
      calc
        pref ⟨r - 1, by omega⟩ ≤ ∑ j : Fin r, a j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun j _ _ => by linarith [ha_ge1 j])
        _ ≤ M := hsum
    have h1mθ_exp : 1 - θ ≤ Real.exp (-θ) := by
      linarith [Real.add_one_le_exp (-θ)]
    have hpow_exp : (1 - θ) ^ (r - 1) ≤ Real.exp (-θ * ((r - 1 : ℕ) : ℝ)) := by
      calc
        (1 - θ) ^ (r - 1) ≤ (Real.exp (-θ)) ^ (r - 1) :=
          pow_le_pow_left₀ (le_of_lt h1mθ_pos) h1mθ_exp (r - 1)
        _ = Real.exp (((r - 1 : ℕ) : ℝ) * (-θ)) := (Real.exp_nat_mul (-θ) (r - 1)).symm
        _ = Real.exp (-θ * ((r - 1 : ℕ) : ℝ)) := by congr 1; ring
    have hexp_lt : Real.log M < θ * ((r - 1 : ℕ) : ℝ) := by
      dsimp only [θ]
      have hrm1_eq : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub hr, Nat.cast_one]
      rw [hrm1_eq]
      have hr2_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      have hhalf : (r : ℝ) / 2 ≤ (r : ℝ) - 1 := by linarith
      have h1 : ((2 * Real.log M + 2) / (r : ℝ)) * ((r : ℝ) / 2) = Real.log M + 1 := by
        field_simp [ne_of_gt hr_pos]
      have h2 := mul_le_mul_of_nonneg_left hhalf
        (by positivity : 0 ≤ (2 * Real.log M + 2) / (r : ℝ))
      linarith
    have hcontra : Real.exp (-θ * ((r - 1 : ℕ) : ℝ)) * M < 1 := by
      have hlt : Real.exp (-θ * ((r - 1 : ℕ) : ℝ)) < Real.exp (-Real.log M) :=
        Real.exp_lt_exp.mpr (by linarith)
      have hmul := mul_lt_mul_of_pos_right hlt hM_pos
      rw [Real.exp_neg, Real.exp_log hM_pos, inv_mul_cancel₀ (ne_of_gt hM_pos)] at hmul
      exact hmul
    have hchain := hpref0_ge1.trans (hgeom (r - 1) (by omega))
    have hbound : (1 - θ) ^ (r - 1) * pref ⟨r - 1, by omega⟩ ≤
        Real.exp (-θ * ((r - 1 : ℕ) : ℝ)) * M :=
      mul_le_mul hpow_exp hprefr_le
        (Finset.sum_nonneg (fun j _ => by linarith [ha_ge1 j]))
        (le_of_lt (Real.exp_pos _))
    linarith

/-! ### Part 6: Universal Poset Greedy-Antichain Lemma (ZERO `L`, Pure `Finset`!) -/

section PosetGreedyAntichain

private lemma lowerSet_card_lt {P : Type*} [Fintype P] (lt : P → P → Prop) [DecidableRel lt]
    (hirr : ∀ x, ¬ lt x x) (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    {z x : P} (hzx : lt z x) :
    (Finset.univ.filter (fun w => lt w z)).card <
      (Finset.univ.filter (fun w => lt w x)).card := by
  classical
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun w hw => ?_, fun heq => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact htrans w z x hw hzx
  · have hz_mem : z ∈ Finset.univ.filter (fun w => lt w x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzx⟩
    rw [← heq] at hz_mem
    exact hirr z (Finset.mem_filter.mp hz_mem).2

/-- Greedy antichain selector along a finite strict partial order `(P, lt)`:
`x ∈ R(ω)` iff `ω x = true` and no strict predecessor `z ≺ x` was selected into `R(ω)`. -/
def greedyAntichain {P : Type*} [Fintype P] (lt : P → P → Prop) [DecidableRel lt]
    (hirr : ∀ x, ¬ lt x x) (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    (ω : P → Bool) (x : P) : Bool :=
  ω x && decide (∀ z : {z : P // lt z x}, greedyAntichain lt hirr htrans ω z.1 = false)
termination_by (Finset.univ.filter (fun w => lt w x)).card
decreasing_by all_goals (apply lowerSet_card_lt lt hirr htrans; exact Subtype.property ‹_›)

/-- The "open" event `E_x(ω)`: no strict predecessor `z ≺ x` is in `greedyAntichain ... ω`. -/
def greedyOpen {P : Type*} [Fintype P] (lt : P → P → Prop) [DecidableRel lt]
    (hirr : ∀ x, ¬ lt x x) (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    (ω : P → Bool) (x : P) : Prop :=
  ∀ z : P, lt z x → greedyAntichain lt hirr htrans ω z = false

instance instDecidableGreedyOpen {P : Type*} [Fintype P] (lt : P → P → Prop) [DecidableRel lt]
    (hirr : ∀ x, ¬ lt x x) (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    (ω : P → Bool) (x : P) :
    Decidable (greedyOpen lt hirr htrans ω x) := by
  unfold greedyOpen
  exact Fintype.decidableForallFintype

lemma greedyAntichain_eq_true_iff {P : Type*} [Fintype P] (lt : P → P → Prop) [DecidableRel lt]
    (hirr : ∀ x, ¬ lt x x) (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    (ω : P → Bool) (x : P) :
    greedyAntichain lt hirr htrans ω x = true ↔
      ω x = true ∧ greedyOpen lt hirr htrans ω x := by
  rw [greedyAntichain]
  unfold greedyOpen
  simp only [Bool.and_eq_true, decide_eq_true_eq, Subtype.forall]

lemma greedyAntichain_isAntichain {P : Type*} [Fintype P] (lt : P → P → Prop) [DecidableRel lt]
    (hirr : ∀ x, ¬ lt x x) (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    (ω : P → Bool) {x y : P} (hxy : lt x y) :
    ¬ (greedyAntichain lt hirr htrans ω x = true ∧
       greedyAntichain lt hirr htrans ω y = true) := by
  intro ⟨hx, hy⟩
  have hopen := ((greedyAntichain_eq_true_iff lt hirr htrans ω y).mp hy).2 x hxy
  rw [hx] at hopen
  exact Bool.noConfusion hopen

lemma greedyAntichain_congr_lower {P : Type*} [Fintype P] (lt : P → P → Prop) [DecidableRel lt]
    (hirr : ∀ x, ¬ lt x x) (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    {ω₁ ω₂ : P → Bool} :
    ∀ x : P, (∀ z : P, (z = x ∨ lt z x) → ω₁ z = ω₂ z) →
      greedyAntichain lt hirr htrans ω₁ x = greedyAntichain lt hirr htrans ω₂ x := by
  intro x
  induction hcard : (Finset.univ.filter (fun w => lt w x)).card using Nat.strong_induction_on
    generalizing x with
  | _ m ih =>
    intro hagree
    have hsub : ∀ z : P, lt z x →
        greedyAntichain lt hirr htrans ω₁ z = greedyAntichain lt hirr htrans ω₂ z := by
      intro z hzx
      refine ih _ (hcard ▸ lowerSet_card_lt lt hirr htrans hzx) z rfl ?_
      intro w hw
      rcases hw with rfl | hwz
      · exact hagree w (Or.inr hzx)
      · exact hagree w (Or.inr (htrans w z x hwz hzx))
    cases h1 : greedyAntichain lt hirr htrans ω₁ x <;>
      cases h2 : greedyAntichain lt hirr htrans ω₂ x
    · rfl
    · exfalso
      have ⟨hω2, hop2⟩ := (greedyAntichain_eq_true_iff lt hirr htrans ω₂ x).mp h2
      have h1' : greedyAntichain lt hirr htrans ω₁ x = true :=
        (greedyAntichain_eq_true_iff lt hirr htrans ω₁ x).mpr
          ⟨(hagree x (Or.inl rfl)).trans hω2, fun z hzx => (hsub z hzx).trans (hop2 z hzx)⟩
      rw [h1] at h1'; exact Bool.noConfusion h1'
    · exfalso
      have ⟨hω1, hop1⟩ := (greedyAntichain_eq_true_iff lt hirr htrans ω₁ x).mp h1
      have h2' : greedyAntichain lt hirr htrans ω₂ x = true :=
        (greedyAntichain_eq_true_iff lt hirr htrans ω₂ x).mpr
          ⟨(hagree x (Or.inl rfl)).symm.trans hω1,
            fun z hzx => (hsub z hzx).symm.trans (hop1 z hzx)⟩
      rw [h2] at h2'; exact Bool.noConfusion h2'
    · rfl

lemma greedyOpen_congr_lower {P : Type*} [Fintype P] (lt : P → P → Prop) [DecidableRel lt]
    (hirr : ∀ x, ¬ lt x x) (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    {ω₁ ω₂ : P → Bool} {x : P} (hagree : ∀ z : P, lt z x → ω₁ z = ω₂ z) :
    greedyOpen lt hirr htrans ω₁ x ↔ greedyOpen lt hirr htrans ω₂ x := by
  unfold greedyOpen
  refine forall₂_congr fun z hzx => ?_
  have heq := greedyAntichain_congr_lower lt hirr htrans z fun w hw => by
    rcases hw with rfl | hwz
    · exact hagree w hzx
    · exact hagree w (htrans w z x hwz hzx)
  rw [heq]

/-- Coordinate update on `P → Bool` without dependent-motive inference ambiguity. -/
private def flipAt {P : Type*} [DecidableEq P] (ω : P → Bool) (x : P) (b : Bool) : P → Bool :=
  fun z => if z = x then b else ω z

@[simp] private lemma flipAt_self {P : Type*} [DecidableEq P] (ω : P → Bool) (x : P) (b : Bool) :
    flipAt ω x b x = b := by
  simp [flipAt]

private lemma flipAt_ne {P : Type*} [DecidableEq P] (ω : P → Bool) {x z : P} (b : Bool)
    (h : z ≠ x) : flipAt ω x b z = ω z := by
  simp [flipAt, h]

/-- Product Bernoulli weight on `P → Bool`. -/
def bernoulliWeight {P : Type*} [Fintype P] (p : P → ℝ) (ω : P → Bool) : ℝ :=
  ∏ z : P, if ω z then p z else 1 - p z

lemma bernoulliWeight_nonneg {P : Type*} [Fintype P] {p : P → ℝ}
    (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∀ z, p z ≤ 1) (ω : P → Bool) :
    0 ≤ bernoulliWeight p ω :=
  Finset.prod_nonneg fun z _ => by
    cases ω z
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [hp1 z]
    · simp only [↓reduceIte]; exact hp0 z

lemma sum_bernoulliWeight_eq_one {P : Type*} [Fintype P] [DecidableEq P] (p : P → ℝ) :
    ∑ ω : P → Bool, bernoulliWeight p ω = 1 := by
  classical
  have hprod : ∑ ω : P → Bool, ∏ z : P, (if ω z then p z else 1 - p z) =
      ∏ z : P, ∑ b : Bool, (if b then p z else 1 - p z) := by
    simpa [Fintype.piFinset_univ] using
      (Fintype.prod_sum (fun (z : P) (b : Bool) => if b then p z else 1 - p z)).symm
  unfold bernoulliWeight
  rw [hprod]
  apply Finset.prod_eq_one
  intro z _
  simp

lemma sum_bernoulliWeight_ind_one {P : Type*} [Fintype P] [DecidableEq P]
    (p : P → ℝ) (x : P) (f : (P → Bool) → ℝ)
    (hind : ∀ (ω : P → Bool) (b : Bool), f (flipAt ω x b) = f ω) :
    ∑ ω : P → Bool, bernoulliWeight p ω * (if ω x = true then 1 else 0) * f ω =
      p x * ∑ ω : P → Bool, bernoulliWeight p ω * f ω := by
  classical
  let T : Finset (P → Bool) := Finset.univ.filter (fun ω => ω x = true)
  let F : Finset (P → Bool) := Finset.univ.filter (fun ω => ω x = false)
  have hpart : ∀ g : (P → Bool) → ℝ,
      ∑ ω : P → Bool, g ω = (∑ ω ∈ T, g ω) + (∑ ω ∈ F, g ω) := by
    intro g
    have hdisj : Disjoint T F := by
      rw [Finset.disjoint_left]; intro ω h1 h2
      have ht := (Finset.mem_filter.mp h1).2
      have hf := (Finset.mem_filter.mp h2).2
      rw [ht] at hf; exact Bool.noConfusion hf
    have hunion : T ∪ F = Finset.univ := by
      ext ω; simp only [T, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      cases ω x <;> simp
    rw [← Finset.sum_union hdisj, hunion]
  have hweight_upd : ∀ (ω : P → Bool) (b : Bool),
      bernoulliWeight p (flipAt ω x b) =
        (if b then p x else 1 - p x) *
          ∏ z ∈ Finset.univ.erase x, (if ω z then p z else 1 - p z) := by
    intro ω b
    unfold bernoulliWeight
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
    simp only [flipAt_self]
    congr 1
    apply Finset.prod_congr rfl
    intro z hz
    rw [flipAt_ne ω b (Finset.ne_of_mem_erase hz)]
  have hbij : ∑ ω ∈ F, bernoulliWeight p ω * f ω =
      (1 - p x) * ∑ ω ∈ T, (∏ z ∈ Finset.univ.erase x, (if ω z then p z else 1 - p z)) * f ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun ω _ => flipAt ω x true) ?_ ?_ ?_ ?_
    · intro ω _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, flipAt_self ω x true⟩
    · intro ω₁ h₁ ω₂ h₂ heq
      funext z
      by_cases hzx : z = x
      · subst hzx
        exact (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
      · have h := congrFun heq z
        rwa [flipAt_ne ω₁ true hzx, flipAt_ne ω₂ true hzx] at h
    · intro ω hω
      refine ⟨flipAt ω x false,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, flipAt_self ω x false⟩, ?_⟩
      funext z
      by_cases hzx : z = x
      · subst hzx; rw [flipAt_self, (Finset.mem_filter.mp hω).2]
      · rw [flipAt_ne _ true hzx, flipAt_ne _ false hzx]
    · intro ω hω
      have hω_eq : ω = flipAt ω x false := by
        funext z; by_cases hzx : z = x
        · subst hzx; rw [flipAt_self, (Finset.mem_filter.mp hω).2]
        · rw [flipAt_ne _ false hzx]
      conv_lhs => rw [hω_eq, hweight_upd ω false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hprod_eq : ∏ z ∈ Finset.univ.erase x, (if flipAt ω x true z then p z else 1 - p z) =
          ∏ z ∈ Finset.univ.erase x, (if ω z then p z else 1 - p z) :=
        Finset.prod_congr rfl fun z hz => by rw [flipAt_ne ω true (Finset.ne_of_mem_erase hz)]
      rw [hprod_eq, hind ω true, hind ω false]
      ring
  have hT_eq : ∑ ω ∈ T, bernoulliWeight p ω * f ω =
      p x * ∑ ω ∈ T, (∏ z ∈ Finset.univ.erase x, (if ω z then p z else 1 - p z)) * f ω := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω hω
    have hω_eq : ω = flipAt ω x true := by
      funext z; by_cases hzx : z = x
      · subst hzx; rw [flipAt_self, (Finset.mem_filter.mp hω).2]
      · rw [flipAt_ne _ true hzx]
    conv_lhs => rw [hω_eq, hweight_upd ω true, ← hω_eq]
    simp only [↓reduceIte]; ring
  have hlhs : ∑ ω : P → Bool, bernoulliWeight p ω * (if ω x = true then 1 else 0) * f ω =
      ∑ ω ∈ T, bernoulliWeight p ω * f ω := by
    rw [hpart]
    have h1 : ∑ ω ∈ T, bernoulliWeight p ω * (if ω x = true then 1 else 0) * f ω =
        ∑ ω ∈ T, bernoulliWeight p ω * f ω :=
      Finset.sum_congr rfl fun ω hω => by simp [(Finset.mem_filter.mp hω).2]
    have h2 : ∑ ω ∈ F, bernoulliWeight p ω * (if ω x = true then 1 else 0) * f ω = 0 :=
      Finset.sum_eq_zero fun ω hω => by simp [(Finset.mem_filter.mp hω).2]
    rw [h1, h2, add_zero]
  rw [hlhs, hpart (fun ω => bernoulliWeight p ω * f ω), hT_eq, hbij]
  ring

/-- Marginal probability of selection into `greedyAntichain`:
`ℙ[x ∈ R] = p x * ℙ[E_x]`. -/
lemma sum_bernoulliWeight_greedyAntichain
    {P : Type*} [Fintype P] [DecidableEq P]
    (lt : P → P → Prop) [DecidableRel lt]
    (hirr : ∀ x, ¬ lt x x) (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    (p : P → ℝ) (x : P) :
    ∑ ω : P → Bool, bernoulliWeight p ω *
        (if greedyAntichain lt hirr htrans ω x = true then 1 else 0) =
      p x * ∑ ω : P → Bool, bernoulliWeight p ω *
        (if greedyOpen lt hirr htrans ω x then 1 else 0) := by
  have h1 : ∀ ω : P → Bool,
      (if greedyAntichain lt hirr htrans ω x = true then (1 : ℝ) else 0) =
      (if ω x = true then 1 else 0) * (if greedyOpen lt hirr htrans ω x then 1 else 0) := by
    intro ω
    by_cases hR : greedyAntichain lt hirr htrans ω x = true
    · obtain ⟨hω, hop⟩ := (greedyAntichain_eq_true_iff lt hirr htrans ω x).mp hR
      simp [hR, hω, hop]
    · rw [if_neg hR]
      by_cases hω : ω x = true
      · have hnop : ¬ greedyOpen lt hirr htrans ω x := fun hop =>
          hR ((greedyAntichain_eq_true_iff lt hirr htrans ω x).mpr ⟨hω, hop⟩)
        simp [hω, hnop]
      · simp [hω]
  have hrew : ∑ ω : P → Bool, bernoulliWeight p ω *
        (if greedyAntichain lt hirr htrans ω x = true then (1 : ℝ) else 0) =
      ∑ ω : P → Bool, bernoulliWeight p ω * (if ω x = true then 1 else 0) *
        (if greedyOpen lt hirr htrans ω x then 1 else 0) :=
    Finset.sum_congr rfl fun ω _ => by rw [h1 ω, mul_assoc]
  rw [hrew]
  refine sum_bernoulliWeight_ind_one p x
    (fun ω => if greedyOpen lt hirr htrans ω x then 1 else 0) fun ω b => ?_
  refine if_congr (greedyOpen_congr_lower lt hirr htrans fun z hzx => ?_) rfl rfl
  exact flipAt_ne ω b (fun h => by subst h; exact hirr z hzx)

/-- **Universal Poset Greedy-Antichain Lemma (ZERO `L`, pure `Finset`!)**:
for ANY finite strict partial order `(P, lt)`, probabilities `p : P → [0, 1]`, and ANY
subset `S ⊆ P` such that every `x ∈ S` satisfies
`p x ≤ 1 / |{y ∈ S : ¬ lt y x ∧ ¬ lt x y}|`, we have
`∑ x ∈ S, p x * ℙ[E_x] ≤ 3`! -/
theorem poset_greedy_antichain_downward_exp_le_three
    {P : Type*} [Fintype P] [DecidableEq P]
    (lt : P → P → Prop) [DecidableRel lt]
    (hirr : ∀ x, ¬ lt x x) (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    {p : P → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1)
    (S : Finset P)
    (hp_incomp : ∀ x ∈ S, p x ≤ 1 / ((S.filter (fun y => ¬ lt y x ∧ ¬ lt x y)).card : ℝ)) :
    let q : P → ℝ := fun x =>
      ∑ ω : P → Bool, bernoulliWeight p ω * (if greedyOpen lt hirr htrans ω x then 1 else 0)
    ∑ x ∈ S, p x * q x ≤ 3 := by
  intro q
  let R (ω : P → Bool) (x : P) : ℝ :=
    if greedyAntichain lt hirr htrans ω x = true then 1 else 0
  let r : P → ℝ := fun x => ∑ ω : P → Bool, bernoulliWeight p ω * R ω x
  have hr_eq : ∀ x : P, r x = p x * q x := by
    intro x
    have h1 : ∀ ω : P → Bool, R ω x =
        (if ω x = true then 1 else 0) * (if greedyOpen lt hirr htrans ω x then 1 else 0) := by
      intro ω; dsimp only [R]
      by_cases hR : greedyAntichain lt hirr htrans ω x = true
      · obtain ⟨hω, hop⟩ := (greedyAntichain_eq_true_iff lt hirr htrans ω x).mp hR
        simp [hR, hω, hop]
      · rw [if_neg hR]
        by_cases hω : ω x = true
        · have hnop : ¬ greedyOpen lt hirr htrans ω x := fun hop =>
            hR ((greedyAntichain_eq_true_iff lt hirr htrans ω x).mpr ⟨hω, hop⟩)
          simp [hω, hnop]
        · simp [hω]
    have hrew : r x = ∑ ω : P → Bool, bernoulliWeight p ω *
        (if ω x = true then 1 else 0) * (if greedyOpen lt hirr htrans ω x then 1 else 0) := by
      dsimp only [r]
      apply Finset.sum_congr rfl; intro ω _; rw [h1 ω, mul_assoc]
    rw [hrew]
    refine sum_bernoulliWeight_ind_one p x
      (fun ω => if greedyOpen lt hirr htrans ω x then 1 else 0) fun ω b => ?_
    refine if_congr (greedyOpen_congr_lower lt hirr htrans fun z hzx => ?_) rfl rfl
    exact flipAt_ne ω b (fun h => by subst h; exact hirr z hzx)
  have hpair_le : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ lt x y → ¬ lt y x →
      ∑ ω : P → Bool, bernoulliWeight p ω * (R ω x * R ω y) ≤
        r x / ((S.filter (fun z => ¬ lt z x ∧ ¬ lt x z)).card : ℝ) +
        r y / ((S.filter (fun z => ¬ lt z y ∧ ¬ lt y z)).card : ℝ) := by
    intro x hx y hy hxy hnxy hnyx
    let fxy : (P → Bool) → ℝ := fun ω =>
      if greedyOpen lt hirr htrans ω x ∧ greedyOpen lt hirr htrans ω y then 1 else 0
    have hrew : ∑ ω : P → Bool, bernoulliWeight p ω * (R ω x * R ω y) =
        ∑ ω : P → Bool, bernoulliWeight p ω * (if ω x = true then 1 else 0) *
          ((if ω y = true then 1 else 0) * fxy ω) := by
      apply Finset.sum_congr rfl; intro ω _
      dsimp only [R, fxy]
      by_cases hRx : greedyAntichain lt hirr htrans ω x = true <;>
        by_cases hRy : greedyAntichain lt hirr htrans ω y = true
      · obtain ⟨hωx, hopx⟩ := (greedyAntichain_eq_true_iff lt hirr htrans ω x).mp hRx
        obtain ⟨hωy, hopy⟩ := (greedyAntichain_eq_true_iff lt hirr htrans ω y).mp hRy
        simp [hRx, hRy, hωx, hωy, hopx, hopy]
      · simp only [hRx, hRy, ↓reduceIte, Bool.false_eq_true, mul_zero]
        by_cases hωy : ω y = true
        · have hnopy : ¬ greedyOpen lt hirr htrans ω y := fun h =>
            hRy ((greedyAntichain_eq_true_iff lt hirr htrans ω y).mpr ⟨hωy, h⟩)
          simp [hωy, hnopy]
        · simp [hωy]
      · simp only [hRx, hRy, ↓reduceIte, Bool.false_eq_true, zero_mul, mul_zero]
        by_cases hωx : ω x = true
        · have hnopx : ¬ greedyOpen lt hirr htrans ω x := fun h =>
            hRx ((greedyAntichain_eq_true_iff lt hirr htrans ω x).mpr ⟨hωx, h⟩)
          simp [hωx, hnopx]
        · simp [hωx]
      · simp only [hRx, hRy, ↓reduceIte, Bool.false_eq_true, mul_zero]
        by_cases hωx : ω x = true
        · have hnopx : ¬ greedyOpen lt hirr htrans ω x := fun h =>
            hRx ((greedyAntichain_eq_true_iff lt hirr htrans ω x).mpr ⟨hωx, h⟩)
          simp [hωx, hnopx]
        · simp [hωx]
    have hfact1 : ∑ ω : P → Bool, bernoulliWeight p ω * (if ω x = true then 1 else 0) *
        ((if ω y = true then 1 else 0) * fxy ω) =
        p x * ∑ ω : P → Bool, bernoulliWeight p ω * ((if ω y = true then 1 else 0) * fxy ω) := by
      refine sum_bernoulliWeight_ind_one p x _ fun ω b => ?_
      rw [flipAt_ne ω b hxy.symm]
      congr 1
      refine if_congr (and_congr
        (greedyOpen_congr_lower lt hirr htrans fun z hzx =>
          flipAt_ne ω b (fun h => by subst h; exact hirr z hzx))
        (greedyOpen_congr_lower lt hirr htrans fun z hzy =>
          flipAt_ne ω b (fun h => by subst h; exact hnxy hzy))) rfl rfl
    have hfact2 : ∑ ω : P → Bool, bernoulliWeight p ω * ((if ω y = true then 1 else 0) * fxy ω) =
        p y * ∑ ω : P → Bool, bernoulliWeight p ω * fxy ω := by
      have hassoc : ∀ ω : P → Bool,
          bernoulliWeight p ω * ((if ω y = true then 1 else 0) * fxy ω) =
          bernoulliWeight p ω * (if ω y = true then 1 else 0) * fxy ω := fun ω => by ring
      simp_rw [hassoc]
      refine sum_bernoulliWeight_ind_one p y fxy fun ω b => ?_
      refine if_congr (and_congr
        (greedyOpen_congr_lower lt hirr htrans fun z hzx =>
          flipAt_ne ω b (fun h => by subst h; exact hnyx hzx))
        (greedyOpen_congr_lower lt hirr htrans fun z hzy =>
          flipAt_ne ω b (fun h => by subst h; exact hirr z hzy))) rfl rfl
    set a := ∑ ω : P → Bool, bernoulliWeight p ω * fxy ω
    have ha_le_qx : a ≤ q x := Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (by dsimp only [fxy]; split_ifs <;> first | linarith | tauto)
        (bernoulliWeight_nonneg hp0 hp1 ω)
    have ha_le_qy : a ≤ q y := Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (by dsimp only [fxy]; split_ifs <;> first | linarith | tauto)
        (bernoulliWeight_nonneg hp0 hp1 ω)
    have ha_nn : 0 ≤ a := Finset.sum_nonneg fun ω _ =>
      mul_nonneg (bernoulliWeight_nonneg hp0 hp1 ω) (by dsimp only [fxy]; split_ifs <;> norm_num)
    have hr_nn : ∀ z : P, 0 ≤ r z := fun z => Finset.sum_nonneg fun ω _ =>
      mul_nonneg (bernoulliWeight_nonneg hp0 hp1 ω) (by dsimp only [R]; split_ifs <;> norm_num)
    rw [hrew, hfact1, hfact2]
    rcases le_total (p y) (p x) with hpy_le | hpx_le
    · have h1 : p x * (p y * a) ≤ p x * (p x * q x) := by
        have hya : p y * a ≤ p x * q x := mul_le_mul hpy_le ha_le_qx ha_nn (hp0 x)
        exact mul_le_mul_of_nonneg_left hya (hp0 x)
      have h2 : p x * (p x * q x) ≤ r x / ((S.filter (fun z => ¬ lt z x ∧ ¬ lt x z)).card : ℝ) := by
        rw [← hr_eq x, div_eq_mul_inv, mul_comm (r x), ← one_div]
        exact mul_le_mul_of_nonneg_right (hp_incomp x hx) (hr_nn x)
      have h3 : 0 ≤ r y / ((S.filter (fun z => ¬ lt z y ∧ ¬ lt y z)).card : ℝ) :=
        div_nonneg (hr_nn y) (Nat.cast_nonneg _)
      linarith
    · have h1 : p x * (p y * a) ≤ p y * (p y * q y) := by
        have hxa : p x * a ≤ p y * q y := mul_le_mul hpx_le ha_le_qy ha_nn (hp0 y)
        calc p x * (p y * a) = p y * (p x * a) := by ring
          _ ≤ p y * (p y * q y) := mul_le_mul_of_nonneg_left hxa (hp0 y)
      have h2 : p y * (p y * q y) ≤ r y / ((S.filter (fun z => ¬ lt z y ∧ ¬ lt y z)).card : ℝ) := by
        rw [← hr_eq y, div_eq_mul_inv, mul_comm (r y), ← one_div]
        exact mul_le_mul_of_nonneg_right (hp_incomp y hy) (hr_nn y)
      have h3 : 0 ≤ r x / ((S.filter (fun z => ¬ lt z x ∧ ¬ lt x z)).card : ℝ) :=
        div_nonneg (hr_nn x) (Nat.cast_nonneg _)
      linarith
  let N : (P → Bool) → ℝ := fun ω => ∑ x ∈ S, R ω x
  have hE1 : ∑ ω : P → Bool, bernoulliWeight p ω * N ω = ∑ x ∈ S, r x := by
    dsimp only [N, r]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hE2_le : ∑ ω : P → Bool, bernoulliWeight p ω * (N ω) ^ 2 ≤ 3 * ∑ x ∈ S, r x := by
    have hsq : ∑ ω : P → Bool, bernoulliWeight p ω * (N ω) ^ 2 =
        ∑ x ∈ S, ∑ y ∈ S, ∑ ω : P → Bool, bernoulliWeight p ω * (R ω x * R ω y) := by
      have h1 : ∀ ω : P → Bool, bernoulliWeight p ω * (N ω) ^ 2 =
          ∑ x ∈ S, ∑ y ∈ S, bernoulliWeight p ω * (R ω x * R ω y) := by
        intro ω; dsimp only [N]
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      exact Finset.sum_comm
    rw [hsq]
    have hbound_xy : ∀ x ∈ S, ∀ y ∈ S,
        ∑ ω : P → Bool, bernoulliWeight p ω * (R ω x * R ω y) ≤
          (if x = y then r x else 0) +
          (if ¬ lt y x ∧ ¬ lt x y then
            r x / ((S.filter (fun z => ¬ lt z x ∧ ¬ lt x z)).card : ℝ) +
            r y / ((S.filter (fun z => ¬ lt z y ∧ ¬ lt y z)).card : ℝ) else 0) := by
      intro x hx y hy
      by_cases hxy : x = y
      · subst hxy
        have hsq_R : ∀ ω, R ω x * R ω x = R ω x := fun ω => by dsimp only [R]; split_ifs <;> norm_num
        simp_rw [hsq_R]
        simp only [↓reduceIte, hirr x, not_false_eq_true, and_self]
        have hr_nn : 0 ≤ r x := Finset.sum_nonneg fun ω _ =>
          mul_nonneg (bernoulliWeight_nonneg hp0 hp1 ω) (by dsimp only [R]; split_ifs <;> norm_num)
        have hd_nn : 0 ≤ r x / ((S.filter (fun z => ¬ lt z x ∧ ¬ lt x z)).card : ℝ) :=
          div_nonneg hr_nn (Nat.cast_nonneg _)
        change r x ≤ r x + _
        linarith
      · rw [if_neg hxy, zero_add]
        by_cases hinc : ¬ lt y x ∧ ¬ lt x y
        · rw [if_pos hinc]
          exact hpair_le x hx y hy hxy hinc.2 hinc.1
        · rw [if_neg hinc]
          have hzero : ∀ ω, R ω x * R ω y = 0 := by
            intro ω; dsimp only [R]
            by_cases hRx : greedyAntichain lt hirr htrans ω x = true
            · by_cases hRy : greedyAntichain lt hirr htrans ω y = true
              · exfalso
                by_cases hlt1 : lt y x
                · exact greedyAntichain_isAntichain lt hirr htrans ω hlt1 ⟨hRy, hRx⟩
                · have hlt2 : lt x y := by tauto
                  exact greedyAntichain_isAntichain lt hirr htrans ω hlt2 ⟨hRx, hRy⟩
              · simp [hRx, hRy]
            · simp [hRx]
          simp [hzero]
    have hsum_le :
        ∑ x ∈ S, ∑ y ∈ S, ∑ ω : P → Bool, bernoulliWeight p ω * (R ω x * R ω y) ≤
          (∑ x ∈ S, ∑ y ∈ S, if x = y then r x else 0) +
          (∑ x ∈ S, ∑ y ∈ S, if ¬ lt y x ∧ ¬ lt x y then
            r x / ((S.filter (fun z => ¬ lt z x ∧ ¬ lt x z)).card : ℝ) else 0) +
          (∑ x ∈ S, ∑ y ∈ S, if ¬ lt y x ∧ ¬ lt x y then
            r y / ((S.filter (fun z => ¬ lt z y ∧ ¬ lt y z)).card : ℝ) else 0) := by
      have h1 := Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hbound_xy x hx y hy
      calc _ ≤ ∑ x ∈ S, ∑ y ∈ S, ((if x = y then r x else 0) +
            (if ¬ lt y x ∧ ¬ lt x y then
              r x / ((S.filter (fun z => ¬ lt z x ∧ ¬ lt x z)).card : ℝ) +
              r y / ((S.filter (fun z => ¬ lt z y ∧ ¬ lt y z)).card : ℝ) else 0)) := h1
        _ = _ := by
          simp_rw [Finset.sum_add_distrib]
          have hsplit : ∀ x ∈ S, ∀ y ∈ S,
              (if ¬ lt y x ∧ ¬ lt x y then
                r x / ((S.filter (fun z => ¬ lt z x ∧ ¬ lt x z)).card : ℝ) +
                r y / ((S.filter (fun z => ¬ lt z y ∧ ¬ lt y z)).card : ℝ) else (0 : ℝ)) =
              (if ¬ lt y x ∧ ¬ lt x y then
                r x / ((S.filter (fun z => ¬ lt z x ∧ ¬ lt x z)).card : ℝ) else 0) +
              (if ¬ lt y x ∧ ¬ lt x y then
                r y / ((S.filter (fun z => ¬ lt z y ∧ ¬ lt y z)).card : ℝ) else 0) := by
            intro x _ y _; split_ifs <;> ring
          rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hsplit x hx y hy]
          simp_rw [Finset.sum_add_distrib]
          ring
    have hdiag : ∑ x ∈ S, ∑ y ∈ S, (if x = y then r x else 0) = ∑ x ∈ S, r x := by
      apply Finset.sum_congr rfl; intro x hx
      rw [Finset.sum_ite_eq S x (fun _ => r x), if_pos hx]
    have hterm1 : ∑ x ∈ S, ∑ y ∈ S, (if ¬ lt y x ∧ ¬ lt x y then
        r x / ((S.filter (fun z => ¬ lt z x ∧ ¬ lt x z)).card : ℝ) else 0) = ∑ x ∈ S, r x := by
      apply Finset.sum_congr rfl; intro x hx
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hpos : 0 < (S.filter (fun z => ¬ lt z x ∧ ¬ lt x z)).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hirr x, hirr x⟩⟩
      have hne : ((S.filter (fun z => ¬ lt z x ∧ ¬ lt x z)).card : ℝ) ≠ 0 := by exact_mod_cast (by omega : _ ≠ 0)
      field_simp [hne]
    have hterm2 : ∑ x ∈ S, ∑ y ∈ S, (if ¬ lt y x ∧ ¬ lt x y then
        r y / ((S.filter (fun z => ¬ lt z y ∧ ¬ lt y z)).card : ℝ) else 0) = ∑ y ∈ S, r y := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y hy
      have hsym : ∀ x : P, (¬ lt y x ∧ ¬ lt x y) ↔ (¬ lt x y ∧ ¬ lt y x) := fun _ => and_comm
      simp_rw [hsym]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hpos : 0 < (S.filter (fun z => ¬ lt z y ∧ ¬ lt y z)).card :=
        Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hirr y, hirr y⟩⟩
      have hne : ((S.filter (fun z => ¬ lt z y ∧ ¬ lt y z)).card : ℝ) ≠ 0 := by exact_mod_cast (by omega : _ ≠ 0)
      field_simp [hne]
    linarith
  have hCS : (∑ ω : P → Bool, bernoulliWeight p ω * N ω) ^ 2 ≤
      ∑ ω : P → Bool, bernoulliWeight p ω * (N ω) ^ 2 := by
    have h0 : 0 ≤ ∑ ω : P → Bool, bernoulliWeight p ω *
        (N ω - ∑ ω' : P → Bool, bernoulliWeight p ω' * N ω') ^ 2 :=
      Finset.sum_nonneg fun ω _ =>
        mul_nonneg (bernoulliWeight_nonneg hp0 hp1 ω) (sq_nonneg _)
    set E := ∑ ω' : P → Bool, bernoulliWeight p ω' * N ω'
    have hexp : ∑ ω : P → Bool, bernoulliWeight p ω * (N ω - E) ^ 2 =
        (∑ ω : P → Bool, bernoulliWeight p ω * (N ω) ^ 2) - E ^ 2 := by
      have hstep : ∀ ω : P → Bool, bernoulliWeight p ω * (N ω - E) ^ 2 =
          bernoulliWeight p ω * (N ω) ^ 2 - 2 * E * (bernoulliWeight p ω * N ω) +
          E ^ 2 * bernoulliWeight p ω := fun ω => by ring
      simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_bernoulliWeight_eq_one p]
      dsimp only [E]; ring
    linarith
  have hsum_eq : ∑ x ∈ S, r x = ∑ x ∈ S, p x * q x :=
    Finset.sum_congr rfl fun x _ => hr_eq x
  rw [hE1] at hCS
  have hsq_le : (∑ x ∈ S, r x) ^ 2 ≤ 3 * ∑ x ∈ S, r x := hCS.trans hE2_le
  have hnn : 0 ≤ ∑ x ∈ S, r x := Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun ω _ =>
      mul_nonneg (bernoulliWeight_nonneg hp0 hp1 ω) (by dsimp only [R]; split_ifs <;> norm_num)
  rw [← hsum_eq]
  nlinarith

end PosetGreedyAntichain

/-! ### Part 7A: Unconditional Light-Cap Poset Geometry & Antichain Cap Packing (ZERO `L`!) -/

section UnconditionalLightCapGeometry

/-- Any Euclidean sphere `Metric.sphere c₀ r₀` in `ℝ^d` (`2 ≤ d`, `0 < r₀`) is infinite,
hence we can select pairwise distinct points `p i ∈ Metric.sphere (c i) (r i)` for any finite
family of spheres/balls. -/
lemma exists_distinct_sphere_points {d k : ℕ} (hd2 : 2 ≤ d)
    (c : Fin k → EuclideanSpace ℝ (Fin d)) (r : Fin k → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ p : Fin k → EuclideanSpace ℝ (Fin d),
      Function.Injective p ∧ ∀ i, dist (p i) (c i) = r i := by
  classical
  have hinf : ∀ (c₀ : EuclideanSpace ℝ (Fin d)) (r₀ : ℝ), 0 < r₀ →
      ∀ (S : Finset (EuclideanSpace ℝ (Fin d))),
        ∃ q : EuclideanSpace ℝ (Fin d), dist q c₀ = r₀ ∧ q ∉ S := by
    intro c₀ r₀ hr₀ S
    let e0 : EuclideanSpace ℝ (Fin d) := stdUnit ⟨0, by omega⟩
    let e1 : EuclideanSpace ℝ (Fin d) := stdUnit ⟨1, by omega⟩
    let γ : ℕ → EuclideanSpace ℝ (Fin d) := fun t =>
      c₀ + r₀ • (((1 - ((t : ℝ) ^ 2)) / (1 + ((t : ℝ) ^ 2))) • e0 +
        ((2 * (t : ℝ)) / (1 + ((t : ℝ) ^ 2))) • e1)
    have hγ_sphere : ∀ t : ℕ, dist (γ t) c₀ = r₀ := by
      intro t
      rw [dist_eq_norm]
      have hsub : γ t - c₀ =
          r₀ • (((1 - ((t : ℝ) ^ 2)) / (1 + ((t : ℝ) ^ 2))) • e0 +
            ((2 * (t : ℝ)) / (1 + ((t : ℝ) ^ 2))) • e1) := by dsimp only [γ]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀]
      set a : ℝ := (1 - ((t : ℝ) ^ 2)) / (1 + ((t : ℝ) ^ 2))
      set b : ℝ := (2 * (t : ℝ)) / (1 + ((t : ℝ) ^ 2))
      have hden : 1 + ((t : ℝ) ^ 2) ≠ 0 := by positivity
      have hab : a ^ 2 + b ^ 2 = 1 := by
        dsimp only [a, b]; field_simp [hden]; ring
      have horth : ⟪e0, e1⟫ = 0 := by
        dsimp only [e0, e1, stdUnit]
        rw [PiLp.inner_apply]
        apply Finset.sum_eq_zero; intro j _
        by_cases h0 : j = ⟨0, by omega⟩
        · subst h0; simp [Fin.ext_iff]
        · simp [h0]
      have hnorm_sq : ‖a • e0 + b • e1‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs, stdUnit_norm, stdUnit_norm,
          real_inner_smul_left, real_inner_smul_right, horth]
        linarith
      have hnorm_eq : ‖a • e0 + b • e1‖ = 1 := by nlinarith [norm_nonneg (a • e0 + b • e1)]
      rw [hnorm_eq, mul_one]
    have hγ_inj : Function.Injective γ := by
      intro t₁ t₂ h
      have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z.ofLp ⟨0, by omega⟩) h
      have h0e0 : e0.ofLp ⟨0, by omega⟩ = 1 := by simp [e0, stdUnit]
      have h0e1 : e1.ofLp ⟨0, by omega⟩ = 0 := by simp [e1, stdUnit, Fin.ext_iff]
      simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0e0, h0e1, mul_one, mul_zero,
        add_zero] at hcoord
      have hfrac : (1 - ((t₁ : ℝ) ^ 2)) / (1 + ((t₁ : ℝ) ^ 2)) =
          (1 - ((t₂ : ℝ) ^ 2)) / (1 + ((t₂ : ℝ) ^ 2)) := by
        have h1 : r₀ * ((1 - ((t₁ : ℝ) ^ 2)) / (1 + ((t₁ : ℝ) ^ 2))) =
            r₀ * ((1 - ((t₂ : ℝ) ^ 2)) / (1 + ((t₂ : ℝ) ^ 2))) := by linarith
        exact mul_left_cancel₀ (ne_of_gt hr₀) h1
      have hd1 : 1 + ((t₁ : ℝ) ^ 2) ≠ 0 := by positivity
      have hd2' : 1 + ((t₂ : ℝ) ^ 2) ≠ 0 := by positivity
      have hcross : (1 - ((t₁ : ℝ) ^ 2)) * (1 + ((t₂ : ℝ) ^ 2)) =
          (1 - ((t₂ : ℝ) ^ 2)) * (1 + ((t₁ : ℝ) ^ 2)) :=
        (div_eq_div_iff hd1 hd2').mp hfrac
      have hsq : ((t₁ : ℝ) ^ 2) = ((t₂ : ℝ) ^ 2) := by linarith
      have hreal : (t₁ : ℝ) = (t₂ : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) t₁, Nat.cast_nonneg (α := ℝ) t₂]
      exact_mod_cast hreal
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (S.preimage γ (hγ_inj.injOn))
    exact ⟨γ t, hγ_sphere t, fun hmem => ht (Finset.mem_preimage.mpr hmem)⟩
  induction k with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨p', hp'_inj, hp'_sph⟩ :=
      ih (fun i => c i.castSucc) (fun i => r i.castSucc) (fun i => hr i.castSucc)
    obtain ⟨q, hq_sph, hq_not⟩ := hinf (c (Fin.last m)) (r (Fin.last m)) (hr (Fin.last m))
      (Finset.univ.image p')
    refine ⟨Fin.snoc p' q, ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
        intro hij
      · rfl
      · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, hij.symm⟩) hq_not
      · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, hij⟩) hq_not
      · simp only [Fin.snoc_castSucc] at hij
        exact congrArg Fin.castSucc (hp'_inj hij)
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simpa using hq_sph
      · simpa using hp'_sph i'

/-- North pole `(0, ..., 0, 1) ∈ S^d ⊂ ℝ^{d+1}`. -/
private noncomputable def northPole (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  stdUnit (Fin.last d)

private lemma northPole_norm (d : ℕ) : ‖northPole d‖ = 1 :=
  stdUnit_norm (Fin.last d)

/-- Any spherical cap `(a, ρ)` coming from `stereoProj_mem_ball_iff` strictly excludes the
north pole `northPole d`. -/
private lemma stereoProj_northPole_outside_cap {d : ℕ} (hd : 1 ≤ d)
    {c : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    {a : EuclideanSpace ℝ (Fin (d + 1))} {ρ : ℝ}
    (ha : ‖a‖ = 1) (hρ0 : 0 < ρ) (hρ2 : ρ < 2)
    (hlt : ∀ v : EuclideanSpace ℝ (Fin d), dist v c < r ↔ ‖stereoProj v - a‖ < ρ) :
    ρ < ‖northPole d - a‖ := by
  by_contra hle; push Not at hle
  set aL : ℝ := a.ofLp (Fin.last d)
  have hnp_sq : ‖northPole d - a‖ ^ 2 = 2 - 2 * aL := by
    rw [norm_sub_sq_real, northPole_norm, ha]
    have hinner : ⟪northPole d, a⟫ = aL := by
      dsimp only [northPole, stdUnit, aL]
      rw [PiLp.inner_apply, Finset.sum_eq_single (Fin.last d)]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hinner]; ring
  have hle_sq : 2 - 2 * aL ≤ ρ ^ 2 := by
    rw [← hnp_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  let ah : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d => a.ofLp (Fin.castSucc i))
  have hah_sq : ‖ah‖ ^ 2 + aL ^ 2 = 1 := by
    have h1 : ‖a‖ ^ 2 = 1 := by rw [ha]; norm_num
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc] at h1
    rw [PiLp.norm_sq_eq_of_L2]
    simpa [ah, aL, Real.norm_eq_abs, sq_abs] using h1
  by_cases haL1 : aL = 1
  · have hah0 : ‖ah‖ = 0 := by nlinarith [norm_nonneg ah, hah_sq]
    have ha_eq_np : a = northPole d := by
      have hah_z : ah = 0 := norm_eq_zero.mp hah0
      ext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [northPole, stdUnit, ↓reduceIte]
        exact haL1
      · have h0 : ah.ofLp i = 0 := by rw [hah_z]; rfl
        simpa [ah, northPole, stdUnit, Fin.castSucc_ne_last] using h0
    set R : ℝ := max (‖c‖ + r + 1) (2 / ρ + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le (by positivity : 0 < ‖c‖ + r + 1) (le_max_left _ _)
    let v : EuclideanSpace ℝ (Fin d) := R • stdUnit ⟨0, hd⟩
    have hv_norm : ‖v‖ = R := by
      dsimp only [v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, stdUnit_norm, mul_one]
    have hv_far : r ≤ dist v c := by
      rw [dist_eq_norm]
      have h1 : ‖v‖ - ‖c‖ ≤ ‖v - c‖ := norm_sub_norm_le v c
      have h2 : ‖c‖ + r + 1 ≤ R := le_max_left _ _
      linarith [hv_norm]
    have hdist_sq : ‖stereoProj v - a‖ ^ 2 = 4 / (R ^ 2 + 1) := by
      rw [ha_eq_np, norm_sub_sq_real, stereoProj_norm_sq, northPole_norm]
      have hinner : ⟪stereoProj v, northPole d⟫ = (R ^ 2 - 1) / (R ^ 2 + 1) := by
        dsimp only [northPole, stdUnit]
        rw [PiLp.inner_apply, Finset.sum_eq_single (Fin.last d)]
        · simp [stereoProj, hv_norm]
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hinner]
      field_simp [show R ^ 2 + 1 ≠ 0 by positivity]; ring
    have hst_sq : ‖stereoProj v - a‖ ^ 2 < ρ ^ 2 := by
      rw [hdist_sq, div_lt_iff₀ (by positivity : (0 : ℝ) < R ^ 2 + 1)]
      have hR2 : 2 / ρ < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have h2 : 2 < R * ρ := (div_lt_iff₀ hρ0).mp hR2
      have h3 : 4 < (R * ρ) ^ 2 := by nlinarith
      nlinarith [sq_pos_of_pos hρ0]
    have hst_lt : ‖stereoProj v - a‖ < ρ := by nlinarith [norm_nonneg (stereoProj v - a)]
    exact not_lt_of_ge hv_far ((hlt v).mpr hst_lt)
  have haL_le1 : aL ≤ 1 := by nlinarith [sq_nonneg ‖ah‖, hah_sq]
  have haL_lt1 : aL < 1 := lt_of_le_of_ne haL_le1 haL1
  have haL_gt_neg1 : -1 < aL := by nlinarith [sq_nonneg ‖ah‖, hah_sq]
  have hah_pos : 0 < ‖ah‖ := by
    have hpos : 0 < ‖ah‖ ^ 2 := by nlinarith
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at hpos; norm_num at hpos)
  let u : EuclideanSpace ℝ (Fin d) := (1 / ‖ah‖) • ah
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hah_pos),
      one_div_mul_cancel (ne_of_gt hah_pos)]
  have hu_inner : ⟪u, ah⟫ = ‖ah‖ := by
    dsimp only [u]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [ne_of_gt hah_pos]
  set R : ℝ := max (‖c‖ + r + 1) ((|aL| + 1) / ‖ah‖ + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity : 0 < ‖c‖ + r + 1) (le_max_left _ _)
  let v : EuclideanSpace ℝ (Fin d) := R • u
  have hv_norm : ‖v‖ = R := by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, hu_norm, mul_one]
  have hv_far : r ≤ dist v c := by
    rw [dist_eq_norm]
    have h1 : ‖v‖ - ‖c‖ ≤ ‖v - c‖ := norm_sub_norm_le v c
    have h2 : ‖c‖ + r + 1 ≤ R := le_max_left _ _
    linarith [hv_norm]
  have hinner_va : ⟪stereoProj v, a⟫ =
      (2 * R * ‖ah‖ + (R ^ 2 - 1) * aL) / (R ^ 2 + 1) := by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
    have hsum : ∑ i : Fin d, inner ℝ ((stereoProj v).ofLp (Fin.castSucc i))
        (a.ofLp (Fin.castSucc i)) = (2 * R / (R ^ 2 + 1)) * ⟪u, ah⟫ := by
      have h1 : ⟪u, ah⟫ = ∑ i : Fin d, u.ofLp i * ah.ofLp i := by
        rw [PiLp.inner_apply]; apply Finset.sum_congr rfl; intro i _; simp [mul_comm]
      rw [h1, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      simp only [stereoProj, Fin.snoc_castSucc, hv_norm, v, PiLp.smul_apply, smul_eq_mul,
        RCLike.inner_apply, conj_trivial, ah]
      ring
    rw [hsum, hu_inner]
    simp only [stereoProj, Fin.snoc_last, hv_norm, RCLike.inner_apply, conj_trivial, aL]
    have hden : R ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hden]
  have hst_sq : ‖stereoProj v - a‖ ^ 2 < ρ ^ 2 := by
    rw [norm_sub_sq_real, stereoProj_norm_sq, ha, hinner_va]
    have hden_pos : 0 < R ^ 2 + 1 := by positivity
    have hR_big : (|aL| + 1) / ‖ah‖ + 1 ≤ R := le_max_right _ _
    have hnum : aL < R * ‖ah‖ := by
      have h1 : |aL| + 1 < R * ‖ah‖ := by
        have h2 : (|aL| + 1) / ‖ah‖ < R := by linarith
        exact (div_lt_iff₀ hah_pos).mp h2
      linarith [(abs_le.mp (le_refl |aL|)).2]
    have hlt_aL : aL < (2 * R * ‖ah‖ + (R ^ 2 - 1) * aL) / (R ^ 2 + 1) := by
      rw [lt_div_iff₀ hden_pos]; nlinarith
    linarith
  have hst_lt : ‖stereoProj v - a‖ < ρ := by nlinarith [norm_nonneg (stereoProj v - a)]
  exact not_lt_of_ge hv_far ((hlt v).mpr hst_lt)

/-- Complementary spherical cap on `S^d`: for `‖a‖ = 1` and `0 < ρ < 2`, `(-a, √(4 - ρ²))`
is the exact open/closed/boundary complement of `(a, ρ)` on `S^d`. -/
lemma sphere_complCap_iff {d : ℕ} {a : EuclideanSpace ℝ (Fin (d + 1))} {ρ : ℝ}
    (ha : ‖a‖ = 1) (hρ0 : 0 < ρ) (hρ2 : ρ < 2) :
    let a' := -a
    let ρ' := Real.sqrt (4 - ρ ^ 2)
    ‖a'‖ = 1 ∧ 0 < ρ' ∧ ρ' < 2 ∧
    (∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 → (‖q - a'‖ < ρ' ↔ ρ < ‖q - a‖)) ∧
    (∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 → (‖q - a'‖ ≤ ρ' ↔ ρ ≤ ‖q - a‖)) ∧
    (∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 → (‖q - a'‖ = ρ' ↔ ‖q - a‖ = ρ)) := by
  intro a' ρ'
  have h4ρ : 0 < 4 - ρ ^ 2 := by nlinarith
  have hρ'_sq : ρ' ^ 2 = 4 - ρ ^ 2 := Real.sq_sqrt (le_of_lt h4ρ)
  have hρ'0 : 0 < ρ' := Real.sqrt_pos.mpr h4ρ
  have hρ'2 : ρ' < 2 := by nlinarith
  have hsum_sq : ∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
      ‖q - a'‖ ^ 2 + ‖q - a‖ ^ 2 = 4 := by
    intro q hq
    dsimp only [a']
    rw [sub_neg_eq_add, norm_add_sq_real, norm_sub_sq_real, hq, ha]
    ring
  refine ⟨by simp [a', ha], hρ'0, hρ'2, ?_, ?_, ?_⟩
  · intro q hq; have hs := hsum_sq q hq
    constructor <;> intro h <;> nlinarith [norm_nonneg (q - a'), norm_nonneg (q - a)]
  · intro q hq; have hs := hsum_sq q hq
    constructor <;> intro h <;> nlinarith [norm_nonneg (q - a'), norm_nonneg (q - a)]
  · intro q hq; have hs := hsum_sq q hq
    constructor <;> intro h <;> nlinarith [norm_nonneg (q - a'), norm_nonneg (q - a)]

/-- Strict cap inclusion `Cl(L(v)) ⊂ L(u)` on `S^d` (`1 ≤ d`) strictly increases the chordal
radius: `ρ_v < ρ_u`. -/
lemma cap_strict_inclusion_radius_lt {d : ℕ} (hd : 1 ≤ d)
    {au av : EuclideanSpace ℝ (Fin (d + 1))} {ρu ρv : ℝ}
    (hau : ‖au‖ = 1) (hav : ‖av‖ = 1)
    (hρu0 : 0 < ρu) (hρu2 : ρu < 2) (hρv0 : 0 < ρv) (hρv2 : ρv < 2)
    (hinc : ∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 → ‖q - av‖ ≤ ρv → ‖q - au‖ < ρu) :
    ρv < ρu := by
  set t : ℝ := 1 - ρv ^ 2 / 2
  set c : ℝ := ⟪au, av⟫
  have ht_lt1 : t < 1 := by dsimp only [t]; nlinarith
  have ht_gt_neg1 : -1 < t := by dsimp only [t]; nlinarith
  have hc_plus_t : 0 < c + t := by
    by_contra hle; push Not at hle
    have hneg_in : ‖(-au) - av‖ ≤ ρv := by
      have hsq : ‖(-au) - av‖ ^ 2 = 2 + 2 * c := by
        rw [show (-au) - av = -(au + av) by abel, norm_neg, norm_add_sq_real, hau, hav]; ring
      have h1 : ‖(-au) - av‖ ^ 2 ≤ ρv ^ 2 := by rw [hsq]; dsimp only [t] at hle; linarith
      nlinarith [norm_nonneg ((-au) - av)]
    have hlt := hinc (-au) (by rw [norm_neg, hau]) hneg_in
    have h2 : ‖(-au) - au‖ = 2 := by
      rw [show (-au) - au = (-2 : ℝ) • au by module, norm_smul, Real.norm_eq_abs, hau]; norm_num
    linarith
  set w : EuclideanSpace ℝ (Fin (d + 1)) := au - c • av
  have hw_orth : ⟪w, av⟫ = 0 := by
    dsimp only [w, c]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hav]
    ring
  have hw_sq : ‖w‖ ^ 2 = 1 - c ^ 2 := by
    dsimp only [w, c]
    rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hau, hav,
      real_inner_smul_right]
    ring
  by_cases hw0 : ‖w‖ = 0
  · have hc_sq : c ^ 2 = 1 := by nlinarith [hw_sq]
    have hc_eq1 : c = 1 := by
      rcases sq_eq_one_iff.mp hc_sq with h1 | hm1
      · exact h1
      · linarith
    have hau_eq : au = av := by
      have h0 : w = 0 := norm_eq_zero.mp hw0
      dsimp only [w] at h0; rw [hc_eq1, one_smul] at h0; exact sub_eq_zero.mp h0
    -- Pick any unit vector `e ⊥ av` (exists since `d + 1 ≥ 2`)
    have hex_orth : ∃ e : EuclideanSpace ℝ (Fin (d + 1)), ‖e‖ = 1 ∧ ⟪e, av⟫ = 0 := by
      let b0 : EuclideanSpace ℝ (Fin (d + 1)) := stdUnit ⟨0, by omega⟩
      let b1 : EuclideanSpace ℝ (Fin (d + 1)) := stdUnit ⟨1, by omega⟩
      have h01 : ⟪b0, b1⟫ = 0 := by
        dsimp only [b0, b1, stdUnit]; rw [PiLp.inner_apply]
        apply Finset.sum_eq_zero; intro j _
        by_cases hj : j.val = 0
        · simp [Fin.ext_iff, hj]
        · simp [Fin.ext_iff, hj]
      by_cases h0 : b0 - ⟪b0, av⟫ • av = 0
      · have h1_ne : b1 - ⟪b1, av⟫ • av ≠ 0 := by
          intro h1
          have h0eq : b0 = ⟪b0, av⟫ • av := sub_eq_zero.mp h0
          have h1eq : b1 = ⟪b1, av⟫ • av := sub_eq_zero.mp h1
          have h0norm : |⟪b0, av⟫| = 1 := by
            have := congrArg norm h0eq
            rw [stdUnit_norm, norm_smul, Real.norm_eq_abs, hav, mul_one] at this; exact this.symm
          have h1norm : |⟪b1, av⟫| = 1 := by
            have := congrArg norm h1eq
            rw [stdUnit_norm, norm_smul, Real.norm_eq_abs, hav, mul_one] at this; exact this.symm
          have hprod : ⟪b0, b1⟫ = ⟪b0, av⟫ * ⟪b1, av⟫ := by
            conv_lhs => rw [h0eq, h1eq]
            rw [real_inner_smul_left, real_inner_smul_right,
              real_inner_self_eq_norm_sq, hav]; ring
          have habs : |⟪b0, b1⟫| = 1 := by rw [hprod, abs_mul, h0norm, h1norm, mul_one]
          rw [h01, abs_zero] at habs; norm_num at habs
        set u1 := b1 - ⟪b1, av⟫ • av
        have hu1_pos : 0 < ‖u1‖ := norm_pos_iff.mpr h1_ne
        refine ⟨(1 / ‖u1‖) • u1, ?_, ?_⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hu1_pos),
            one_div_mul_cancel (ne_of_gt hu1_pos)]
        · rw [real_inner_smul_left]; dsimp only [u1]
          rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hav]; ring
      · set u0 := b0 - ⟪b0, av⟫ • av
        have hu0_pos : 0 < ‖u0‖ := norm_pos_iff.mpr h0
        refine ⟨(1 / ‖u0‖) • u0, ?_, ?_⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hu0_pos),
            one_div_mul_cancel (ne_of_gt hu0_pos)]
        · rw [real_inner_smul_left]; dsimp only [u0]
          rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hav]; ring
    obtain ⟨e, he_norm, he_orth⟩ := hex_orth
    set s : ℝ := Real.sqrt (1 - t ^ 2)
    have hs_sq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
    let q : EuclideanSpace ℝ (Fin (d + 1)) := t • av + s • e
    have hq_norm : ‖q‖ = 1 := by
      have hsq : ‖q‖ ^ 2 = 1 := by
        dsimp only [q]
        rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hav, he_norm,
          real_inner_smul_left, real_inner_smul_right, real_inner_comm, he_orth]
        nlinarith
      nlinarith [norm_nonneg q]
    have hqv : ‖q - av‖ = ρv := by
      have hsq : ‖q - av‖ ^ 2 = ρv ^ 2 := by
        rw [norm_sub_sq_real, hq_norm, hav]
        have hinner : ⟪q, av⟫ = t := by
          dsimp only [q]
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, hav, he_orth]; ring
        rw [hinner]; dsimp only [t]; ring
      nlinarith [norm_nonneg (q - av)]
    have hlt := hinc q hq_norm (le_of_eq hqv)
    rwa [hau_eq, hqv] at hlt
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
    have hc_lt1 : c < 1 := by
      have : c ^ 2 < 1 := by nlinarith [hw_sq, sq_pos_of_pos hw_pos]
      nlinarith
    have hc_gt_neg1 : -1 < c := by
      have : c ^ 2 < 1 := by nlinarith [hw_sq, sq_pos_of_pos hw_pos]
      nlinarith
    let e : EuclideanSpace ℝ (Fin (d + 1)) := (1 / ‖w‖) • w
    have he_norm : ‖e‖ = 1 := by
      dsimp only [e]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hw_pos),
        one_div_mul_cancel (ne_of_gt hw_pos)]
    have he_orth : ⟪e, av⟫ = 0 := by
      dsimp only [e]; rw [real_inner_smul_left, hw_orth, mul_zero]
    have he_au : ⟪e, au⟫ = ‖w‖ := by
      dsimp only [e]; rw [real_inner_smul_left]
      have hwa : ⟪w, au⟫ = ‖w‖ ^ 2 := by
        have h1 : ⟪w, au⟫ = 1 - c ^ 2 := by
          dsimp only [w, c]
          rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hau,
            real_inner_comm av au]
          ring
        linarith [hw_sq]
      rw [hwa]; field_simp [ne_of_gt hw_pos]
    set s : ℝ := Real.sqrt (1 - t ^ 2)
    have hs_sq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
    let q : EuclideanSpace ℝ (Fin (d + 1)) := t • av - s • e
    have hq_norm : ‖q‖ = 1 := by
      have hsq : ‖q‖ ^ 2 = 1 := by
        dsimp only [q]
        rw [norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hav, he_norm,
          real_inner_smul_left, real_inner_smul_right, real_inner_comm, he_orth]
        nlinarith
      nlinarith [norm_nonneg q]
    have hqv : ‖q - av‖ = ρv := by
      have hsq : ‖q - av‖ ^ 2 = ρv ^ 2 := by
        rw [norm_sub_sq_real, hq_norm, hav]
        have hinner : ⟪q, av⟫ = t := by
          dsimp only [q]
          rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, hav, he_orth]; ring
        rw [hinner]; dsimp only [t]; ring
      exact (sq_eq_sq₀ (norm_nonneg _) (le_of_lt hρv0)).mp hsq
    have hq_au_inner : ⟪q, au⟫ = t * c - s * ‖w‖ := by
      dsimp only [q]
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, he_au, real_inner_comm au av]
    have hinner_le_t : t * c - s * ‖w‖ ≤ t := by
      by_cases ht0 : 0 ≤ t
      · have h1 : t * c ≤ t := mul_le_of_le_one_right ht0 (le_of_lt hc_lt1)
        have h2 : 0 ≤ s * ‖w‖ := mul_nonneg (le_of_lt hs_pos) (le_of_lt hw_pos)
        linarith
      · push Not at ht0
        have h2t : 2 * t ^ 2 ≤ 1 + c := by
          have ht2 : t ^ 2 < -t := by
            have := mul_lt_mul_of_pos_left (show -t < 1 by linarith) (show 0 < -t by linarith)
            linarith
          have ht1 : t ^ 2 < 1 := by linarith
          linarith
        have hsq_le : ((-t) * (1 - c)) ^ 2 ≤ (s * ‖w‖) ^ 2 := by
          rw [mul_pow, mul_pow, hs_sq, hw_sq]
          have hdiff : (1 - t ^ 2) * (1 - c ^ 2) - (-t) ^ 2 * (1 - c) ^ 2 =
              (1 - c) * (1 + c - 2 * t ^ 2) := by ring
          have hnn : 0 ≤ (1 - c) * (1 + c - 2 * t ^ 2) :=
            mul_nonneg (by linarith) (by linarith)
          linarith
        have hle' : (-t) * (1 - c) ≤ s * ‖w‖ := by
          have h1 : 0 ≤ (-t) * (1 - c) := mul_nonneg (by linarith) (by linarith)
          have h2 : 0 ≤ s * ‖w‖ := mul_nonneg (le_of_lt hs_pos) (le_of_lt hw_pos)
          exact (sq_le_sq₀ h1 h2).mp hsq_le
        linarith
    have hqu_ge : ρv ≤ ‖q - au‖ := by
      have hsq : ρv ^ 2 ≤ ‖q - au‖ ^ 2 := by
        rw [norm_sub_sq_real, hq_norm, hau, hq_au_inner]
        dsimp only [t] at hinner_le_t ⊢; linarith
      exact (sq_le_sq₀ (le_of_lt hρv0) (norm_nonneg _)).mp hsq
    exact lt_of_le_of_lt hqu_ge (hinc q hq_norm (le_of_eq hqv))

/-- Algebraic Jordan separation for mixed ball–sphere objects (`2 ≤ d`):
if `mixedObj isBall_u c_u r_u` is disjoint from `Metric.sphere c_v r_v`, then the entire
object lies strictly inside `Metric.ball c_v r_v` OR strictly outside `Metric.closedBall c_v r_v`,
determined by any single witness point `p_u ∈ mixedObj isBall_u c_u r_u`. -/
lemma mixedObj_side_of_disjoint_sphere {d : ℕ} (hd2 : 2 ≤ d)
    {isBall : Bool} {cu cv pu : EuclideanSpace ℝ (Fin d)} {ru rv : ℝ}
    (hru : 0 < ru) (hrv : 0 < rv)
    (hpu : pu ∈ mixedObj isBall cu ru)
    (hdisj : (mixedObj isBall cu ru ∩ Metric.sphere cv rv).Nonempty → False) :
    dist pu cv ≠ rv ∧
    (dist pu cv < rv → ∀ z ∈ mixedObj isBall cu ru, dist z cv < rv) ∧
    (rv < dist pu cv → ∀ z ∈ mixedObj isBall cu ru, rv < dist z cv) := by
  have hne : dist pu cv ≠ rv := fun h => hdisj ⟨pu, hpu, Metric.mem_sphere.mpr h⟩
  refine ⟨hne, ?_, ?_⟩
  · intro hlt z hz
    cases isBall with
    | true =>
      simp only [mixedObj, ↓reduceIte] at hpu hz hdisj
      by_contra hge; push Not at hge
      have h_le : dist cu cv + ru ≥ rv := by
        have h1 : dist z cv ≤ dist z cu + dist cu cv := dist_triangle z cu cv
        have h2 : dist z cu ≤ ru := Metric.mem_closedBall.mp hz
        linarith
      have h_le2 : dist cu cv ≤ ru + rv := by
        have h1 : dist cu cv ≤ dist cu pu + dist pu cv := dist_triangle cu pu cv
        have h2 : dist cu pu ≤ ru := by rw [dist_comm]; exact Metric.mem_closedBall.mp hpu
        linarith
      exact hdisj (closedBall_inter_sphere_nonempty_of_bounds (by omega) hrv h_le2 h_le)
    | false =>
      simp only [mixedObj, Bool.false_eq_true, ↓reduceIte] at hpu hz hdisj
      have hpu_eq : dist pu cu = ru := Metric.mem_sphere.mp hpu
      have hz_eq : dist z cu = ru := Metric.mem_sphere.mp hz
      by_contra hge; push Not at hge
      have h1 : dist cu cv ≤ ru + rv := by
        have := dist_triangle cu pu cv; rw [dist_comm cu pu, hpu_eq] at this; linarith
      have h2 : rv ≤ dist cu cv + ru := by
        have := dist_triangle z cu cv; rw [hz_eq] at this; linarith
      have h3 : ru ≤ dist cu cv + rv := by
        have := dist_triangle pu cv cu; rw [hpu_eq, dist_comm cv cu] at this
        linarith
      exact hdisj (sphere_inter_sphere_nonempty_of_bounds hd2 hru hrv h1 h2 h3)
  · intro hgt z hz
    cases isBall with
    | true =>
      simp only [mixedObj, ↓reduceIte] at hpu hz hdisj
      by_contra hle; push Not at hle
      have h1 : dist cu cv ≤ ru + rv := by
        have := dist_triangle cu z cv
        have hz' : dist cu z ≤ ru := by rw [dist_comm]; exact Metric.mem_closedBall.mp hz
        linarith
      have h2 : rv ≤ dist cu cv + ru := by
        have := dist_triangle pu cu cv
        have hpu' : dist pu cu ≤ ru := Metric.mem_closedBall.mp hpu
        linarith
      exact hdisj (closedBall_inter_sphere_nonempty_of_bounds (by omega) hrv h1 h2)
    | false =>
      simp only [mixedObj, Bool.false_eq_true, ↓reduceIte] at hpu hz hdisj
      have hpu_eq : dist pu cu = ru := Metric.mem_sphere.mp hpu
      have hz_eq : dist z cu = ru := Metric.mem_sphere.mp hz
      by_contra hle; push Not at hle
      have h1 : dist cu cv ≤ ru + rv := by
        have := dist_triangle cu z cv; rw [dist_comm cu z, hz_eq] at this; linarith
      have h2 : rv ≤ dist cu cv + ru := by
        have := dist_triangle pu cu cv; rw [hpu_eq] at this; linarith
      have h3 : ru ≤ dist cu cv + rv := by
        have := dist_triangle z cv cu; rw [hz_eq, dist_comm cv cu] at this
        linarith
      exact hdisj (sphere_inter_sphere_nonempty_of_bounds hd2 hru hrv h1 h2 h3)

open Classical in
/-- **Unconditional Light-Cap Poset & Antichain Packing Setup (`2 ≤ d`, ZERO `L`!)**:
Given any mixed ball–sphere graph `Γ` on `Fin k` in `ℝ^d` (`2 ≤ d`), a subset `V' ⊆ univ`,
and `μ : ProbMeasure k` with `2/3 < μ(V')`, `∀ i ∈ V', μ i < 1/3`, and NO sphere `v ∈ V'_sph`
being `2/3`-balanced on `V'`, produces:
- pairwise distinct witness points `p i ∈ sphere (c i) (r i) ⊆ mixedObj i`,
- a Möbius-centered unit-sphere embedding `f₀ : Fin k → S^d` with `∑_{i ∈ V'} μ i • f₀ i = 0`,
- spherical caps `(aL i, ρL i)` (`‖aL i‖ = 1`, `0 < ρL i < 2`) representing the ball cap for
  balls and the `< 1/3`-mass light cap `L(i)` for spheres,
- the strict partial order `lt_cap` (`Cl(L(v)) ⊂ L(u)`) on `V'_sph` with `incomp → adj`,
- ball fractional-ply packing `∑_{V'_ball} (1 / (deg_{G'} i + 1)) * ρL i^d ≤ 16 * 16^d`, and
- greedy-antichain sphere packing `∑_{v : V'_sph} (prob v * q_open v) * ρL v^d ≤ 48 * 16^d`! -/
structure LightCapSetup {k d : ℕ} (Γ : SimpleGraph (Fin k))
    (isBall : Fin k → Bool) (c : Fin k → EuclideanSpace ℝ (Fin d)) (r : Fin k → ℝ)
    (V' : Finset (Fin k)) (μ : ProbMeasure k) where
  p : Fin k → EuclideanSpace ℝ (Fin d)
  p_sphere : ∀ i, dist (p i) (c i) = r i
  x : EuclideanSpace ℝ (Fin (d + 1))
  x_norm_lt : ‖x‖ < 1
  f0 : Fin k → EuclideanSpace ℝ (Fin (d + 1))
  f0_eq : ∀ i, f0 i = mobiusMap x (stereoProj (p i))
  f0_norm : ∀ i, ‖f0 i‖ = 1
  f0_centered : ∑ i ∈ V', μ i • f0 i = 0
  aL : Fin k → EuclideanSpace ℝ (Fin (d + 1))
  ρL : Fin k → ℝ
  aL_norm : ∀ i, ‖aL i‖ = 1
  ρL_pos : ∀ i, 0 < ρL i
  ρL_lt2 : ∀ i, ρL i < 2
  /-- Every point of `mixedObj i` maps into the closed cap `Cl(L(i))`. -/
  obj_subset_closedCap : ∀ i, ∀ z ∈ mixedObj (isBall i) (c i) (r i),
    ‖mobiusMap x (stereoProj z) - aL i‖ ≤ ρL i
  /-- For a sphere `v ∈ V'` (`isBall v = false`), every point of `sphere v` lies on `∂ L(v)`. -/
  sphere_on_bdry : ∀ v ∈ V', isBall v = false → ∀ z ∈ Metric.sphere (c v) (r v),
    ‖mobiusMap x (stereoProj z) - aL v‖ = ρL v
  /-- For a sphere `v ∈ V'`, the light-cap vertices `V'(L(v))` have `μ`-mass `< 1/3`. -/
  light_mass_lt : ∀ v ∈ V', isBall v = false →
    ∑ u ∈ V'.filter (fun u => u ≠ v ∧ ¬ Γ.Adj u v ∧ ‖f0 u - aL v‖ < ρL v), μ u < 1 / 3
  /-- For a sphere `v ∈ V'` and `u ∈ V'` non-adjacent to `v`: `f0 u ∈ L(v)` implies ALL of
  `mixedObj u` maps into `L(v)`, and `f0 u ∉ L(v)` implies ALL of `mixedObj u` maps outside
  `Cl(L(v))`. -/
  side_strict : ∀ v ∈ V', isBall v = false → ∀ u ∈ V', u ≠ v → ¬ Γ.Adj u v →
    (‖f0 u - aL v‖ < ρL v → ∀ z ∈ mixedObj (isBall u) (c u) (r u),
      ‖mobiusMap x (stereoProj z) - aL v‖ < ρL v) ∧
    (¬ ‖f0 u - aL v‖ < ρL v → ∀ z ∈ mixedObj (isBall u) (c u) (r u),
      ρL v < ‖mobiusMap x (stereoProj z) - aL v‖)
  /-- Ball fractional-ply packing bound on `V'_ball`. -/
  ball_pack :
    ∑ i ∈ V'.filter (fun i => isBall i = true),
      (1 / (((V'.filter (fun j => Γ.Adj i j)).card : ℝ) + 1)) * (ρL i) ^ d ≤
        16 * (16 : ℝ) ^ d
  /-- Strict cap-containment relation on `V'_sph`: `u ≺ v ↔ Cl(L(v)) ⊂ L(u)`. -/
  ltCap : {v : Fin k // v ∈ V' ∧ isBall v = false} →
      {v : Fin k // v ∈ V' ∧ isBall v = false} → Prop
  ltCap_def : ∀ u v, ltCap u v ↔
    ∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
      ‖q - aL v.1‖ ≤ ρL v.1 → ‖q - aL u.1‖ < ρL u.1
  ltCap_irrefl : ∀ u, ¬ ltCap u u
  ltCap_trans : ∀ u v w, ltCap u v → ltCap v w → ltCap u w
  ltCap_radius_lt : ∀ u v, ltCap u v → ρL v.1 < ρL u.1
  /-- Distinct incomparable spheres containing a common point `q ∈ S^d` in their light caps MUST
  be adjacent in `Γ`! -/
  incomp_adj : ∀ (q : EuclideanSpace ℝ (Fin (d + 1))), ‖q‖ = 1 →
    ∀ u v : {v : Fin k // v ∈ V' ∧ isBall v = false},
      u ≠ v → ‖q - aL u.1‖ < ρL u.1 → ‖q - aL v.1‖ < ρL v.1 →
      ¬ ltCap u v → ¬ ltCap v u → Γ.Adj u.1 v.1

open Classical in
/-- Construct a `LightCapSetup` whenever `2/3 < μ(V')`, `∀ i ∈ V', μ i < 1/3`, and no sphere
`v ∈ V'_sph` is `2/3`-balanced on `V'`. -/
theorem exists_lightCapSetup {k d : ℕ} (hd2 : 2 ≤ d)
    {Γ : SimpleGraph (Fin k)}
    {isBall : Fin k → Bool} {c : Fin k → EuclideanSpace ℝ (Fin d)} {r : Fin k → ℝ}
    (hr : ∀ i, 0 < r i)
    (hadj : ∀ u v, Γ.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    {V' : Finset (Fin k)} {μ : ProbMeasure k}
    (hV'_mass : 2 / 3 < ∑ i ∈ V', μ i)
    (hμ_small : ∀ i ∈ V', μ i < 1 / 3)
    (hno_bal : ∀ v ∈ V', isBall v = false →
      2 / 3 < ∑ u ∈ V'.filter (fun u => u ≠ v ∧ ¬ Γ.Adj u v ∧
        ∃ z ∈ mixedObj (isBall u) (c u) (r u), dist z (c v) < r v), μ u ∨
      2 / 3 < ∑ u ∈ V'.filter (fun u => u ≠ v ∧ ¬ Γ.Adj u v ∧
        ∃ z ∈ mixedObj (isBall u) (c u) (r u), r v < dist z (c v)), μ u) :
    Nonempty (LightCapSetup Γ isBall c r V' μ) := by
  classical
  have hd1 : 1 ≤ d := by omega
  -- 1. Pick distinct sphere witness points `p i ∈ sphere (c i) (r i) ⊆ mixedObj i`
  have hp_ex := exists_distinct_sphere_points hd2 c r hr
  let p : Fin k → EuclideanSpace ℝ (Fin d) := Classical.choose hp_ex
  have hp_inj : Function.Injective p := (Classical.choose_spec hp_ex).1
  have hp_sph : ∀ i, dist (p i) (c i) = r i := (Classical.choose_spec hp_ex).2
  have hp_mem : ∀ i, p i ∈ mixedObj (isBall i) (c i) (r i) := fun i => by
    cases hb : isBall i
    · simp only [mixedObj, Bool.false_eq_true, ↓reduceIte, Metric.mem_sphere]
      exact hp_sph i
    · simp only [mixedObj, ↓reduceIte, Metric.mem_closedBall]
      exact le_of_eq (hp_sph i)
  -- 2. Douady–Earle Möbius-center `stereoProj ∘ p` on `V'`
  set M' : ℝ := ∑ i ∈ V', μ i
  have hM'_pos : 0 < M' := by linarith
  let eqV : Fin V'.card ≃ V' := (Fintype.equivFinOfCardEq (Fintype.card_coe V')).symm
  have hV'_card_pos : 0 < V'.card := by
    by_contra h0; push Not at h0
    have hemp : V' = ∅ := Finset.card_eq_zero.mp (by omega)
    dsimp only [M'] at hV'_mass
    rw [hemp, Finset.sum_empty] at hV'_mass; linarith
  let μV : ProbMeasure V'.card :=
    { weight := fun j => μ (eqV j).1 / M'
      pos := fun j => div_pos (μ.pos _) hM'_pos
      sum_eq_one := by
        rw [← Finset.sum_div]
        have hsum : ∑ j : Fin V'.card, μ (eqV j).1 = M' := by
          have h1 : ∑ j : Fin V'.card, μ (eqV j).1 = ∑ j : V', μ j.1 :=
            Fintype.sum_equiv eqV _ _ (fun _ => rfl)
          rw [h1, Finset.sum_coe_sort V' (fun i => μ i)]
        rw [hsum, div_self (ne_of_gt hM'_pos)] }
  have hμV_lt : ∀ j : Fin V'.card, μV j < 1 / 2 := fun j => by
    change μ (eqV j).1 / M' < 1 / 2
    rw [div_lt_iff₀ hM'_pos]
    have h1 := hμ_small (eqV j).1 (eqV j).2
    linarith
  have hmob_ex := exists_mobius_centered
    (p := fun j : Fin V'.card => stereoProj (p (eqV j).1))
    (fun j => stereoProj_norm_eq_one _)
    (fun j₁ j₂ h => eqV.injective (Subtype.ext (hp_inj (stereoProj_injective h))))
    μV hμV_lt
  let x : EuclideanSpace ℝ (Fin (d + 1)) := Classical.choose hmob_ex
  have hx_lt : ‖x‖ < 1 := (Classical.choose_spec hmob_ex).1
  have hx_cent_V : ∑ j : Fin V'.card, μV j • mobiusMap x (stereoProj (p (eqV j).1)) = 0 :=
    (Classical.choose_spec hmob_ex).2
  let f0 : Fin k → EuclideanSpace ℝ (Fin (d + 1)) := fun i => mobiusMap x (stereoProj (p i))
  have hf0_norm : ∀ i, ‖f0 i‖ = 1 := fun i => mobiusMap_norm_eq_one hx_lt (stereoProj_norm_eq_one _)
  have hf0_cent : ∑ i ∈ V', μ i • f0 i = 0 := by
    have hsum : ∑ i ∈ V', μ i • f0 i =
        M' • ∑ j : Fin V'.card, μV j • mobiusMap x (stereoProj (p (eqV j).1)) := by
      rw [Finset.smul_sum]
      have h1 : ∑ j : Fin V'.card, M' • (μV j • mobiusMap x (stereoProj (p (eqV j).1))) =
          ∑ j : Fin V'.card, μ (eqV j).1 • f0 (eqV j).1 := by
        apply Finset.sum_congr rfl; intro j _
        rw [smul_smul]; change (M' * (μ (eqV j).1 / M')) • f0 (eqV j).1 = _
        rw [mul_div_cancel₀ _ (ne_of_gt hM'_pos)]
      rw [h1]
      have h2 := Fintype.sum_equiv eqV (fun j => μ (eqV j).1 • f0 (eqV j).1)
        (fun j => μ j.1 • f0 j.1) (fun _ => rfl)
      rw [h2, Finset.sum_coe_sort V' (fun i => μ i • f0 i)]
    rw [hsum, hx_cent_V, smul_zero]
  -- 3. Lift each ball `B(c i, r i)` via `stereoProj_mem_ball_iff` + `mobiusMap_cap_iff`
  have hball_cap : ∀ i : Fin k,
      ∃ (aC : EuclideanSpace ℝ (Fin (d + 1))) (ρC : ℝ),
        ‖aC‖ = 1 ∧ 0 < ρC ∧ ρC < 2 ∧
        (∀ y : EuclideanSpace ℝ (Fin d), dist y (c i) < r i ↔
          ‖mobiusMap x (stereoProj y) - aC‖ < ρC) ∧
        (∀ y : EuclideanSpace ℝ (Fin d), dist y (c i) ≤ r i ↔
          ‖mobiusMap x (stereoProj y) - aC‖ ≤ ρC) ∧
        (∀ y : EuclideanSpace ℝ (Fin d), dist y (c i) = r i ↔
          ‖mobiusMap x (stereoProj y) - aC‖ = ρC) ∧
        ρC < ‖mobiusMap x (northPole d) - aC‖ := by
    intro i
    obtain ⟨a0, ρ0, ha0, hρ0_pos, hρ0_lt2, hlt0, hle0, heq0⟩ := stereoProj_mem_ball_iff (c i) (hr i)
    obtain ⟨aC, ρC, haC, hρC_pos, hρC_lt2, hlt1, hle1, heq1⟩ :=
      mobiusMap_cap_iff hx_lt ha0 hρ0_pos hρ0_lt2
    have hnp0 : ρ0 < ‖northPole d - a0‖ :=
      stereoProj_northPole_outside_cap hd1 (hr i) ha0 hρ0_pos hρ0_lt2 hlt0
    have hnp1 : ρC < ‖mobiusMap x (northPole d) - aC‖ := by
      by_contra hle; push Not at hle
      exact not_lt_of_ge ((hle1 (northPole d) (northPole_norm d)).mpr hle) hnp0
    refine ⟨aC, ρC, haC, hρC_pos, hρC_lt2,
      fun y => (hlt0 y).trans (hlt1 (stereoProj y) (stereoProj_norm_eq_one y)),
      fun y => (hle0 y).trans (hle1 (stereoProj y) (stereoProj_norm_eq_one y)),
      fun y => (heq0 y).trans (heq1 (stereoProj y) (stereoProj_norm_eq_one y)), hnp1⟩
  let aC : Fin k → EuclideanSpace ℝ (Fin (d + 1)) := fun i => Classical.choose (hball_cap i)
  let ρC : Fin k → ℝ := fun i => Classical.choose (Classical.choose_spec (hball_cap i))
  have haC_spec := fun i => Classical.choose_spec (Classical.choose_spec (hball_cap i))
  have haC_norm : ∀ i, ‖aC i‖ = 1 := fun i => (haC_spec i).1
  have hρC_pos : ∀ i, 0 < ρC i := fun i => (haC_spec i).2.1
  have hρC_lt2 : ∀ i, ρC i < 2 := fun i => (haC_spec i).2.2.1
  have hC_lt : ∀ i y, dist y (c i) < r i ↔ ‖mobiusMap x (stereoProj y) - aC i‖ < ρC i :=
    fun i => (haC_spec i).2.2.2.1
  have hC_le : ∀ i y, dist y (c i) ≤ r i ↔ ‖mobiusMap x (stereoProj y) - aC i‖ ≤ ρC i :=
    fun i => (haC_spec i).2.2.2.2.1
  have hC_eq : ∀ i y, dist y (c i) = r i ↔ ‖mobiusMap x (stereoProj y) - aC i‖ = ρC i :=
    fun i => (haC_spec i).2.2.2.2.2.1
  have hC_np : ∀ i, ρC i < ‖mobiusMap x (northPole d) - aC i‖ :=
    fun i => (haC_spec i).2.2.2.2.2.2
  -- 4. Orientation choice `useExt i`: for spheres `i ∈ V'`, choose the `< 1/3` side as `L(i)`
  let useExt : Fin k → Bool := fun i =>
    if isBall i = false ∧
        2 / 3 < ∑ u ∈ V'.filter (fun u => u ≠ i ∧ ¬ Γ.Adj u i ∧ dist (p u) (c i) < r i), μ u
    then true else false
  let aL : Fin k → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun i => if useExt i then -aC i else aC i
  let ρL : Fin k → ℝ :=
    fun i => if useExt i then Real.sqrt (4 - (ρC i) ^ 2) else ρC i
  have hcompl := fun i => sphere_complCap_iff (haC_norm i) (hρC_pos i) (hρC_lt2 i)
  have haL_norm : ∀ i, ‖aL i‖ = 1 := fun i => by
    dsimp only [aL]; split_ifs
    · exact (hcompl i).1
    · exact haC_norm i
  have hρL_pos : ∀ i, 0 < ρL i := fun i => by
    dsimp only [ρL]; split_ifs
    · exact (hcompl i).2.1
    · exact hρC_pos i
  have hρL_lt2 : ∀ i, ρL i < 2 := fun i => by
    dsimp only [ρL]; split_ifs
    · exact (hcompl i).2.2.1
    · exact hρC_lt2 i
  -- Equivalences between `L(i)` and Euclidean ball / exterior
  have hL_lt_false : ∀ i, useExt i = false → ∀ y,
      ‖mobiusMap x (stereoProj y) - aL i‖ < ρL i ↔ dist y (c i) < r i := fun i hi y => by
    simp only [aL, ρL, hi, Bool.false_eq_true, ↓reduceIte]; exact (hC_lt i y).symm
  have hL_le_false : ∀ i, useExt i = false → ∀ y,
      ‖mobiusMap x (stereoProj y) - aL i‖ ≤ ρL i ↔ dist y (c i) ≤ r i := fun i hi y => by
    simp only [aL, ρL, hi, Bool.false_eq_true, ↓reduceIte]; exact (hC_le i y).symm
  have hL_eq_any : ∀ i y,
      ‖mobiusMap x (stereoProj y) - aL i‖ = ρL i ↔ dist y (c i) = r i := fun i y => by
    dsimp only [aL, ρL]; split_ifs
    · exact ((hcompl i).2.2.2.2.2 _ (mobiusMap_norm_eq_one hx_lt (stereoProj_norm_eq_one _))).trans
        (hC_eq i y).symm
    · exact (hC_eq i y).symm
  have hL_lt_true : ∀ i, useExt i = true → ∀ y,
      ‖mobiusMap x (stereoProj y) - aL i‖ < ρL i ↔ r i < dist y (c i) := fun i hi y => by
    simp only [aL, ρL, hi, ↓reduceIte]
    rw [(hcompl i).2.2.2.1 _ (mobiusMap_norm_eq_one hx_lt (stereoProj_norm_eq_one _))]
    constructor
    · intro h; by_contra hle; push Not at hle
      exact not_lt_of_ge ((hC_le i y).mp hle) h
    · intro h; by_contra hle; push Not at hle
      exact not_lt_of_ge ((hC_le i y).mpr hle) h
  have hL_le_true : ∀ i, useExt i = true → ∀ y,
      ‖mobiusMap x (stereoProj y) - aL i‖ ≤ ρL i ↔ r i ≤ dist y (c i) := fun i hi y => by
    simp only [aL, ρL, hi, ↓reduceIte]
    rw [(hcompl i).2.2.2.2.1 _ (mobiusMap_norm_eq_one hx_lt (stereoProj_norm_eq_one _))]
    constructor
    · intro h; by_contra hlt; push Not at hlt
      exact not_lt_of_ge h ((hC_lt i y).mp hlt)
    · intro h; by_contra hlt; push Not at hlt
      exact not_lt_of_ge h ((hC_lt i y).mpr hlt)
  have hL_np_false : ∀ i, useExt i = false → ρL i < ‖mobiusMap x (northPole d) - aL i‖ := by
    intro i hi; simp only [aL, ρL, hi, Bool.false_eq_true, ↓reduceIte]; exact hC_np i
  have hL_np_true : ∀ i, useExt i = true → ‖mobiusMap x (northPole d) - aL i‖ < ρL i := by
    intro i hi; simp only [aL, ρL, hi, ↓reduceIte]
    exact ((hcompl i).2.2.2.1 _ (mobiusMap_norm_eq_one hx_lt (northPole_norm d))).mpr (hC_np i)
  -- Helper: every `q ∈ S^d` is either `mobiusMap x (northPole d)` or `mobiusMap x (stereoProj y)`
  have hq_dichot : ∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
      q = mobiusMap x (northPole d) ∨
        ∃ y : EuclideanSpace ℝ (Fin d), q = mobiusMap x (stereoProj y) := by
    intro q hq
    set p0 := mobiusMap (-x) q
    have hp0_norm : ‖p0‖ = 1 := mobiusMap_norm_eq_one (by rwa [norm_neg]) hq
    have hmob_p0 : mobiusMap x p0 = q := by
      have h := mobiusMap_involutive (x := -x) (q := q) (by rwa [norm_neg]) hq
      rwa [neg_neg] at h
    by_cases hlast : p0.ofLp (Fin.last d) < 1
    · obtain ⟨y, hy⟩ := stereoProj_surj_of_last_lt_one hp0_norm hlast
      exact Or.inr ⟨y, by rw [hy, hmob_p0]⟩
    · push Not at hlast
      have hlast_eq : p0.ofLp (Fin.last d) = 1 := by
        have hle : |p0.ofLp (Fin.last d)| ≤ ‖p0‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p0 (Fin.last d)
        rw [hp0_norm] at hle; linarith [(abs_le.mp hle).2]
      have hp0_eq : p0 = northPole d := by
        have hsq : (∑ i : Fin d, (p0.ofLp (Fin.castSucc i)) ^ 2) +
            (p0.ofLp (Fin.last d)) ^ 2 = 1 := by
          have h1 : ‖p0‖ ^ 2 = 1 := by rw [hp0_norm]; norm_num
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc] at h1
          simpa [Real.norm_eq_abs, sq_abs] using h1
        rw [hlast_eq] at hsq
        have hsum0 : ∑ i : Fin d, (p0.ofLp (Fin.castSucc i)) ^ 2 = 0 := by linarith
        ext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [northPole, stdUnit, hlast_eq]
        · have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg _)).mp hsum0 i
            (Finset.mem_univ i)
          simp [northPole, stdUnit, Fin.castSucc_ne_last, sq_eq_zero_iff.mp h0]
      exact Or.inl (by rw [← hmob_p0, hp0_eq])
  -- Helper: non-adjacent side property for sphere `v`
  have hside_euclid : ∀ v, isBall v = false → ∀ u, u ≠ v → ¬ Γ.Adj u v →
      dist (p u) (c v) ≠ r v ∧
      (dist (p u) (c v) < r v → ∀ z ∈ mixedObj (isBall u) (c u) (r u), dist z (c v) < r v) ∧
      (r v < dist (p u) (c v) → ∀ z ∈ mixedObj (isBall u) (c u) (r u), r v < dist z (c v)) := by
    intro v hv u huv hnadj
    refine mixedObj_side_of_disjoint_sphere hd2 (hr u) (hr v) (hp_mem u) (fun hne => hnadj ?_)
    rw [hadj u v]
    refine ⟨huv, ?_⟩
    simpa [mixedObj, hv] using hne
  -- Heavy side has mass > 2/3 for every sphere `v ∈ V'`
  have hheavy_mass : ∀ v ∈ V', isBall v = false →
      2 / 3 < ∑ u ∈ V'.filter (fun u => u ≠ v ∧ ¬ Γ.Adj u v ∧ ρL v < ‖f0 u - aL v‖), μ u := by
    intro v hv hvsph
    have hbal := hno_bal v hv hvsph
    have hEqIn : V'.filter (fun u => u ≠ v ∧ ¬ Γ.Adj u v ∧
          ∃ z ∈ mixedObj (isBall u) (c u) (r u), dist z (c v) < r v) =
        V'.filter (fun u => u ≠ v ∧ ¬ Γ.Adj u v ∧ dist (p u) (c v) < r v) := by
      ext u; simp only [Finset.mem_filter]
      refine and_congr_right fun _ => and_congr_right fun huv => and_congr_right fun hnadj => ?_
      have hs := hside_euclid v hvsph u huv hnadj
      constructor
      · rintro ⟨z, hz, hlt⟩
        rcases lt_or_gt_of_ne hs.1 with h | h
        · exact h
        · exact absurd hlt (not_lt_of_gt (hs.2.2 h z hz))
      · intro h; exact ⟨p u, hp_mem u, h⟩
    have hEqOut : V'.filter (fun u => u ≠ v ∧ ¬ Γ.Adj u v ∧
          ∃ z ∈ mixedObj (isBall u) (c u) (r u), r v < dist z (c v)) =
        V'.filter (fun u => u ≠ v ∧ ¬ Γ.Adj u v ∧ r v < dist (p u) (c v)) := by
      ext u; simp only [Finset.mem_filter]
      refine and_congr_right fun _ => and_congr_right fun huv => and_congr_right fun hnadj => ?_
      have hs := hside_euclid v hvsph u huv hnadj
      constructor
      · rintro ⟨z, hz, hgt⟩
        rcases lt_or_gt_of_ne hs.1 with h | h
        · exact absurd hgt (not_lt_of_gt (hs.2.1 h z hz))
        · exact h
      · intro h; exact ⟨p u, hp_mem u, h⟩
    rw [hEqIn, hEqOut] at hbal
    by_cases hIn : 2 / 3 < ∑ u ∈ V'.filter (fun u => u ≠ v ∧ ¬ Γ.Adj u v ∧ dist (p u) (c v) < r v), μ u
    · have huse : useExt v = true := by simp [useExt, hvsph, hIn]
      have hset : V'.filter (fun u => u ≠ v ∧ ¬ Γ.Adj u v ∧ ρL v < ‖f0 u - aL v‖) =
          V'.filter (fun u => u ≠ v ∧ ¬ Γ.Adj u v ∧ dist (p u) (c v) < r v) := by
        ext u; simp only [Finset.mem_filter]
        refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
        dsimp only [f0]
        rw [show ρL v < ‖mobiusMap x (stereoProj (p u)) - aL v‖ ↔
          ¬ ‖mobiusMap x (stereoProj (p u)) - aL v‖ ≤ ρL v from not_le.symm,
          hL_le_true v huse (p u), not_le]
      rw [hset]; exact hIn
    · have hOut : 2 / 3 < ∑ u ∈ V'.filter (fun u => u ≠ v ∧ ¬ Γ.Adj u v ∧ r v < dist (p u) (c v)), μ u :=
        hbal.resolve_left hIn
      have huse : useExt v = false := by simp [useExt, hvsph, hIn]
      have hset : V'.filter (fun u => u ≠ v ∧ ¬ Γ.Adj u v ∧ ρL v < ‖f0 u - aL v‖) =
          V'.filter (fun u => u ≠ v ∧ ¬ Γ.Adj u v ∧ r v < dist (p u) (c v)) := by
        ext u; simp only [Finset.mem_filter]
        refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
        dsimp only [f0]
        rw [show ρL v < ‖mobiusMap x (stereoProj (p u)) - aL v‖ ↔
          ¬ ‖mobiusMap x (stereoProj (p u)) - aL v‖ ≤ ρL v from not_le.symm,
          hL_le_false v huse (p u), not_le]
      rw [hset]; exact hOut
  -- Strict cap containment poset `ltCap`
  let ltCap : {v : Fin k // v ∈ V' ∧ isBall v = false} →
      {v : Fin k // v ∈ V' ∧ isBall v = false} → Prop :=
    fun u v => ∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
      ‖q - aL v.1‖ ≤ ρL v.1 → ‖q - aL u.1‖ < ρL u.1
  have hlt_rad : ∀ u v, ltCap u v → ρL v.1 < ρL u.1 := fun u v huv =>
    cap_strict_inclusion_radius_lt hd1 (haL_norm u.1) (haL_norm v.1)
      (hρL_pos u.1) (hρL_lt2 u.1) (hρL_pos v.1) (hρL_lt2 v.1) huv
  have hlt_irrefl : ∀ u, ¬ ltCap u u := fun u hu => lt_irrefl _ (hlt_rad u u hu)
  have hlt_trans : ∀ u v w, ltCap u v → ltCap v w → ltCap u w := fun u v w huv hvw q hq hqw =>
    huv q hq (le_of_lt (hvw q hq hqw))
  -- Build the `LightCapSetup` structure!
  refine ⟨
    { p := p
      p_sphere := hp_sph
      x := x
      x_norm_lt := hx_lt
      f0 := f0
      f0_eq := fun _ => rfl
      f0_norm := hf0_norm
      f0_centered := hf0_cent
      aL := aL
      ρL := ρL
      aL_norm := haL_norm
      ρL_pos := hρL_pos
      ρL_lt2 := hρL_lt2
      obj_subset_closedCap := ?_
      sphere_on_bdry := ?_
      light_mass_lt := ?_
      side_strict := ?_
      ball_pack := ?_
      ltCap := ltCap
      ltCap_def := fun _ _ => Iff.rfl
      ltCap_irrefl := hlt_irrefl
      ltCap_trans := hlt_trans
      ltCap_radius_lt := hlt_rad
      incomp_adj := ?_ }⟩
  · -- obj_subset_closedCap
    intro i z hz
    cases hb : isBall i
    · simp only [mixedObj, hb, Bool.false_eq_true, ↓reduceIte, Metric.mem_sphere] at hz
      exact le_of_eq ((hL_eq_any i z).mpr hz)
    · have huse : useExt i = false :=
        if_neg fun h => by rw [hb] at h; exact Bool.noConfusion h.1
      simp only [mixedObj, hb, ↓reduceIte, Metric.mem_closedBall] at hz
      exact (hL_le_false i huse z).mpr hz
  · -- sphere_on_bdry
    intro v _ _ z hz
    exact (hL_eq_any v z).mpr (Metric.mem_sphere.mp hz)
  · -- light_mass_lt
    intro v hv hvsph
    let Lset := V'.filter (fun u => u ≠ v ∧ ¬ Γ.Adj u v ∧ ‖f0 u - aL v‖ < ρL v)
    let Hset := V'.filter (fun u => u ≠ v ∧ ¬ Γ.Adj u v ∧ ρL v < ‖f0 u - aL v‖)
    have hdisj : Disjoint Lset Hset := by
      rw [Finset.disjoint_left]; intro u h1 h2
      linarith [(Finset.mem_filter.mp h1).2.2.2, (Finset.mem_filter.mp h2).2.2.2]
    have hsum_le : (∑ u ∈ Lset, μ u) + (∑ u ∈ Hset, μ u) ≤ 1 := by
      rw [← Finset.sum_union hdisj, ← μ.sum_eq_one]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => le_of_lt (μ.pos i))
    linarith [hheavy_mass v hv hvsph]
  · -- side_strict
    intro v _ hvsph u _ huv hnadj
    have hs := hside_euclid v hvsph u huv hnadj
    cases huse : useExt v
    · constructor
      · intro hlt z hz
        have hp_lt : dist (p u) (c v) < r v := (hL_lt_false v huse (p u)).mp hlt
        exact (hL_lt_false v huse z).mpr (hs.2.1 hp_lt z hz)
      · intro hnlt z hz
        have hp_gt : r v < dist (p u) (c v) :=
          lt_of_le_of_ne (not_lt.mp fun h => hnlt ((hL_lt_false v huse (p u)).mpr h)) hs.1.symm
        have hz_gt : r v < dist z (c v) := hs.2.2 hp_gt z hz
        by_contra hle; push Not at hle
        exact not_lt_of_ge ((hL_le_false v huse z).mp hle) hz_gt
    · constructor
      · intro hlt z hz
        have hp_gt : r v < dist (p u) (c v) := (hL_lt_true v huse (p u)).mp hlt
        exact (hL_lt_true v huse z).mpr (hs.2.2 hp_gt z hz)
      · intro hnlt z hz
        have hp_lt : dist (p u) (c v) < r v :=
          lt_of_le_of_ne (not_lt.mp fun h => hnlt ((hL_lt_true v huse (p u)).mpr h)) hs.1
        have hz_lt : dist z (c v) < r v := hs.2.1 hp_lt z hz
        by_contra hle; push Not at hle
        exact not_lt_of_ge ((hL_le_true v huse z).mp hle) hz_lt
  · -- ball_pack
    let Bset : Finset (Fin k) := V'.filter (fun i => isBall i = true)
    let eqB : Fin Bset.card ≃ Bset := (Fintype.equivFinOfCardEq (Fintype.card_coe Bset)).symm
    let wB : Fin Bset.card → ℝ := fun j =>
      1 / (((V'.filter (fun l => Γ.Adj (eqB j).1 l)).card : ℝ) + 1)
    have hpack_fin := radialCone_sharp_full
      (a := fun j : Fin Bset.card => aL (eqB j).1)
      (ha := fun j => haL_norm _)
      (ρ := fun j : Fin Bset.card => ρL (eqB j).1)
      (hρ0 := fun j => hρL_pos _)
      (hρ2 := fun j => le_of_lt (hρL_lt2 _))
      (w := wB)
      (hw := fun j => one_div_nonneg.mpr (add_nonneg (Nat.cast_nonneg _) zero_le_one))
      (P := 1) (hP := zero_le_one)
      (hply := by
        intro q hq
        let T : Finset (Fin Bset.card) := Finset.univ.filter (fun j => ‖q - aL (eqB j).1‖ < ρL (eqB j).1)
        by_cases hT : T.Nonempty
        · -- Every ball in `T` has `useExt = false`, so `q ≠ mobiusMap x northPole`!
          obtain ⟨j₀, hj₀⟩ := hT
          have hb₀ : isBall (eqB j₀).1 = true := (Finset.mem_filter.mp (eqB j₀).2).2
          have huse₀ : useExt (eqB j₀).1 = false :=
            if_neg fun h => by rw [hb₀] at h; exact Bool.noConfusion h.1
          have hq_ne_np : q ≠ mobiusMap x (northPole d) := by
            intro heq
            have hmem := (Finset.mem_filter.mp hj₀).2
            rw [heq] at hmem
            exact not_lt_of_gt (hL_np_false _ huse₀) hmem
          obtain ⟨y, hy⟩ := (hq_dichot q hq).resolve_left hq_ne_np
          -- All balls in `T` contain `y`, hence form a clique in `Γ`!
          have hclique : ∀ j₁ ∈ T, ∀ j₂ ∈ T, j₁ ≠ j₂ → Γ.Adj (eqB j₁).1 (eqB j₂).1 := by
            intro j₁ hj₁ j₂ hj₂ hne
            have hb₁ : isBall (eqB j₁).1 = true := (Finset.mem_filter.mp (eqB j₁).2).2
            have hb₂ : isBall (eqB j₂).1 = true := (Finset.mem_filter.mp (eqB j₂).2).2
            have hu₁ : useExt (eqB j₁).1 = false :=
              if_neg fun h => by rw [hb₁] at h; exact Bool.noConfusion h.1
            have hu₂ : useExt (eqB j₂).1 = false :=
              if_neg fun h => by rw [hb₂] at h; exact Bool.noConfusion h.1
            have hd₁ : dist y (c (eqB j₁).1) < r (eqB j₁).1 :=
              (hL_lt_false _ hu₁ y).mp (by rw [← hy]; exact (Finset.mem_filter.mp hj₁).2)
            have hd₂ : dist y (c (eqB j₂).1) < r (eqB j₂).1 :=
              (hL_lt_false _ hu₂ y).mp (by rw [← hy]; exact (Finset.mem_filter.mp hj₂).2)
            rw [hadj]
            refine ⟨fun h => hne (eqB.injective (Subtype.ext h)), y, ?_, ?_⟩
            · simp [mixedObj, hb₁, Metric.mem_closedBall, le_of_lt hd₁]
            · simp [mixedObj, hb₂, Metric.mem_closedBall, le_of_lt hd₂]
          have hcard_le : ∀ j ∈ T, T.card ≤ (V'.filter (fun l => Γ.Adj (eqB j).1 l)).card + 1 := by
            intro j hj
            have hsub : (T.erase j).image (fun l => (eqB l).1) ⊆
                V'.filter (fun l => Γ.Adj (eqB j).1 l) := by
              intro l hl
              obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hl
              refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (eqB l').2).1, ?_⟩
              exact hclique j hj l' (Finset.mem_of_mem_erase hl') (Finset.ne_of_mem_erase hl').symm
            have hinj : Set.InjOn (fun l => (eqB l).1) (T.erase j) := fun a _ b _ h =>
              eqB.injective (Subtype.ext h)
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hj] at h1
            have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨j, hj⟩
            omega
          calc
            ∑ j ∈ T, wB j ≤ ∑ _j ∈ T, (1 / (T.card : ℝ)) := by
              apply Finset.sum_le_sum; intro j hj
              dsimp only [wB]
              exact one_div_le_one_div_of_le (by exact_mod_cast (Finset.card_pos.mpr ⟨j, hj⟩))
                (by exact_mod_cast hcard_le j hj)
            _ = (T.card : ℝ) * (1 / (T.card : ℝ)) := by simp
            _ = 1 := mul_one_div_cancel (by
              have : 0 < T.card := Finset.card_pos.mpr ⟨j₀, hj₀⟩; exact_mod_cast (by omega : T.card ≠ 0))
        · change ∑ i ∈ T, wB i ≤ 1
          rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.sum_empty]; norm_num)
    have hsum_eq : ∑ i ∈ Bset, (1 / (((V'.filter (fun j => Γ.Adj i j)).card : ℝ) + 1)) * (ρL i) ^ d =
        ∑ j : Fin Bset.card, wB j * (ρL (eqB j).1) ^ d := by
      have h1 := Fintype.sum_equiv eqB (fun j => wB j * (ρL (eqB j).1) ^ d)
        (fun j : Bset => (1 / (((V'.filter (fun l => Γ.Adj j.1 l)).card : ℝ) + 1)) * (ρL j.1) ^ d)
        (fun _ => rfl)
      rw [h1]
      exact (Finset.sum_coe_sort Bset
        (fun i => (1 / (((V'.filter (fun l => Γ.Adj i l)).card : ℝ) + 1)) * (ρL i) ^ d)).symm
    rw [hsum_eq]; simpa using hpack_fin
  · -- incomp_adj: the 12-case Euclidean proof via `sphere_inter_sphere_nonempty_of_bounds`!
    intro q hq u v huv hqu hqv hnuv hnvu
    by_contra hnadj
    have hu_ne : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
    -- Heavy-cap intersection witness `w ∈ V'` with `f0 w ∈ H(u) ∩ H(v)`
    let Hu := V'.filter (fun w => w ≠ u.1 ∧ ¬ Γ.Adj w u.1 ∧ ρL u.1 < ‖f0 w - aL u.1‖)
    let Hv := V'.filter (fun w => w ≠ v.1 ∧ ¬ Γ.Adj w v.1 ∧ ρL v.1 < ‖f0 w - aL v.1‖)
    have hH_inter : (Hu ∩ Hv).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hdisj : Disjoint Hu Hv := Finset.disjoint_iff_inter_eq_empty.mpr hemp
      have hsum : (∑ w ∈ Hu, μ w) + (∑ w ∈ Hv, μ w) ≤ 1 := by
        rw [← Finset.sum_union hdisj, ← μ.sum_eq_one]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => le_of_lt (μ.pos i))
      linarith [hheavy_mass u.1 u.2.1 u.2.2, hheavy_mass v.1 v.2.1 v.2.2]
    obtain ⟨w, hw⟩ := hH_inter
    have hwu : ρL u.1 < ‖f0 w - aL u.1‖ := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2.2.2
    have hwv : ρL v.1 < ‖f0 w - aL v.1‖ := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2.2.2
    -- Since `¬ Γ.Adj u.1 v.1`, their spheres are disjoint!
    have hsph_disj : ¬ (Metric.sphere (c u.1) (r u.1) ∩ Metric.sphere (c v.1) (r v.1)).Nonempty := by
      intro hne; apply hnadj; rw [hadj]
      refine ⟨hu_ne, ?_⟩
      simpa [mixedObj, u.2.2, v.2.2] using hne
    -- By `sphere_inter_sphere_nonempty_of_bounds`, one of 3 strict Euclidean relations holds!
    have h3 : r u.1 + r v.1 < dist (c u.1) (c v.1) ∨
        dist (c u.1) (c v.1) + r u.1 < r v.1 ∨
        dist (c u.1) (c v.1) + r v.1 < r u.1 := by
      by_contra hall; push Not at hall
      exact hsph_disj (sphere_inter_sphere_nonempty_of_bounds hd2 (hr u.1) (hr v.1)
        hall.1 hall.2.1 hall.2.2)
    -- Helper to pull back `q ∈ L(i)` when `useExt i = false` to `y ∈ ℝ^d`
    have hpull_false : ∀ (i : Fin k), useExt i = false → ∀ (q' : EuclideanSpace ℝ (Fin (d + 1))),
        ‖q'‖ = 1 → ‖q' - aL i‖ ≤ ρL i →
        ∃ y : EuclideanSpace ℝ (Fin d), q' = mobiusMap x (stereoProj y) ∧ dist y (c i) ≤ r i := by
      intro i hi q' hq' hle
      have hne : q' ≠ mobiusMap x (northPole d) := by
        intro heq; rw [heq] at hle; exact not_lt_of_ge hle (hL_np_false i hi)
      obtain ⟨y, hy⟩ := (hq_dichot q' hq').resolve_left hne
      exact ⟨y, hy, (hL_le_false i hi y).mp (by rwa [← hy])⟩
    -- Check the 3 Euclidean configurations × 4 `(useExt u.1, useExt v.1)` orientations!
    rcases h3 with hdis | huv_in | hvu_in
    · -- Config 1: `r u + r v < dist (c u) (c v)` (exterior disjoint balls)
      cases hu_ext : useExt u.1 <;> cases hv_ext : useExt v.1
      · -- (false, false): `q ∈ L(u) ∩ L(v)` gives `y` in both open balls → contradiction!
        obtain ⟨y, hy, _⟩ := hpull_false u.1 hu_ext q hq (le_of_lt hqu)
        have h1 : dist y (c u.1) < r u.1 := (hL_lt_false u.1 hu_ext y).mp (by rwa [← hy])
        have h2 : dist y (c v.1) < r v.1 := (hL_lt_false v.1 hv_ext y).mp (by rwa [← hy])
        linarith [dist_triangle (c u.1) y (c v.1), dist_comm (c u.1) y]
      · -- (false, true): `Cl(L(u)) ⊂ L(v)`, i.e., `ltCap v u`!
        apply hnvu; intro q' hq' hq'u
        obtain ⟨y, hy, hyu⟩ := hpull_false u.1 hu_ext q' hq' hq'u
        have hyv : r v.1 < dist y (c v.1) := by
          linarith [dist_triangle (c u.1) y (c v.1), dist_comm (c u.1) y]
        rw [hy]; exact (hL_lt_true v.1 hv_ext y).mpr hyv
      · -- (true, false): `Cl(L(v)) ⊂ L(u)`, i.e., `ltCap u v`!
        apply hnuv; intro q' hq' hq'v
        obtain ⟨y, hy, hyv⟩ := hpull_false v.1 hv_ext q' hq' hq'v
        have hyu : r u.1 < dist y (c u.1) := by
          linarith [dist_triangle (c u.1) y (c v.1), dist_comm (c u.1) y]
        rw [hy]; exact (hL_lt_true u.1 hu_ext y).mpr hyu
      · -- (true, true): `p w ∈ H(u) ∩ H(v)` lies in both open balls → contradiction!
        have h1 : dist (p w) (c u.1) < r u.1 := by
          by_contra hge; push Not at hge
          exact not_lt_of_ge ((hL_le_true u.1 hu_ext (p w)).mpr hge) hwu
        have h2 : dist (p w) (c v.1) < r v.1 := by
          by_contra hge; push Not at hge
          exact not_lt_of_ge ((hL_le_true v.1 hv_ext (p w)).mpr hge) hwv
        linarith [dist_triangle (c u.1) (p w) (c v.1), dist_comm (c u.1) (p w)]
    · -- Config 2: `dist (c u) (c v) + r u < r v` (`closedBall u ⊂ openBall v`)
      cases hu_ext : useExt u.1 <;> cases hv_ext : useExt v.1
      · -- (false, false): `Cl(L(u)) ⊂ L(v)`, i.e., `ltCap v u`!
        apply hnvu; intro q' hq' hq'u
        obtain ⟨y, hy, hyu⟩ := hpull_false u.1 hu_ext q' hq' hq'u
        have hyv : dist y (c v.1) < r v.1 := by linarith [dist_triangle y (c u.1) (c v.1)]
        rw [hy]; exact (hL_lt_false v.1 hv_ext y).mpr hyv
      · -- (false, true): `q ∈ L(u) ∩ L(v)` gives `dist y c_u < r_u` and `r_v < dist y c_v`!
        obtain ⟨y, hy, _⟩ := hpull_false u.1 hu_ext q hq (le_of_lt hqu)
        have h1 : dist y (c u.1) < r u.1 := (hL_lt_false u.1 hu_ext y).mp (by rwa [← hy])
        have h2 : r v.1 < dist y (c v.1) := (hL_lt_true v.1 hv_ext y).mp (by rwa [← hy])
        linarith [dist_triangle y (c u.1) (c v.1)]
      · -- (true, false): `p w ∈ H(u) ∩ H(v)` has `dist (p w) c_u < r_u` and `r_v < dist (p w) c_v`!
        have h1 : dist (p w) (c u.1) < r u.1 := by
          by_contra hge; push Not at hge
          exact not_lt_of_ge ((hL_le_true u.1 hu_ext (p w)).mpr hge) hwu
        have h2 : r v.1 < dist (p w) (c v.1) := by
          by_contra hle; push Not at hle
          exact not_lt_of_ge ((hL_le_false v.1 hv_ext (p w)).mpr hle) hwv
        linarith [dist_triangle (p w) (c u.1) (c v.1)]
      · -- (true, true): `Cl(L(v)) ⊂ L(u)`, i.e., `ltCap u v`!
        apply hnuv; intro q' hq' hq'v
        rcases hq_dichot q' hq' with rfl | ⟨y, rfl⟩
        · exact hL_np_true u.1 hu_ext
        · have hyv : r v.1 ≤ dist y (c v.1) := (hL_le_true v.1 hv_ext y).mp hq'v
          have hyu : r u.1 < dist y (c u.1) := by linarith [dist_triangle y (c u.1) (c v.1)]
          exact (hL_lt_true u.1 hu_ext y).mpr hyu
    · -- Config 3: `dist (c u) (c v) + r v < r u` (`closedBall v ⊂ openBall u`)
      cases hu_ext : useExt u.1 <;> cases hv_ext : useExt v.1
      · -- (false, false): `Cl(L(v)) ⊂ L(u)`, i.e., `ltCap u v`!
        apply hnuv; intro q' hq' hq'v
        obtain ⟨y, hy, hyv⟩ := hpull_false v.1 hv_ext q' hq' hq'v
        have hyu : dist y (c u.1) < r u.1 := by
          linarith [dist_triangle y (c v.1) (c u.1), dist_comm (c u.1) (c v.1)]
        rw [hy]; exact (hL_lt_false u.1 hu_ext y).mpr hyu
      · -- (false, true): `p w ∈ H(u) ∩ H(v)` has `r_u < dist (p w) c_u` and `dist (p w) c_v < r_v`!
        have h1 : r u.1 < dist (p w) (c u.1) := by
          by_contra hle; push Not at hle
          exact not_lt_of_ge ((hL_le_false u.1 hu_ext (p w)).mpr hle) hwu
        have h2 : dist (p w) (c v.1) < r v.1 := by
          by_contra hge; push Not at hge
          exact not_lt_of_ge ((hL_le_true v.1 hv_ext (p w)).mpr hge) hwv
        linarith [dist_triangle (p w) (c v.1) (c u.1), dist_comm (c u.1) (c v.1)]
      · -- (true, false): `q ∈ L(u) ∩ L(v)` gives `r_u < dist y c_u` and `dist y c_v < r_v`!
        obtain ⟨y, hy, _⟩ := hpull_false v.1 hv_ext q hq (le_of_lt hqv)
        have h1 : r u.1 < dist y (c u.1) := (hL_lt_true u.1 hu_ext y).mp (by rwa [← hy])
        have h2 : dist y (c v.1) < r v.1 := (hL_lt_false v.1 hv_ext y).mp (by rwa [← hy])
        linarith [dist_triangle y (c v.1) (c u.1), dist_comm (c u.1) (c v.1)]
      · -- (true, true): `Cl(L(u)) ⊂ L(v)`, i.e., `ltCap v u`!
        apply hnvu; intro q' hq' hq'u
        rcases hq_dichot q' hq' with rfl | ⟨y, rfl⟩
        · exact hL_np_true v.1 hv_ext
        · have hyu : r u.1 ≤ dist y (c u.1) := (hL_le_true u.1 hu_ext y).mp hq'u
          have hyv : r v.1 < dist y (c v.1) := by
            linarith [dist_triangle y (c v.1) (c u.1), dist_comm (c u.1) (c v.1)]
          exact (hL_lt_true v.1 hv_ext y).mpr hyv

open Classical in
/-- **Greedy-antichain sphere cap packing (`48 · 16^d`, ZERO `L`!)**:
combining `LightCapSetup.incomp_adj`, `poset_greedy_antichain_downward_exp_le_three`, and
`radialCone_sharp_full`, for ANY probabilities `prob : V'_sph → [0, 1]` bounded by
`1 / (deg_{G'}(v) + 1)`, we have
`∑_{v : V'_sph} (prob v * ℙ[E_v]) * (ρL v)^d ≤ 48 * 16^d`! -/
theorem LightCapSetup.sphere_antichain_pack {k d : ℕ} {Γ : SimpleGraph (Fin k)}
    {isBall : Fin k → Bool} {c : Fin k → EuclideanSpace ℝ (Fin d)} {r : Fin k → ℝ}
    {V' : Finset (Fin k)} {μ : ProbMeasure k}
    (S : LightCapSetup Γ isBall c r V' μ)
    [DecidableRel S.ltCap]
    {prob : {v : Fin k // v ∈ V' ∧ isBall v = false} → ℝ}
    (hp0 : ∀ v, 0 ≤ prob v) (hp1 : ∀ v, prob v ≤ 1)
    (hp_deg : ∀ v, prob v ≤ 1 / (((V'.filter (fun u => Γ.Adj v.1 u)).card : ℝ) + 1)) :
    let qOpen := fun v =>
      ∑ ω : {v : Fin k // v ∈ V' ∧ isBall v = false} → Bool,
        bernoulliWeight prob ω *
          (if greedyOpen S.ltCap S.ltCap_irrefl S.ltCap_trans ω v then 1 else 0)
    ∑ v : {v : Fin k // v ∈ V' ∧ isBall v = false}, (prob v * qOpen v) * (S.ρL v.1) ^ d ≤
      48 * (16 : ℝ) ^ d := by
  classical
  intro qOpen
  let P := {v : Fin k // v ∈ V' ∧ isBall v = false}
  let eP : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  have hq_nn : ∀ v : P, 0 ≤ qOpen v := fun v => Finset.sum_nonneg fun ω _ =>
    mul_nonneg (bernoulliWeight_nonneg hp0 hp1 ω) (by split_ifs <;> norm_num)
  have hpack := radialCone_sharp_full
    (a := fun j : Fin (Fintype.card P) => S.aL (eP j).1)
    (ha := fun j => S.aL_norm _)
    (ρ := fun j : Fin (Fintype.card P) => S.ρL (eP j).1)
    (hρ0 := fun j => S.ρL_pos _)
    (hρ2 := fun j => le_of_lt (S.ρL_lt2 _))
    (w := fun j : Fin (Fintype.card P) => prob (eP j) * qOpen (eP j))
    (hw := fun j => mul_nonneg (hp0 _) (hq_nn _))
    (P := 3) (hP := by norm_num)
    (hply := by
      intro q hq
      let Sq : Finset P := Finset.univ.filter (fun v : P => ‖q - S.aL v.1‖ < S.ρL v.1)
      have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card P) =>
            ‖q - S.aL (eP j).1‖ < S.ρL (eP j).1), prob (eP j) * qOpen (eP j) =
          ∑ v ∈ Sq, prob v * qOpen v := by
        refine Finset.sum_bij (fun j _ => eP j) ?_ ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        · intro j₁ _ j₂ _ h; exact eP.injective h
        · intro v hv
          refine ⟨eP.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eP.apply_symm_apply v⟩
          simpa using (Finset.mem_filter.mp hv).2
        · intro _ _; rfl
      rw [hsum_eq]
      refine poset_greedy_antichain_downward_exp_le_three S.ltCap S.ltCap_irrefl S.ltCap_trans
        hp0 hp1 Sq fun v hv => ?_
      have hcard_le : (Sq.filter (fun u => ¬ S.ltCap u v ∧ ¬ S.ltCap v u)).card ≤
          (V'.filter (fun w => Γ.Adj v.1 w)).card + 1 := by
        let Inc := Sq.filter (fun u => ¬ S.ltCap u v ∧ ¬ S.ltCap v u)
        have hv_mem : v ∈ Inc :=
          Finset.mem_filter.mpr ⟨hv, S.ltCap_irrefl v, S.ltCap_irrefl v⟩
        have hsub : (Inc.erase v).image Subtype.val ⊆ V'.filter (fun w => Γ.Adj v.1 w) := by
          intro w hw
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
          have hu_inc := Finset.mem_of_mem_erase hu
          have hu_ne : u ≠ v := Finset.ne_of_mem_erase hu
          have hu_sq := (Finset.mem_filter.mp hu_inc).1
          have hu_nlt := (Finset.mem_filter.mp hu_inc).2
          refine Finset.mem_filter.mpr ⟨u.2.1, ?_⟩
          exact S.incomp_adj q hq v u hu_ne.symm
            (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hu_sq).2 hu_nlt.2 hu_nlt.1
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Subtype.val_injective,
          Finset.card_erase_of_mem hv_mem] at h1
        have hpos : 1 ≤ Inc.card := Finset.card_pos.mpr ⟨v, hv_mem⟩
        dsimp only [Inc] at hpos h1
        omega
      have hpos_inc : 0 < (Sq.filter (fun u => ¬ S.ltCap u v ∧ ¬ S.ltCap v u)).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, S.ltCap_irrefl v, S.ltCap_irrefl v⟩⟩
      exact (hp_deg v).trans (one_div_le_one_div_of_le (by exact_mod_cast hpos_inc)
        (by exact_mod_cast hcard_le)))
  have hsum_P : ∑ v : P, (prob v * qOpen v) * (S.ρL v.1) ^ d =
      ∑ j : Fin (Fintype.card P), (prob (eP j) * qOpen (eP j)) * (S.ρL (eP j).1) ^ d :=
    (Fintype.sum_equiv eP _ _ (fun _ => rfl)).symm
  rw [hsum_P]
  linarith [hpack]

end UnconditionalLightCapGeometry

/-! ### Part 7B: Unconditional Nesting-Free Spectral Bounds (`d ≥ 4` and `d = 3`, ZERO `L`!) -/

section UnconditionalMixedSpectralBounds

/-- Uncentered dual-pair bound for `gammaInfty`:
given ANY embedding `f : Fin k → Fin m → ℝ` with `μ`-variance at least `V0 > 0` and feasible
dual pair `y : Fin k → ℝ`, we have `gammaInfty (bidirectedDigraph Γ) μ (vertexCost w) ≤
(2 / V0) * ∑ i, w i * y i`. -/
private theorem gammaInfty_le_of_uncentered_dualPair {k m : ℕ}
    {Γ : SimpleGraph (Fin k)} (μ : ProbMeasure k)
    {w : Fin k → ℝ} (hw : ∀ i, 0 < w i)
    {f : Fin k → Fin m → ℝ} {y : Fin k → ℝ}
    (hy : IsFeasibleDualPair Γ f y)
    {V0 : ℝ} (hV0 : 0 < V0)
    (hvar : V0 ≤ ∑ i : Fin k, μ i *
      ∑ j : Fin m, (f i j - ∑ u : Fin k, μ u * f u j) ^ 2) :
    gammaInfty (bidirectedDigraph Γ) μ (vertexCostCapacities _ w hw) ≤
      (2 / V0) * ∑ i : Fin k, w i * y i := by
  let mean : Fin m → ℝ := fun j => ∑ u : Fin k, μ u * f u j
  let g : Fin k → Fin m → ℝ := fun i j => f i j - mean j
  set V : ℝ := ∑ i : Fin k, μ i * vecNormSq (g i)
  have hV_ge : V0 ≤ V := hvar
  have hV_pos : 0 < V := lt_of_lt_of_le hV0 hV_ge
  let b : Fin k → Fin m → ℝ := fun i j => g i j / Real.sqrt V
  have hb_cent : IsCentred μ b := by
    intro j
    dsimp only [b, g, mean]
    have h1 : ∑ i : Fin k, μ i * ((f i j - ∑ u : Fin k, μ u * f u j) / Real.sqrt V) =
        ((∑ i : Fin k, μ i * f i j) - (∑ i : Fin k, μ i) * (∑ u : Fin k, μ u * f u j)) /
          Real.sqrt V := by
      rw [sub_div, Finset.sum_div, Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [h1, μ.sum_eq_one, one_mul, sub_self, zero_div]
  have hb_norm : ∀ i, vecNormSq (b i) = vecNormSq (g i) / V := by
    intro i; unfold vecNormSq b
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro j _
    rw [div_pow, Real.sq_sqrt (le_of_lt hV_pos)]
  have hb_dist : ∀ u v, sqDist b u v = sqDist f u v / V := by
    intro u v; unfold sqDist b g
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro j _
    have hsub : f u j - mean j - (f v j - mean j) = f u j - f v j := by ring
    rw [← sub_div, hsub, div_pow, Real.sq_sqrt (le_of_lt hV_pos)]
  obtain ⟨f', hf'_norm, hf'_dist, hf'_cent⟩ := compress_embedding μ b
  have hf'_unit : IsUnitEmbedding μ f' := by
    refine ⟨hf'_cent hb_cent, ?_⟩
    unfold normSq
    have h1 : ∑ i : Fin k, μ i * vecNormSq (f' i) = V / V := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _
      rw [hf'_norm i, hb_norm i]; ring
    rw [h1, div_self (ne_of_gt hV_pos)]
  let y' : Fin k → ℝ := fun i => y i / V
  have hy'_feas : IsFeasibleDualPair Γ f' y' := by
    refine ⟨fun i => div_nonneg (hy.1 i) (le_of_lt hV_pos), fun u v huv => ?_⟩
    rw [hf'_dist u v, hb_dist u v]
    dsimp only [y']; rw [← add_div]
    exact div_le_div_of_nonneg_right (hy.2 u v huv) (le_of_lt hV_pos)
  have hbi := isBidirectedOf_bidirectedDigraph Γ
  have h1 := (gammaInfty_le_of_unit _ μ (vertexCostCapacities _ w hw) hf'_unit).trans
    (embedCost_le_two_dualPair hbi.adj_of_arc hw hy'_feas)
  have hsum_nn : 0 ≤ ∑ i : Fin k, w i * y i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hw i)) (hy.1 i)
  have h2 : 2 * ∑ i : Fin k, w i * y' i = (2 / V) * ∑ i : Fin k, w i * y i := by
    dsimp only [y']; rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [h2] at h1
  have hdiv : 2 / V ≤ 2 / V0 := div_le_div_of_nonneg_left (by norm_num) hV0 hV_ge
  exact h1.trans (mul_le_mul_of_nonneg_right hdiv hsum_nn)

/-- Variance identity for `f : Fin k → Fin m → ℝ`:
`∑ i, μ i * ∑ j, (f i j - mean j)² = (∑ i, μ i * ∑ j, (f i j)²) - ∑ j, (mean j)²`. -/
private lemma variance_eq_secondMoment_sub_meanSq {k m : ℕ} (μ : ProbMeasure k)
    (f : Fin k → Fin m → ℝ) :
    (∑ i : Fin k, μ i * ∑ j : Fin m, (f i j - ∑ u : Fin k, μ u * f u j) ^ 2) =
      (∑ i : Fin k, μ i * ∑ j : Fin m, (f i j) ^ 2) -
        ∑ j : Fin m, (∑ u : Fin k, μ u * f u j) ^ 2 := by
  let mean : Fin m → ℝ := fun j => ∑ u : Fin k, μ u * f u j
  have hswap : ∀ g : Fin k → Fin m → ℝ,
      ∑ i : Fin k, μ i * ∑ j : Fin m, g i j = ∑ j : Fin m, ∑ i : Fin k, μ i * g i j := by
    intro g; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [hswap, hswap, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro j _
  have hexp : ∀ i : Fin k, μ i * (f i j - mean j) ^ 2 =
      μ i * (f i j) ^ 2 - 2 * mean j * (μ i * f i j) + (mean j) ^ 2 * μ i := fun i => by ring
  have h1 : ∑ i : Fin k, μ i * (f i j - mean j) ^ 2 =
      ∑ i : Fin k, (μ i * (f i j) ^ 2 - 2 * mean j * (μ i * f i j) + (mean j) ^ 2 * μ i) :=
    Finset.sum_congr rfl fun i _ => hexp i
  rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    μ.sum_eq_one]
  dsimp only [mean]; ring

open Classical in
/-- Deterministic per-realization dual cost `y_ω` for the random-antichain embedding. -/
private noncomputable def lightCapDualY {k d : ℕ} {Γ : SimpleGraph (Fin k)}
    {isBall : Fin k → Bool} {c : Fin k → EuclideanSpace ℝ (Fin d)} {r : Fin k → ℝ}
    {V' : Finset (Fin k)} {μ : ProbMeasure k}
    (S : LightCapSetup Γ isBall c r V' μ)
    (ω : {v : Fin k // v ∈ V' ∧ isBall v = false} → Bool) (u : Fin k) : ℝ :=
  if hu : u ∈ V' then
    (if isBall u = true then 16 * (S.ρL u) ^ 2
     else if hsph : isBall u = false then
       if greedyOpen S.ltCap S.ltCap_irrefl S.ltCap_trans ω ⟨u, hu, hsph⟩
       then 16 * (S.ρL u) ^ 2 else 0
     else 0) +
    64 * ∑ v ∈ Finset.univ.filter (fun v : {v : Fin k // v ∈ V' ∧ isBall v = false} =>
      greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans ω v = true ∧
      (u = v.1 ∨ Γ.Adj u v.1)), (S.ρL v.1) ^ 2
  else 4

open Classical in
/-- Per-realization spectral bound: for EVERY `ω`, the sequential antichain embedding `f_R(ω)`
has `Var_μ(f_R) ≥ 1 / 9` and feasible dual pair `lightCapDualY S ω`, giving
`gammaInfty (bidirectedDigraph Γ) μ (vertexCost w) ≤ 18 * ∑ u, w u * lightCapDualY S ω u`. -/
private theorem mixedBallSphere_per_omega_gammaInfty_le {k d : ℕ}
    {Γ : SimpleGraph (Fin k)}
    {isBall : Fin k → Bool} {c : Fin k → EuclideanSpace ℝ (Fin d)} {r : Fin k → ℝ}
    (hadj : ∀ u v, Γ.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    {V' : Finset (Fin k)} {μ : ProbMeasure k}
    (hV'_small : 2 / 3 < ∑ i ∈ V', μ i)
    {w : Fin k → ℝ} (hw : ∀ i, 0 < w i)
    (S : LightCapSetup Γ isBall c r V' μ)
    (ω : {v : Fin k // v ∈ V' ∧ isBall v = false} → Bool) :
    gammaInfty (bidirectedDigraph Γ) μ (vertexCostCapacities _ w hw) ≤
      18 * ∑ u : Fin k, w u * lightCapDualY S ω u := by
  let P := {v : Fin k // v ∈ V' ∧ isBall v = false}
  let yOf : (P → Bool) → Fin k → ℝ := lightCapDualY S
  change gammaInfty (bidirectedDigraph Γ) μ (vertexCostCapacities _ w hw) ≤
    18 * ∑ u : Fin k, w u * yOf ω u
  -- Strict linear order `gtRad` on `P` (largest `ρL` first, ties broken by vertex index)
  let gtRad : P → P → Prop := fun u v =>
    S.ρL v.1 < S.ρL u.1 ∨ (S.ρL u.1 = S.ρL v.1 ∧ u.1.val < v.1.val)
  have hgt_irrefl : ∀ u : P, ¬ gtRad u u := fun u h => by
    rcases h with h | ⟨_, h⟩
    · exact lt_irrefl _ h
    · exact lt_irrefl _ h
  have hgt_trans : ∀ u v w : P, gtRad u v → gtRad v w → gtRad u w := by
    intro u v w huv hvw
    rcases huv with h1 | ⟨e1, h1⟩ <;> rcases hvw with h2 | ⟨e2, h2⟩
    · exact Or.inl (lt_trans h2 h1)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, lt_trans h1 h2⟩
  have hgt_trich : ∀ u v : P, u = v ∨ gtRad u v ∨ gtRad v u := by
    intro u v
    rcases lt_trichotomy (S.ρL v.1) (S.ρL u.1) with hlt | heq | hgt
    · exact Or.inr (Or.inl (Or.inl hlt))
    · rcases lt_trichotomy u.1.val v.1.val with hv1 | hv2 | hv3
      · exact Or.inr (Or.inl (Or.inr ⟨heq.symm, hv1⟩))
      · exact Or.inl (Subtype.ext (Fin.ext hv2))
      · exact Or.inr (Or.inr (Or.inr ⟨heq, hv3⟩))
    · exact Or.inr (Or.inr (Or.inl hgt))
  have hgt_rad_le : ∀ u v : P, gtRad u v → S.ρL v.1 ≤ S.ρL u.1 := fun u v h => by
    rcases h with h | ⟨e, _⟩
    · exact le_of_lt h
    · exact le_of_eq e.symm
  -- Every nonempty `T : Finset P` has a unique `gtRad`-minimum element!
  have hex_gtMin : ∀ (T : Finset P), T.Nonempty →
      ∃ v ∈ T, ∀ v' ∈ T, v = v' ∨ gtRad v v' := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | @insert a s ha ih =>
      intro _
      by_cases hs : s.Nonempty
      · obtain ⟨b, hb, hmin⟩ := ih hs
        rcases hgt_trich a b with rfl | hab | hba
        · exact ⟨a, Finset.mem_insert_self _ _, fun v' hv' => by
            rcases Finset.mem_insert.mp hv' with rfl | hv's
            · exact Or.inl rfl
            · exact hmin v' hv's⟩
        · exact ⟨a, Finset.mem_insert_self _ _, fun v' hv' => by
            rcases Finset.mem_insert.mp hv' with rfl | hv's
            · exact Or.inl rfl
            · rcases hmin v' hv's with rfl | hbv'
              · exact Or.inr hab
              · exact Or.inr (hgt_trans a b v' hab hbv')⟩
        · exact ⟨b, Finset.mem_insert_of_mem hb, fun v' hv' => by
            rcases Finset.mem_insert.mp hv' with rfl | hv's
            · exact Or.inr hba
            · exact hmin v' hv's⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
        exact ⟨a, Finset.mem_singleton_self a, fun v' hv' => Or.inl (Finset.mem_singleton.mp hv').symm⟩
  let Rset : Finset P := Finset.univ.filter
    (fun v : P => greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans ω v = true)
  let claim (u : Fin k) : Finset P :=
    Rset.filter (fun v : P => u = v.1 ∨ Γ.Adj u v.1 ∨ ‖S.f0 u - S.aL v.1‖ < S.ρL v.1)
  -- Choose `owner u` = unique `gtRad`-minimum of `claim u` when `claim u` is nonempty
  let owner (u : Fin k) (h : (claim u).Nonempty) : P := Classical.choose (hex_gtMin (claim u) h)
  have howner_mem : ∀ u (h : (claim u).Nonempty), owner u h ∈ claim u :=
    fun u h => (Classical.choose_spec (hex_gtMin (claim u) h)).1
  have howner_min : ∀ u (h : (claim u).Nonempty), ∀ v' ∈ claim u,
      owner u h = v' ∨ gtRad (owner u h) v' :=
    fun u h => (Classical.choose_spec (hex_gtMin (claim u) h)).2
  -- Sealed interior `Iset v` for each `v : P`
  let inI (u : Fin k) (v : P) : Prop :=
    u ∈ V' ∧ ∃ h : (claim u).Nonempty, owner u h = v ∧ u ≠ v.1 ∧ ¬ Γ.Adj u v.1
  let Iset (v : P) : Finset (Fin k) := V'.filter (fun u => inI u v)
  have hinI_uniq : ∀ u v₁ v₂, inI u v₁ → inI u v₂ → v₁ = v₂ := by
    intro u v₁ v₂ ⟨_, h1, e1, _, _⟩ ⟨_, h2, e2, _, _⟩
    rw [← e1, ← e2]
  have hinI_light : ∀ u v, inI u v → ‖S.f0 u - S.aL v.1‖ < S.ρL v.1 := by
    intro u v ⟨_, h, heq, hne, hnadj⟩
    have hmem := howner_mem u h
    rw [heq] at hmem
    rcases (Finset.mem_filter.mp hmem).2 with h1 | h2 | h3
    · exact absurd h1 hne
    · exact absurd h2 hnadj
    · exact h3
  have hI_mass_lt : ∀ v : P, ∑ u ∈ Iset v, μ u < 1 / 3 := by
    intro v
    have hsub : Iset v ⊆ V'.filter (fun u => u ≠ v.1 ∧ ¬ Γ.Adj u v.1 ∧
        ‖S.f0 u - S.aL v.1‖ < S.ρL v.1) := by
      intro u hu
      have hu' := Finset.mem_filter.mp hu
      obtain ⟨_, h, heq, hne, hnadj⟩ := hu'.2
      exact Finset.mem_filter.mpr ⟨hu'.1, hne, hnadj, hinI_light u v hu'.2⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_of_lt (μ.pos _))).trans_lt
      (S.light_mass_lt v.1 v.2.1 v.2.2)
  -- Centroid `bCent v` of `Iset v`
  let bCent (v : P) : EuclideanSpace ℝ (Fin (d + 1)) :=
    (1 / ∑ u ∈ Iset v, μ u) • ∑ u ∈ Iset v, μ u • S.f0 u
  have hbCent_dist : ∀ v : P, (Iset v).Nonempty → ‖bCent v - S.aL v.1‖ ≤ S.ρL v.1 := by
    intro v hne
    set Wv : ℝ := ∑ u ∈ Iset v, μ u
    have hWv_pos : 0 < Wv := Finset.sum_pos (fun u _ => μ.pos u) hne
    have hdiff : bCent v - S.aL v.1 =
        (1 / Wv) • ∑ u ∈ Iset v, μ u • (S.f0 u - S.aL v.1) := by
      dsimp only [bCent, Wv]
      have h1 : ∑ u ∈ Iset v, μ u • (S.f0 u - S.aL v.1) =
          (∑ u ∈ Iset v, μ u • S.f0 u) - (∑ u ∈ Iset v, μ u) • S.aL v.1 := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      rw [h1, smul_sub, smul_smul, one_div_mul_cancel (ne_of_gt hWv_pos), one_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hWv_pos)]
    have htri : ‖∑ u ∈ Iset v, μ u • (S.f0 u - S.aL v.1)‖ ≤ Wv * S.ρL v.1 := by
      calc ‖∑ u ∈ Iset v, μ u • (S.f0 u - S.aL v.1)‖
          ≤ ∑ u ∈ Iset v, ‖μ u • (S.f0 u - S.aL v.1)‖ := norm_sum_le _ _
        _ ≤ ∑ u ∈ Iset v, μ u * S.ρL v.1 := by
            refine Finset.sum_le_sum fun u hu => ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (μ.pos u)]
            exact mul_le_mul_of_nonneg_left
              (le_of_lt (hinI_light u v (Finset.mem_filter.mp hu).2)) (le_of_lt (μ.pos u))
        _ = Wv * S.ρL v.1 := (Finset.sum_mul _ _ _).symm
    calc (1 / Wv) * ‖∑ u ∈ Iset v, μ u • (S.f0 u - S.aL v.1)‖
        ≤ (1 / Wv) * (Wv * S.ρL v.1) :=
          mul_le_mul_of_nonneg_left htri (le_of_lt (one_div_pos.mpr hWv_pos))
      _ = S.ρL v.1 := by field_simp [ne_of_gt hWv_pos]
  -- Define `gVec : Fin k → ℝ^{d+1}` and `hVec : Fin k → Fin k → ℝ`
  let gVec (u : Fin k) : EuclideanSpace ℝ (Fin (d + 1)) :=
    if hu : u ∈ V' then
      if hc : (claim u).Nonempty then
        let v := owner u hc
        if u = v.1 ∨ Γ.Adj u v.1 then S.f0 u
        else if S.ρL v.1 ≤ 1 / 2 then bCent v else 0
      else S.f0 u
    else 0
  let hVec (u : Fin k) (j : Fin k) : ℝ :=
    if hu : u ∈ V' then
      if hc : (claim u).Nonempty then
        let v := owner u hc
        if ¬ (u = v.1 ∨ Γ.Adj u v.1) ∧ 1 / 2 < S.ρL v.1 ∧ j = v.1 then 1 else 0
      else 0
    else 0
  -- Combined embedding `fR : Fin k → Fin ((d + 1) + k) → ℝ`
  let fR : Fin k → Fin ((d + 1) + k) → ℝ := fun u =>
    Fin.addCases (fun j => (gVec u).ofLp j) (fun j => hVec u j)
  -- 1. Key Radius Domination Lemma for unfrozen `u ∈ V'` (i.e. `¬ ∃ v, inI u v`)
  have hdom_unfrozen : ∀ u ∈ V', (∀ v : P, ¬ inI u v) →
      16 * (S.ρL u) ^ 2 ≤ yOf ω u := by
    intro u huV' hnotI
    dsimp only [yOf, lightCapDualY]
    rw [dif_pos huV']
    by_cases hb : isBall u = true
    · rw [if_pos hb]
      have hnn : 0 ≤ 64 * ∑ v ∈ Finset.univ.filter (fun v : P =>
          greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans ω v = true ∧
          (u = v.1 ∨ Γ.Adj u v.1)), (S.ρL v.1) ^ 2 :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      linarith
    · have hbf : isBall u = false := Bool.eq_false_iff.mpr hb
      rw [if_neg hb, dif_pos hbf]
      by_cases hop : greedyOpen S.ltCap S.ltCap_irrefl S.ltCap_trans ω ⟨u, huV', hbf⟩
      · rw [if_pos hop]
        have hnn : 0 ≤ 64 * ∑ v ∈ Finset.univ.filter (fun v : P =>
            greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans ω v = true ∧
            (u = v.1 ∨ Γ.Adj u v.1)), (S.ρL v.1) ^ 2 :=
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        linarith
      · rw [if_neg hop, zero_add]
        unfold greedyOpen at hop; push Not at hop
        obtain ⟨z, hzu, hz_true⟩ := hop
        have hzR : z ∈ Rset := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Bool.eq_true_of_not_eq_false hz_true⟩
        have hu_in_Lz : ‖S.f0 u - S.aL z.1‖ < S.ρL z.1 := by
          refine (S.ltCap_def z ⟨u, huV', hbf⟩).mp hzu (S.f0 u) (S.f0_norm u) ?_
          rw [S.f0_eq u]
          exact le_of_eq (S.sphere_on_bdry u huV' hbf (S.p u) (Metric.mem_sphere.mpr (S.p_sphere u)))
        have hz_claim : z ∈ claim u :=
          Finset.mem_filter.mpr ⟨hzR, Or.inr (Or.inr hu_in_Lz)⟩
        have hc_ne : (claim u).Nonempty := ⟨z, hz_claim⟩
        set v' := owner u hc_ne
        have hv'_mem := howner_mem u hc_ne
        have hv'_R : greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans ω v' = true :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hv'_mem).1).2
        have hv'_nb : u = v'.1 ∨ Γ.Adj u v'.1 := by
          by_contra hnot; push Not at hnot
          exact hnotI v' ⟨huV', hc_ne, rfl, hnot.1, hnot.2⟩
        have hrad_le : S.ρL z.1 ≤ S.ρL v'.1 := by
          rcases howner_min u hc_ne z hz_claim with rfl | hgt
          · exact le_refl _
          · exact hgt_rad_le v' z hgt
        have hrad_u : S.ρL u < S.ρL v'.1 :=
          lt_of_lt_of_le (S.ltCap_radius_lt z ⟨u, huV', hbf⟩ hzu) hrad_le
        have hsingle : (S.ρL v'.1) ^ 2 ≤ ∑ v ∈ Finset.univ.filter (fun v : P =>
            greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans ω v = true ∧
            (u = v.1 ∨ Γ.Adj u v.1)), (S.ρL v.1) ^ 2 :=
          Finset.single_le_sum (f := fun v : P => (S.ρL v.1) ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ v', hv'_R, hv'_nb⟩)
        have hsq : (S.ρL u) ^ 2 ≤ (S.ρL v'.1) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt (S.ρL_pos u)) (le_of_lt hrad_u) 2
        linarith [sq_nonneg (S.ρL u)]
  -- Helper: `yOf ω u ≥ 0`
  have hyOf_nn : ∀ u : Fin k, 0 ≤ yOf ω u := by
    intro u; dsimp only [yOf, lightCapDualY]
    split_ifs with h1 h2 h3 h4
    · exact add_nonneg (by positivity)
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    · exact add_nonneg (by positivity)
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    · exact add_nonneg (le_refl 0)
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    · exact add_nonneg (le_refl 0)
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    · norm_num
  -- Helper: `sqDist fR u w = ‖gVec u - gVec w‖^2 + ∑ j, (hVec u j - hVec w j)^2`
  have hsqDist_fR : ∀ u w : Fin k,
      sqDist fR u w = ‖gVec u - gVec w‖ ^ 2 + ∑ j : Fin k, (hVec u j - hVec w j) ^ 2 := by
    intro u w; unfold sqDist fR
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    congr 1
    rw [PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl; intro j _
    simp [Real.norm_eq_abs, sq_abs]
  -- Helper: `‖gVec u‖ ≤ 1` and `∑ j, (hVec u j)^2 ≤ 1`, and in fact `‖gVec u‖^2 + ∑ (hVec u)^2 ≤ 1`
  have hfR_norm_le1 : ∀ u : Fin k, ‖gVec u‖ ^ 2 + ∑ j : Fin k, (hVec u j) ^ 2 ≤ 1 := by
    intro u
    by_cases huV' : u ∈ V'
    · by_cases hc : (claim u).Nonempty
      · set v := owner u hc
        by_cases hnb : u = v.1 ∨ Γ.Adj u v.1
        · have hg : gVec u = S.f0 u := by dsimp only [gVec]; rw [dif_pos huV', dif_pos hc, if_pos hnb]
          have hh : ∀ j, hVec u j = 0 := fun j => by
            dsimp only [hVec]; rw [dif_pos huV', dif_pos hc, if_neg (by tauto)]
          rw [hg, S.f0_norm u]; simp [hh]
        · by_cases hrad : S.ρL v.1 ≤ 1 / 2
          · have hg : gVec u = bCent v := by
              dsimp only [gVec]; rw [dif_pos huV', dif_pos hc, if_neg hnb, if_pos hrad]
            have hh : ∀ j, hVec u j = 0 := fun j => by
              dsimp only [hVec]; rw [dif_pos huV', dif_pos hc, if_neg (fun h => by linarith [h.2.1])]
            have huI : u ∈ Iset v := Finset.mem_filter.mpr
              ⟨huV', huV', hc, rfl, (not_or.mp hnb).1, (not_or.mp hnb).2⟩
            have hb_le1 : ‖bCent v‖ ≤ 1 := by
              set Wv : ℝ := ∑ a ∈ Iset v, μ a
              have hWv_pos : 0 < Wv := Finset.sum_pos (fun a _ => μ.pos a) ⟨u, huI⟩
              dsimp only [bCent]
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hWv_pos)]
              have htri : ‖∑ a ∈ Iset v, μ a • S.f0 a‖ ≤ Wv := by
                calc ‖∑ a ∈ Iset v, μ a • S.f0 a‖
                    ≤ ∑ a ∈ Iset v, ‖μ a • S.f0 a‖ := norm_sum_le _ _
                  _ = Wv := Finset.sum_congr rfl fun a _ => by
                      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (μ.pos a), S.f0_norm a, mul_one]
              calc (1 / Wv) * ‖∑ a ∈ Iset v, μ a • S.f0 a‖ ≤ (1 / Wv) * Wv :=
                    mul_le_mul_of_nonneg_left htri (le_of_lt (one_div_pos.mpr hWv_pos))
                _ = 1 := one_div_mul_cancel (ne_of_gt hWv_pos)
            rw [hg]; simp only [hh, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, add_zero]
            nlinarith [norm_nonneg (bCent v)]
          · push Not at hrad
            have hg : gVec u = 0 := by
              dsimp only [gVec]; rw [dif_pos huV', dif_pos hc, if_neg hnb, if_neg (not_le.mpr hrad)]
            have hh : ∑ j : Fin k, (hVec u j) ^ 2 = 1 := by
              rw [Finset.sum_eq_single v.1]
              · dsimp only [hVec]; rw [dif_pos huV', dif_pos hc, if_pos ⟨hnb, hrad, rfl⟩]; norm_num
              · intro j _ hj; dsimp only [hVec]
                rw [dif_pos huV', dif_pos hc, if_neg (fun h => hj h.2.2)]; norm_num
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hg, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, hh]
      · have hg : gVec u = S.f0 u := by dsimp only [gVec]; rw [dif_pos huV', dif_neg hc]
        have hh : ∀ j, hVec u j = 0 := fun j => by dsimp only [hVec]; rw [dif_pos huV', dif_neg hc]
        rw [hg, S.f0_norm u]; simp [hh]
    · have hg : gVec u = 0 := by dsimp only [gVec]; rw [dif_neg huV']
      have hh : ∀ j, hVec u j = 0 := fun j => by dsimp only [hVec]; rw [dif_neg huV']
      rw [hg, norm_zero]; simp [hh]
  -- Helper: if `u ∈ Iset v` and `w ∈ V'` with `Γ.Adj u w`, then `v ∈ claim w`!
  have hclaim_of_adj_I : ∀ u v w, inI u v → w ∈ V' → Γ.Adj u w → v ∈ claim w := by
    intro u v w hin hwV' hadjuw
    obtain ⟨huV', hc, heq, huv, hnadj_uv⟩ := hin
    have hvR : v ∈ Rset := (Finset.mem_filter.mp (heq ▸ howner_mem u hc)).1
    refine Finset.mem_filter.mpr ⟨hvR, ?_⟩
    by_cases hwv : w = v.1
    · exact Or.inl hwv
    · by_cases hadjwv : Γ.Adj w v.1
      · exact Or.inr (Or.inl hadjwv)
      · right; right
        by_contra hnlt
        obtain ⟨_, z, hzu, hzw⟩ := (hadj u w).mp hadjuw
        have h1 := (S.side_strict v.1 v.2.1 v.2.2 u huV' huv hnadj_uv).1
          (hinI_light u v ⟨huV', hc, heq, huv, hnadj_uv⟩) z hzu
        have h2 := (S.side_strict v.1 v.2.1 v.2.2 w hwV' hwv hadjwv).2 hnlt z hzw
        linarith
  -- 2. Dual pair feasibility: `IsFeasibleDualPair Γ fR (yOf ω)`!
  have hy_feas : IsFeasibleDualPair Γ fR (yOf ω) := by
    refine ⟨hyOf_nn, fun u w hadjuw => ?_⟩
    -- Case A: `u ∉ V'` or `w ∉ V'`
    by_cases hV'both : u ∈ V' ∧ w ∈ V'
    · obtain ⟨huV', hwV'⟩ := hV'both
      -- Symmetric helper for `u ∈ Iset v` and `w` unfrozen
      have hI_unfrozen : ∀ a b : Fin k, ∀ v : P, a ∈ V' → b ∈ V' → Γ.Adj a b →
          inI a v → (∀ v' : P, ¬ inI b v') → sqDist fR a b ≤ yOf ω a + yOf ω b := by
        intro a b v haV' hbV' hab hin_a hnotI_b
        have hv_claim_b : v ∈ claim b := hclaim_of_adj_I a v b hin_a hbV' hab
        have hcb : (claim b).Nonempty := ⟨v, hv_claim_b⟩
        set v' := owner b hcb
        have hv'_mem := howner_mem b hcb
        have hv'_R : greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans ω v' = true :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hv'_mem).1).2
        have hv'_nb : b = v'.1 ∨ Γ.Adj b v'.1 := by
          by_contra hnot; push Not at hnot
          exact hnotI_b v' ⟨hbV', hcb, rfl, hnot.1, hnot.2⟩
        have hrad_le : S.ρL v.1 ≤ S.ρL v'.1 := by
          rcases howner_min b hcb v hv_claim_b with rfl | hgt
          · exact le_refl _
          · exact hgt_rad_le v' v hgt
        have hv'_in_y : 64 * (S.ρL v'.1) ^ 2 ≤ 64 * ∑ z ∈ Finset.univ.filter (fun z : P =>
            greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans ω z = true ∧
            (b = z.1 ∨ Γ.Adj b z.1)), (S.ρL z.1) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun z : P => (S.ρL z.1) ^ 2) (fun _ _ => sq_nonneg _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ v', hv'_R, hv'_nb⟩))
            (by norm_num)
        have hgb : gVec b = S.f0 b := by
          dsimp only [gVec]; rw [dif_pos hbV', dif_pos hcb, if_pos hv'_nb]
        have hhb : ∀ j, hVec b j = 0 := fun j => by
          dsimp only [hVec]; rw [dif_pos hbV', dif_pos hcb, if_neg (by tauto)]
        obtain ⟨_, hca, heqa, hav, hnadj_av⟩ := hin_a
        have hnotnb_a : ¬ (a = v.1 ∨ Γ.Adj a v.1) := fun h => h.elim hav hnadj_av
        by_cases hrad : S.ρL v.1 ≤ 1 / 2
        · -- Small cap: `gVec a = bCent v`, `hVec a = 0`
          have hga : gVec a = bCent v := by
            dsimp only [gVec]; rw [dif_pos haV', dif_pos hca, heqa, if_neg hnotnb_a, if_pos hrad]
          have hha : ∀ j, hVec a j = 0 := fun j => by
            dsimp only [hVec]; rw [dif_pos haV', dif_pos hca, heqa,
              if_neg (fun h => by linarith [h.2.1])]
          rw [hsqDist_fR, hga, hgb]
          simp only [hha, hhb, sub_self, zero_pow (by norm_num : 2 ≠ 0),
            Finset.sum_const_zero, add_zero]
          obtain ⟨_, z, hza, hzb⟩ := (hadj a b).mp hab
          let qz := mobiusMap S.x (stereoProj z)
          have hqz_v : ‖qz - S.aL v.1‖ < S.ρL v.1 :=
            (S.side_strict v.1 v.2.1 v.2.2 a haV' hav hnadj_av).1
              (hinI_light a v ⟨haV', hca, heqa, hav, hnadj_av⟩) z hza
          have hb_dist : ‖bCent v - S.aL v.1‖ ≤ S.ρL v.1 :=
            hbCent_dist v ⟨a, Finset.mem_filter.mpr ⟨haV', haV', hca, heqa, hav, hnadj_av⟩⟩
          have hqz_b : ‖qz - S.aL b‖ ≤ S.ρL b := S.obj_subset_closedCap b z hzb
          have hf0_b : ‖S.f0 b - S.aL b‖ ≤ S.ρL b := by
            rw [S.f0_eq b]
            refine S.obj_subset_closedCap b (S.p b) ?_
            cases hbb : isBall b
            · simp only [mixedObj, Bool.false_eq_true, ↓reduceIte, Metric.mem_sphere]
              exact S.p_sphere b
            · simp only [mixedObj, ↓reduceIte, Metric.mem_closedBall]
              exact le_of_eq (S.p_sphere b)
          have hd1 : ‖bCent v - qz‖ ≤ 2 * S.ρL v.1 := by
            rw [show bCent v - qz = (bCent v - S.aL v.1) - (qz - S.aL v.1) by abel]
            exact (norm_sub_le _ _).trans (by linarith)
          have hd2' : ‖qz - S.f0 b‖ ≤ 2 * S.ρL b := by
            rw [show qz - S.f0 b = (qz - S.aL b) - (S.f0 b - S.aL b) by abel]
            exact (norm_sub_le _ _).trans (by linarith)
          have htri : ‖bCent v - S.f0 b‖ ≤ 2 * S.ρL v.1 + 2 * S.ρL b := by
            rw [show bCent v - S.f0 b = (bCent v - qz) + (qz - S.f0 b) by abel]
            exact (norm_add_le _ _).trans (add_le_add hd1 hd2')
          have hsq : ‖bCent v - S.f0 b‖ ^ 2 ≤ 8 * (S.ρL v.1) ^ 2 + 8 * (S.ρL b) ^ 2 := by
            have h1 : ‖bCent v - S.f0 b‖ ^ 2 ≤ (2 * S.ρL v.1 + 2 * S.ρL b) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
            have h2 : (2 * S.ρL v.1 + 2 * S.ρL b) ^ 2 ≤ 8 * (S.ρL v.1) ^ 2 + 8 * (S.ρL b) ^ 2 := by
              linarith [sq_nonneg (2 * S.ρL v.1 - 2 * S.ρL b)]
            exact h1.trans h2
          have hsq_v : (S.ρL v.1) ^ 2 ≤ (S.ρL v'.1) ^ 2 :=
            pow_le_pow_left₀ (le_of_lt (S.ρL_pos v.1)) hrad_le 2
          -- Bound `8 * (S.ρL v.1)^2 + 8 * (S.ρL b)^2 ≤ yOf ω b` without double-counting!
          have hyb_bound : 8 * (S.ρL v.1) ^ 2 + 8 * (S.ρL b) ^ 2 ≤ yOf ω b := by
            dsimp only [yOf, lightCapDualY]; rw [dif_pos hbV']
            by_cases hbb : isBall b = true
            · rw [if_pos hbb]; linarith [sq_nonneg (S.ρL v.1), sq_nonneg (S.ρL b)]
            · have hbbf : isBall b = false := Bool.eq_false_iff.mpr hbb
              rw [if_neg hbb, dif_pos hbbf]
              by_cases hop : greedyOpen S.ltCap S.ltCap_irrefl S.ltCap_trans ω ⟨b, hbV', hbbf⟩
              · rw [if_pos hop]; linarith [sq_nonneg (S.ρL v.1), sq_nonneg (S.ρL b)]
              · rw [if_neg hop, zero_add]
                unfold greedyOpen at hop; push Not at hop
                obtain ⟨z0, hz0b, hz0_true⟩ := hop
                have hz0R : z0 ∈ Rset := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Bool.eq_true_of_not_eq_false hz0_true⟩
                have hb_in_Lz0 : ‖S.f0 b - S.aL z0.1‖ < S.ρL z0.1 := by
                  refine (S.ltCap_def z0 ⟨b, hbV', hbbf⟩).mp hz0b (S.f0 b) (S.f0_norm b) ?_
                  rw [S.f0_eq b]
                  exact le_of_eq (S.sphere_on_bdry b hbV' hbbf (S.p b)
                    (Metric.mem_sphere.mpr (S.p_sphere b)))
                have hz0_claim : z0 ∈ claim b :=
                  Finset.mem_filter.mpr ⟨hz0R, Or.inr (Or.inr hb_in_Lz0)⟩
                have hrad_z0 : S.ρL z0.1 ≤ S.ρL v'.1 := by
                  rcases howner_min b hcb z0 hz0_claim with rfl | hgt
                  · exact le_refl _
                  · exact hgt_rad_le v' z0 hgt
                have hrad_b : S.ρL b < S.ρL v'.1 :=
                  lt_of_lt_of_le (S.ltCap_radius_lt z0 ⟨b, hbV', hbbf⟩ hz0b) hrad_z0
                have hsq_b : (S.ρL b) ^ 2 ≤ (S.ρL v'.1) ^ 2 :=
                  pow_le_pow_left₀ (le_of_lt (S.ρL_pos b)) (le_of_lt hrad_b) 2
                linarith [sq_nonneg (S.ρL v'.1)]
          linarith [hyOf_nn a]
        · -- Large cap (`S.ρL v.1 > 1/2`): `gVec a = 0`, `hVec a = e_{v.1}`, `sqDist ≤ 2 ≤ 8 ρ_v²`
          push Not at hrad
          have hga : gVec a = 0 := by
            dsimp only [gVec]
            rw [dif_pos haV', dif_pos hca, heqa, if_neg hnotnb_a, if_neg (not_le.mpr hrad)]
          have hha_sq : ∑ j : Fin k, (hVec a j) ^ 2 = 1 := by
            rw [Finset.sum_eq_single v.1]
            · dsimp only [hVec]; rw [dif_pos haV', dif_pos hca, heqa,
                if_pos ⟨hnotnb_a, hrad, rfl⟩]; norm_num
            · intro j _ hj; dsimp only [hVec]; rw [dif_pos haV', dif_pos hca, heqa,
                if_neg (fun h => hj h.2.2)]; norm_num
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsqDist_fR, hga, hgb, zero_sub, norm_neg, S.f0_norm b]
          simp only [hhb, sub_zero, hha_sq, one_pow]
          have h2_le : (2 : ℝ) ≤ 8 * (S.ρL v.1) ^ 2 := by nlinarith
          have hsq_v : (S.ρL v.1) ^ 2 ≤ (S.ρL v'.1) ^ 2 :=
            pow_le_pow_left₀ (le_of_lt (S.ρL_pos v.1)) hrad_le 2
          have hyb_ge : 64 * (S.ρL v'.1) ^ 2 ≤ yOf ω b := by
            dsimp only [yOf, lightCapDualY]; rw [dif_pos hbV']
            have hnn : 0 ≤ (if isBall b = true then 16 * (S.ρL b) ^ 2
                else if hsph : isBall b = false then
                  if greedyOpen S.ltCap S.ltCap_irrefl S.ltCap_trans ω ⟨b, hbV', hsph⟩
                  then 16 * (S.ρL b) ^ 2 else 0 else 0) := by
              split_ifs <;> positivity
            linarith
          linarith [hyOf_nn a]
      by_cases huI : ∃ v : P, inI u v
      · obtain ⟨vu, hvu⟩ := huI
        by_cases hwI : ∃ v : P, inI w v
        · obtain ⟨vw, hvw⟩ := hwI
          -- Both in `I`: must have `vu = vw`, so `fR u = fR w`!
          have heqv : vu = vw := by
            rcases hgt_trich vu vw with h | hgt | hgt
            · exact h
            · exfalso
              have hvu_cw : vu ∈ claim w := hclaim_of_adj_I u vu w hvu hwV' hadjuw
              obtain ⟨_, hcw, heqw, _, _⟩ := hvw
              rcases howner_min w hcw vu hvu_cw with h1 | h2
              · rw [heqw] at h1; rw [h1] at hgt; exact hgt_irrefl _ hgt
              · rw [heqw] at h2; exact hgt_irrefl vu (hgt_trans vu vw vu hgt h2)
            · exfalso
              have hvw_cu : vw ∈ claim u := hclaim_of_adj_I w vw u hvw huV' hadjuw.symm
              obtain ⟨_, hcu, hequ, _, _⟩ := hvu
              rcases howner_min u hcu vw hvw_cu with h1 | h2
              · rw [hequ] at h1; rw [h1] at hgt; exact hgt_irrefl _ hgt
              · rw [hequ] at h2; exact hgt_irrefl vw (hgt_trans vw vu vw hgt h2)
          subst heqv
          obtain ⟨_, hcu, hequ, huv, hnadj_u⟩ := hvu
          obtain ⟨_, hcw, heqw, hwv, hnadj_w⟩ := hvw
          have hu0 : ¬ (u = vu.1 ∨ Γ.Adj u vu.1) := fun h => h.elim huv hnadj_u
          have hw0 : ¬ (w = vu.1 ∨ Γ.Adj w vu.1) := fun h => h.elim hwv hnadj_w
          have hgu : gVec u = gVec w := by
            dsimp only [gVec]
            rw [dif_pos huV', dif_pos hcu, dif_pos hwV', dif_pos hcw, hequ, heqw,
              if_neg hu0, if_neg hw0]
          have hhu : ∀ j, hVec u j = hVec w j := fun j => by
            dsimp only [hVec]
            rw [dif_pos huV', dif_pos hcu, dif_pos hwV', dif_pos hcw, hequ, heqw]
            simp only [hu0, hw0, not_false_eq_true, true_and]
          rw [hsqDist_fR, hgu, sub_self, norm_zero]
          simp only [hhu, sub_self, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero,
            add_zero]
          exact add_nonneg (hyOf_nn u) (hyOf_nn w)
        · push Not at hwI
          exact hI_unfrozen u w vu huV' hwV' hadjuw hvu hwI
      · push Not at huI
        by_cases hwI : ∃ v : P, inI w v
        · obtain ⟨vw, hvw⟩ := hwI
          have hsym := hI_unfrozen w u vw hwV' huV' hadjuw.symm hvw huI
          have hsq_sym : sqDist fR u w = sqDist fR w u := by
            unfold sqDist; apply Finset.sum_congr rfl; intro j _; ring
          linarith
        · push Not at hwI
          -- Both unfrozen: `gVec = f0`, `hVec = 0`, `sqDist ≤ 8 ρ_u² + 8 ρ_w²`!
          have hgu : gVec u = S.f0 u := by
            dsimp only [gVec]; rw [dif_pos huV']
            split_ifs with hc hnb
            · rfl
            · exfalso; exact huI (owner u hc) ⟨huV', hc, rfl, (not_or.mp hnb).1, (not_or.mp hnb).2⟩
            · exfalso; exact huI (owner u hc) ⟨huV', hc, rfl, (not_or.mp hnb).1, (not_or.mp hnb).2⟩
            · rfl
          have hgw : gVec w = S.f0 w := by
            dsimp only [gVec]; rw [dif_pos hwV']
            split_ifs with hc hnb
            · rfl
            · exfalso; exact hwI (owner w hc) ⟨hwV', hc, rfl, (not_or.mp hnb).1, (not_or.mp hnb).2⟩
            · exfalso; exact hwI (owner w hc) ⟨hwV', hc, rfl, (not_or.mp hnb).1, (not_or.mp hnb).2⟩
            · rfl
          have hhu : ∀ j, hVec u j = 0 := fun j => by
            dsimp only [hVec]; rw [dif_pos huV']
            split_ifs with hc hcond
            · exfalso; exact huI (owner u hc)
                ⟨huV', hc, rfl, (not_or.mp hcond.1).1, (not_or.mp hcond.1).2⟩
            · rfl
            · rfl
          have hhw : ∀ j, hVec w j = 0 := fun j => by
            dsimp only [hVec]; rw [dif_pos hwV']
            split_ifs with hc hcond
            · exfalso; exact hwI (owner w hc)
                ⟨hwV', hc, rfl, (not_or.mp hcond.1).1, (not_or.mp hcond.1).2⟩
            · rfl
            · rfl
          rw [hsqDist_fR, hgu, hgw]
          simp only [hhu, hhw, sub_self, zero_pow (by norm_num : 2 ≠ 0),
            Finset.sum_const_zero, add_zero]
          obtain ⟨_, z, hzu, hzw⟩ := (hadj u w).mp hadjuw
          let qz := mobiusMap S.x (stereoProj z)
          have hqz_u : ‖qz - S.aL u‖ ≤ S.ρL u := S.obj_subset_closedCap u z hzu
          have hqz_w : ‖qz - S.aL w‖ ≤ S.ρL w := S.obj_subset_closedCap w z hzw
          have hf0_u : ‖S.f0 u - S.aL u‖ ≤ S.ρL u := by
            rw [S.f0_eq u]; refine S.obj_subset_closedCap u (S.p u) ?_
            cases hbu : isBall u
            · simp only [mixedObj, Bool.false_eq_true, ↓reduceIte, Metric.mem_sphere]; exact S.p_sphere u
            · simp only [mixedObj, ↓reduceIte, Metric.mem_closedBall]; exact le_of_eq (S.p_sphere u)
          have hf0_w : ‖S.f0 w - S.aL w‖ ≤ S.ρL w := by
            rw [S.f0_eq w]; refine S.obj_subset_closedCap w (S.p w) ?_
            cases hbw : isBall w
            · simp only [mixedObj, Bool.false_eq_true, ↓reduceIte, Metric.mem_sphere]; exact S.p_sphere w
            · simp only [mixedObj, ↓reduceIte, Metric.mem_closedBall]; exact le_of_eq (S.p_sphere w)
          have hdu : ‖S.f0 u - qz‖ ≤ 2 * S.ρL u := by
            rw [show S.f0 u - qz = (S.f0 u - S.aL u) - (qz - S.aL u) by abel]
            exact (norm_sub_le _ _).trans (by linarith)
          have hdw : ‖qz - S.f0 w‖ ≤ 2 * S.ρL w := by
            rw [show qz - S.f0 w = (qz - S.aL w) - (S.f0 w - S.aL w) by abel]
            exact (norm_sub_le _ _).trans (by linarith)
          have htri : ‖S.f0 u - S.f0 w‖ ≤ 2 * S.ρL u + 2 * S.ρL w := by
            rw [show S.f0 u - S.f0 w = (S.f0 u - qz) + (qz - S.f0 w) by abel]
            exact (norm_add_le _ _).trans (add_le_add hdu hdw)
          have hsq : ‖S.f0 u - S.f0 w‖ ^ 2 ≤ 8 * (S.ρL u) ^ 2 + 8 * (S.ρL w) ^ 2 := by
            have h1 : ‖S.f0 u - S.f0 w‖ ^ 2 ≤ (2 * S.ρL u + 2 * S.ρL w) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
            have h2 : (2 * S.ρL u + 2 * S.ρL w) ^ 2 ≤ 8 * (S.ρL u) ^ 2 + 8 * (S.ρL w) ^ 2 := by
              linarith [sq_nonneg (2 * S.ρL u - 2 * S.ρL w)]
            exact h1.trans h2
          linarith [hdom_unfrozen u huV' huI, hdom_unfrozen w hwV' hwI,
            sq_nonneg (S.ρL u), sq_nonneg (S.ρL w)]
    · -- At least one of `u, w` is outside `V'`, so `yOf ω u + yOf ω w ≥ 4 ≥ sqDist fR u w`
      have hsq4 : sqDist fR u w ≤ 4 := by
        have hle : sqDist fR u w ≤
            2 * (‖gVec u‖ ^ 2 + ∑ j, (hVec u j) ^ 2) +
            2 * (‖gVec w‖ ^ 2 + ∑ j, (hVec w j) ^ 2) := by
          rw [hsqDist_fR]
          have hg2 : ‖gVec u - gVec w‖ ^ 2 ≤ 2 * ‖gVec u‖ ^ 2 + 2 * ‖gVec w‖ ^ 2 := by
            have h1 : ‖gVec u - gVec w‖ ^ 2 ≤ (‖gVec u‖ + ‖gVec w‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
            linarith [sq_nonneg (‖gVec u‖ - ‖gVec w‖)]
          have hh2 : ∑ j : Fin k, (hVec u j - hVec w j) ^ 2 ≤
              2 * ∑ j, (hVec u j) ^ 2 + 2 * ∑ j, (hVec w j) ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (hVec u j + hVec w j)]
          linarith
        linarith [hfR_norm_le1 u, hfR_norm_le1 w]
      have hy4 : 4 ≤ yOf ω u + yOf ω w := by
        by_cases huV' : u ∈ V'
        · have hwV' : w ∉ V' := fun h => hV'both ⟨huV', h⟩
          have hyw : yOf ω w = 4 := by dsimp only [yOf, lightCapDualY]; rw [dif_neg hwV']
          linarith [hyOf_nn u]
        · have hyu : yOf ω u = 4 := by dsimp only [yOf, lightCapDualY]; rw [dif_neg huV']
          linarith [hyOf_nn w]
      linarith
  -- 3. Variance bound: `Var_μ(fR) ≥ 1 / 9`!
  have hvar : (1 / 9 : ℝ) ≤ ∑ u : Fin k, μ u *
      ∑ j : Fin ((d + 1) + k), (fR u j - ∑ a : Fin k, μ a * fR a j) ^ 2 := by
    -- Split into `Var_μ(gVec) + Var_μ(hVec)`
    rw [variance_eq_secondMoment_sub_meanSq]
    have hsec_split : ∑ u : Fin k, μ u * ∑ j : Fin ((d + 1) + k), (fR u j) ^ 2 =
        (∑ u : Fin k, μ u * ‖gVec u‖ ^ 2) +
        (∑ u : Fin k, μ u * ∑ j : Fin k, (hVec u j) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _
      dsimp only [fR]; rw [Fin.sum_univ_add, mul_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      congr 1; congr 1
      rw [PiLp.norm_sq_eq_of_L2]
      apply Finset.sum_congr rfl; intro j _
      simp [Real.norm_eq_abs, sq_abs]
    have hmean_split : ∑ j : Fin ((d + 1) + k), (∑ u : Fin k, μ u * fR u j) ^ 2 =
        ‖∑ u : Fin k, μ u • gVec u‖ ^ 2 +
        ∑ j : Fin k, (∑ u : Fin k, μ u * hVec u j) ^ 2 := by
      dsimp only [fR]; rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      congr 1
      rw [PiLp.norm_sq_eq_of_L2]
      apply Finset.sum_congr rfl; intro j _
      simp only [Real.norm_eq_abs, sq_abs]
      congr 1
      have hcoord : (∑ u : Fin k, μ u • gVec u).ofLp j = ∑ u : Fin k, μ u * (gVec u).ofLp j := by
        simp
      rw [hcoord]
    rw [hsec_split, hmean_split]
    let Pbig : Finset P := Finset.univ.filter (fun v : P => 1 / 2 < S.ρL v.1)
    let Psmall : Finset P := Finset.univ.filter (fun v : P => S.ρL v.1 ≤ 1 / 2)
    let Ibig : Finset (Fin k) := Pbig.biUnion Iset
    let Ismall : Finset (Fin k) := Psmall.biUnion Iset
    set Mbig : ℝ := ∑ u ∈ Ibig, μ u
    have hI_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset P)) Iset := by
      intro v₁ _ v₂ _ hne
      change Disjoint (Iset v₁) (Iset v₂)
      rw [Finset.disjoint_left]; intro u h1 h2
      exact hne (hinI_uniq u v₁ v₂ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
    have hIbig_sum : Mbig = ∑ v ∈ Pbig, ∑ u ∈ Iset v, μ u :=
      Finset.sum_biUnion (fun v₁ _ v₂ _ hne => hI_disj (Finset.mem_univ _) (Finset.mem_univ _) hne)
    have hIbig_sub : Ibig ⊆ V' := by
      intro u hu
      obtain ⟨v, _, huv⟩ := Finset.mem_biUnion.mp hu
      exact (Finset.mem_filter.mp huv).1
    -- Bound `Var_μ(hVec) ≥ (2/3) Mbig`
    have hsec_h : ∑ u : Fin k, μ u * ∑ j : Fin k, (hVec u j) ^ 2 = Mbig := by
      have hpt : ∀ u : Fin k, ∑ j : Fin k, (hVec u j) ^ 2 = if u ∈ Ibig then 1 else 0 := by
        intro u
        by_cases huI : u ∈ Ibig
        · rw [if_pos huI]
          obtain ⟨v, hv_big, huv⟩ := Finset.mem_biUnion.mp huI
          have hrad : 1 / 2 < S.ρL v.1 := (Finset.mem_filter.mp hv_big).2
          obtain ⟨huV', _, hc, heq, huv_ne, hnadj⟩ := Finset.mem_filter.mp huv
          rw [Finset.sum_eq_single v.1]
          · dsimp only [hVec]; rw [dif_pos huV', dif_pos hc, heq,
              if_pos ⟨fun h => h.elim huv_ne hnadj, hrad, rfl⟩]; norm_num
          · intro j _ hj; dsimp only [hVec]; rw [dif_pos huV', dif_pos hc, heq,
              if_neg (fun h => hj h.2.2)]; norm_num
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg huI]
          refine Finset.sum_eq_zero fun j _ => ?_
          have h0 : hVec u j = 0 := by
            dsimp only [hVec]
            split_ifs with huV' hc hcond
            · exfalso
              apply huI
              refine Finset.mem_biUnion.mpr ⟨owner u hc,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond.2.1⟩,
                Finset.mem_filter.mpr ⟨huV', huV', hc, rfl,
                  (not_or.mp hcond.1).1, (not_or.mp hcond.1).2⟩⟩
            · rfl
            · rfl
            · rfl
          rw [h0]; norm_num
      simp_rw [hpt, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]; rfl
    have hmean_h_le : ∑ j : Fin k, (∑ u : Fin k, μ u * hVec u j) ^ 2 ≤ (1 / 3) * Mbig := by
      have hpt : ∀ j : Fin k, (∑ u : Fin k, μ u * hVec u j) ^ 2 ≤
          (1 / 3) * ∑ u : Fin k, μ u * hVec u j := by
        intro j
        have hnn : 0 ≤ ∑ u : Fin k, μ u * hVec u j :=
          Finset.sum_nonneg fun u _ => mul_nonneg (le_of_lt (μ.pos u))
            (by dsimp only [hVec]; split_ifs <;> norm_num)
        have hle : ∑ u : Fin k, μ u * hVec u j ≤ 1 / 3 := by
          by_cases hj : j ∈ V' ∧ isBall j = false
          · let vj : P := ⟨j, hj⟩
            have hsub : ∑ u : Fin k, μ u * hVec u j ≤ ∑ u ∈ Iset vj, μ u := by
              have hpt_u : ∀ u : Fin k, μ u * hVec u j ≤ if u ∈ Iset vj then μ u else 0 := by
                intro u; dsimp only [hVec]
                split_ifs with huV' hc hcond hmem
                · linarith
                · exfalso; apply hmem
                  have heqv : owner u hc = vj := Subtype.ext hcond.2.2.symm
                  have hne1 : u ≠ vj.1 := by rw [← heqv]; exact (not_or.mp hcond.1).1
                  have hne2 : ¬ Γ.Adj u vj.1 := by rw [← heqv]; exact (not_or.mp hcond.1).2
                  exact Finset.mem_filter.mpr ⟨huV', huV', hc, heqv, hne1, hne2⟩
                · simp [le_of_lt (μ.pos u)]
                · simp
                · simp [le_of_lt (μ.pos u)]
                · simp
                · simp [le_of_lt (μ.pos u)]
                · simp
              calc ∑ u : Fin k, μ u * hVec u j
                  ≤ ∑ u : Fin k, if u ∈ Iset vj then μ u else 0 :=
                    Finset.sum_le_sum fun u _ => hpt_u u
                _ = ∑ u ∈ Iset vj, μ u := by
                    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            exact hsub.trans (le_of_lt (hI_mass_lt vj))
          · have h0 : ∑ u : Fin k, μ u * hVec u j = 0 := Finset.sum_eq_zero fun u _ => by
              have hh0 : hVec u j = 0 := by
                dsimp only [hVec]
                split_ifs with huV' hc hcond
                · exfalso; exact hj (hcond.2.2 ▸ (owner u hc).2)
                · rfl
                · rfl
                · rfl
              rw [hh0, mul_zero]
            rw [h0]; norm_num
        nlinarith
      have hsum_h : ∑ j : Fin k, ∑ u : Fin k, μ u * hVec u j = Mbig := by
        rw [Finset.sum_comm]
        have h1 : ∀ u : Fin k, ∑ j : Fin k, μ u * hVec u j =
            μ u * ∑ j : Fin k, (hVec u j) ^ 2 := by
          intro u; rw [← Finset.mul_sum]; congr 1
          apply Finset.sum_congr rfl; intro j _
          dsimp only [hVec]; split_ifs <;> norm_num
        simp_rw [h1]; exact hsec_h
      calc ∑ j : Fin k, (∑ u : Fin k, μ u * hVec u j) ^ 2
          ≤ ∑ j : Fin k, (1 / 3) * ∑ u : Fin k, μ u * hVec u j :=
            Finset.sum_le_sum fun j _ => hpt j
        _ = (1 / 3) * Mbig := by rw [← Finset.mul_sum, hsum_h]
    have hvar_h : (2 / 3) * Mbig ≤
        (∑ u : Fin k, μ u * ∑ j : Fin k, (hVec u j) ^ 2) -
          ∑ j : Fin k, (∑ u : Fin k, μ u * hVec u j) ^ 2 := by
      rw [hsec_h]; linarith
    -- Bound `‖mean_g‖ ≤ Mbig`
    have hmean_g_eq : ∑ u : Fin k, μ u • gVec u = - ∑ u ∈ Ibig, μ u • S.f0 u := by
      have hV'sum : ∑ u : Fin k, μ u • gVec u = ∑ u ∈ V', μ u • gVec u := by
        symm; refine Finset.sum_subset (Finset.subset_univ V') fun u _ hu => ?_
        have hg0 : gVec u = 0 := by dsimp only [gVec]; rw [dif_neg hu]
        rw [hg0, smul_zero]
      rw [hV'sum]
      -- Partition `V'` into `Ibig`, `Ismall`, and `U = V' \ (Ibig ∪ Ismall)`
      have hdisj_BS : Disjoint Ibig Ismall := by
        rw [Finset.disjoint_left]; intro u h1 h2
        obtain ⟨v1, hv1, hu1⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨v2, hv2, hu2⟩ := Finset.mem_biUnion.mp h2
        have heq := hinI_uniq u v1 v2 (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2
        subst heq
        linarith [(Finset.mem_filter.mp hv1).2, (Finset.mem_filter.mp hv2).2]
      have hIsmall_sub : Ismall ⊆ V' := by
        intro u hu; obtain ⟨v, _, huv⟩ := Finset.mem_biUnion.mp hu
        exact (Finset.mem_filter.mp huv).1
      have hsum_Ismall : ∑ u ∈ Ismall, μ u • gVec u = ∑ u ∈ Ismall, μ u • S.f0 u := by
        rw [Finset.sum_biUnion (fun v₁ _ v₂ _ hne =>
              hI_disj (Finset.mem_univ _) (Finset.mem_univ _) hne),
            Finset.sum_biUnion (fun v₁ _ v₂ _ hne =>
              hI_disj (Finset.mem_univ _) (Finset.mem_univ _) hne)]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hrad : S.ρL v.1 ≤ 1 / 2 := (Finset.mem_filter.mp hv).2
        by_cases hne : (Iset v).Nonempty
        · have hWv_pos : 0 < ∑ u ∈ Iset v, μ u := Finset.sum_pos (fun u _ => μ.pos u) hne
          have hconst : ∑ u ∈ Iset v, μ u • gVec u = (∑ u ∈ Iset v, μ u) • bCent v := by
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun u hu => ?_
            obtain ⟨huV', _, hc, heq, huv_ne, hnadj⟩ := Finset.mem_filter.mp hu
            have hg : gVec u = bCent v := by
              dsimp only [gVec]; rw [dif_pos huV', dif_pos hc, heq,
                if_neg (fun h => h.elim huv_ne hnadj), if_pos hrad]
            rw [hg]
          rw [hconst]; dsimp only [bCent]
          rw [smul_smul, mul_one_div_cancel (ne_of_gt hWv_pos), one_smul]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, Finset.sum_empty]
      have hsum_Ibig : ∑ u ∈ Ibig, μ u • gVec u = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        obtain ⟨v, hv, huv⟩ := Finset.mem_biUnion.mp hu
        have hrad : 1 / 2 < S.ρL v.1 := (Finset.mem_filter.mp hv).2
        obtain ⟨huV', _, hc, heq, huv_ne, hnadj⟩ := Finset.mem_filter.mp huv
        have hg : gVec u = 0 := by
          dsimp only [gVec]; rw [dif_pos huV', dif_pos hc, heq,
            if_neg (fun h => h.elim huv_ne hnadj), if_neg (not_le.mpr hrad)]
        rw [hg, smul_zero]
      have hsum_rest : ∑ u ∈ V' \ (Ibig ∪ Ismall), μ u • gVec u =
          ∑ u ∈ V' \ (Ibig ∪ Ismall), μ u • S.f0 u := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have huV' : u ∈ V' := (Finset.mem_sdiff.mp hu).1
        have hnot : u ∉ Ibig ∧ u ∉ Ismall := by
          have h := (Finset.mem_sdiff.mp hu).2
          rw [Finset.mem_union] at h; tauto
        have hg : gVec u = S.f0 u := by
          dsimp only [gVec]; rw [dif_pos huV']
          split_ifs with hc hnb hrad
          · rfl
          · exfalso; apply hnot.2
            exact Finset.mem_biUnion.mpr ⟨owner u hc,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrad⟩,
              Finset.mem_filter.mpr ⟨huV', huV', hc, rfl,
                (not_or.mp hnb).1, (not_or.mp hnb).2⟩⟩
          · exfalso; apply hnot.1
            exact Finset.mem_biUnion.mpr ⟨owner u hc,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hrad⟩,
              Finset.mem_filter.mpr ⟨huV', huV', hc, rfl,
                (not_or.mp hnb).1, (not_or.mp hnb).2⟩⟩
          · rfl
        rw [hg]
      have hpart' : ∀ F : Fin k → EuclideanSpace ℝ (Fin (d + 1)),
          ∑ u ∈ V', F u = (∑ u ∈ V' \ (Ibig ∪ Ismall), F u) +
            ((∑ u ∈ Ibig, F u) + (∑ u ∈ Ismall, F u)) := by
        intro F
        have hsub : Ibig ∪ Ismall ⊆ V' := Finset.union_subset hIbig_sub hIsmall_sub
        rw [← Finset.sum_union hdisj_BS, Finset.sum_sdiff hsub]
      have h1 := hpart' (fun u => μ u • gVec u)
      have h2 := hpart' (fun u => μ u • S.f0 u)
      rw [S.f0_centered] at h2
      rw [h1, hsum_Ibig, zero_add, hsum_Ismall, hsum_rest]
      -- `h2 : 0 = R + (B + S)`, so `R + S = - B`
      have h3 : (∑ u ∈ V' \ (Ibig ∪ Ismall), μ u • S.f0 u) +
          (∑ u ∈ Ismall, μ u • S.f0 u) + (∑ u ∈ Ibig, μ u • S.f0 u) = 0 := by
        rw [h2]; abel
      exact eq_neg_of_add_eq_zero_left h3
    have hmean_g_sq : ‖∑ u : Fin k, μ u • gVec u‖ ^ 2 ≤ Mbig ^ 2 := by
      rw [hmean_g_eq, norm_neg]
      have hle : ‖∑ u ∈ Ibig, μ u • S.f0 u‖ ≤ Mbig := by
        calc ‖∑ u ∈ Ibig, μ u • S.f0 u‖
            ≤ ∑ u ∈ Ibig, ‖μ u • S.f0 u‖ := norm_sum_le _ _
          _ = Mbig := Finset.sum_congr rfl fun u _ => by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (μ.pos u), S.f0_norm u, mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    -- Bound `∑ u, μ u * ‖gVec u‖² ≥ (1/4) (μ(V') - Mbig) ≥ 1/6 - Mbig / 4`
    have hsec_g_ge : (1 / 6 : ℝ) - Mbig / 4 ≤ ∑ u : Fin k, μ u * ‖gVec u‖ ^ 2 := by
      have hpt : ∀ u ∈ V' \ Ibig, (1 / 4 : ℝ) ≤ ‖gVec u‖ ^ 2 := by
        intro u hu
        have huV' : u ∈ V' := (Finset.mem_sdiff.mp hu).1
        have hnotB : u ∉ Ibig := (Finset.mem_sdiff.mp hu).2
        dsimp only [gVec]; rw [dif_pos huV']
        split_ifs with hc hnb hrad
        · rw [S.f0_norm u]; norm_num
        · have huI : u ∈ Iset (owner u hc) :=
            Finset.mem_filter.mpr ⟨huV', huV', hc, rfl, (not_or.mp hnb).1, (not_or.mp hnb).2⟩
          have hd := hbCent_dist (owner u hc) ⟨u, huI⟩
          have hge : 1 / 2 ≤ ‖bCent (owner u hc)‖ := by
            have htri : ‖S.aL (owner u hc).1‖ - ‖bCent (owner u hc)‖ ≤
                ‖S.aL (owner u hc).1 - bCent (owner u hc)‖ := norm_sub_norm_le _ _
            rw [S.aL_norm, norm_sub_rev] at htri; linarith
          nlinarith
        · exfalso; apply hnotB
          exact Finset.mem_biUnion.mpr ⟨owner u hc,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hrad⟩,
            Finset.mem_filter.mpr ⟨huV', huV', hc, rfl, (not_or.mp hnb).1, (not_or.mp hnb).2⟩⟩
        · rw [S.f0_norm u]; norm_num
      have hsum_sub : ∑ u ∈ V' \ Ibig, μ u * (1 / 4 : ℝ) ≤
          ∑ u : Fin k, μ u * ‖gVec u‖ ^ 2 := by
        calc ∑ u ∈ V' \ Ibig, μ u * (1 / 4 : ℝ)
            ≤ ∑ u ∈ V' \ Ibig, μ u * ‖gVec u‖ ^ 2 :=
              Finset.sum_le_sum fun u hu =>
                mul_le_mul_of_nonneg_left (hpt u hu) (le_of_lt (μ.pos u))
          _ ≤ ∑ u : Fin k, μ u * ‖gVec u‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun u _ _ => mul_nonneg (le_of_lt (μ.pos u)) (sq_nonneg _))
      have hmass : ∑ u ∈ V' \ Ibig, μ u = (∑ u ∈ V', μ u) - Mbig := by
        have := Finset.sum_sdiff hIbig_sub (f := fun u => μ u)
        linarith
      rw [← Finset.sum_mul, hmass] at hsum_sub
      linarith
    have hvar_g_nn : 0 ≤ (∑ u : Fin k, μ u * ‖gVec u‖ ^ 2) - ‖∑ u : Fin k, μ u • gVec u‖ ^ 2 := by
      have h0 : 0 ≤ ∑ u : Fin k, μ u * ∑ j : Fin (d + 1),
          ((gVec u).ofLp j - ∑ a : Fin k, μ a * (gVec a).ofLp j) ^ 2 :=
        Finset.sum_nonneg fun u _ => mul_nonneg (le_of_lt (μ.pos u))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [variance_eq_secondMoment_sub_meanSq] at h0
      have h1 : ∑ u : Fin k, μ u * ∑ j : Fin (d + 1), ((gVec u).ofLp j) ^ 2 =
          ∑ u : Fin k, μ u * ‖gVec u‖ ^ 2 := Finset.sum_congr rfl fun u _ => by
        congr 1; rw [PiLp.norm_sq_eq_of_L2]; apply Finset.sum_congr rfl; intro j _
        simp [Real.norm_eq_abs, sq_abs]
      have h2 : ∑ j : Fin (d + 1), (∑ u : Fin k, μ u * (gVec u).ofLp j) ^ 2 =
          ‖∑ u : Fin k, μ u • gVec u‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; apply Finset.sum_congr rfl; intro j _
        simp only [Real.norm_eq_abs, sq_abs]
        congr 1; simp
      linarith
    -- Combine: `Var_μ(fR) ≥ max ((2/3) Mbig, 1/6 + (5/12) Mbig - Mbig²) ≥ 1/9`!
    have hMbig_nn : 0 ≤ Mbig := Finset.sum_nonneg fun u _ => le_of_lt (μ.pos u)
    by_cases hM : 1 / 6 ≤ Mbig
    · linarith
    · push Not at hM
      have hquad : (1 / 9 : ℝ) ≤ 1 / 6 + (5 / 12) * Mbig - Mbig ^ 2 := by nlinarith
      linarith
  have hcost := gammaInfty_le_of_uncentered_dualPair μ hw hy_feas (by norm_num : (0 : ℝ) < 1 / 9) hvar
  linarith

open Classical in
/-- **Master Unconditional Nesting-Free Spectral Theorem (`2 ≤ d`, ZERO `L`!)**:
reduces bounding `gammaInfty (bidirectedDigraph Γ) μ (vertexCost w)` for ANY mixed ball–sphere
graph `Γ` in `ℝ^d` (`2 ≤ d`) and ANY `μ` (`∀ i, μ i ≤ 1/2`) to checking 4 elementary bounds
(single-vertex, high-degree `V'ᶜ`, balanced-sphere `N_{G'}[v]`, and expected antichain dual
cost with cap radii satisfying `ball_pack ≤ 16 · 16^d` and `sphere_antichain_pack ≤ 48 · 16^d`). -/
theorem mixedBallSphere_antichain_gammaInfty_le_of_bounds {k d : ℕ} (hd2 : 2 ≤ d)
    {Γ : SimpleGraph (Fin k)}
    {isBall : Fin k → Bool} {c : Fin k → EuclideanSpace ℝ (Fin d)} {r : Fin k → ℝ}
    (hr : ∀ i, 0 < r i)
    (hadj : ∀ u v, Γ.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    (μ : ProbMeasure k) (hμ_half : ∀ i : Fin k, μ i ≤ 1 / 2)
    {w : Fin k → ℝ} (hw : ∀ i, 0 < w i)
    (V' : Finset (Fin k))
    {prob : Fin k → ℝ} (hp0 : ∀ i, 0 ≤ prob i) (hp1 : ∀ i, prob i ≤ 1)
    (hp_deg : ∀ v ∈ V', isBall v = false →
      prob v ≤ 1 / (((V'.filter (fun u => Γ.Adj v u)).card : ℝ) + 1))
    {B : ℝ}
    (hB0 : ∀ v : Fin k, 12 * w v ≤ B)
    (hB1 : 18 * ∑ u ∈ V'ᶜ, w u ≤ B)
    (hB2 : ∀ v ∈ V', isBall v = false →
      12 * ((∑ u ∈ V'ᶜ, w u) +
        ∑ u ∈ V'.filter (fun u => u = v ∨ Γ.Adj u v), w u) ≤ B)
    (hB3 : ∀ (ρL : Fin k → ℝ) (qOpen : Fin k → ℝ),
      (∀ i, 0 < ρL i ∧ ρL i < 2) →
      (∀ i, 0 ≤ qOpen i ∧ qOpen i ≤ 1) →
      (∑ i ∈ V'.filter (fun i => isBall i = true),
        (1 / (((V'.filter (fun j => Γ.Adj i j)).card : ℝ) + 1)) * (ρL i) ^ d ≤
          16 * (16 : ℝ) ^ d) →
      (∑ i ∈ V'.filter (fun i => isBall i = false),
        (prob i * qOpen i) * (ρL i) ^ d ≤ 48 * (16 : ℝ) ^ d) →
      18 * (4 * (∑ u ∈ V'ᶜ, w u) +
        16 * (∑ u ∈ V'.filter (fun u => isBall u = true), w u * (ρL u) ^ 2) +
        16 * (∑ u ∈ V'.filter (fun u => isBall u = false), w u * qOpen u * (ρL u) ^ 2) +
        64 * (∑ v ∈ V'.filter (fun v => isBall v = false),
          (prob v * qOpen v) *
            (∑ u ∈ V'.filter (fun u => u = v ∨ Γ.Adj u v), w u) * (ρL v) ^ 2)) ≤ B) :
    gammaInfty (bidirectedDigraph Γ) μ (vertexCostCapacities _ w hw) ≤ B := by
  -- Easy Case 0: some vertex `v₀` has `μ v₀ ≥ 1/3` (with `μ v₀ ≤ 1/2`)
  by_cases hheavy : ∃ v₀ : Fin k, 1 / 3 ≤ μ v₀
  · obtain ⟨v₀, hv₀⟩ := hheavy
    let f : Fin k → Fin 1 → ℝ := fun u _ => if u = v₀ then 1 else 0
    let y : Fin k → ℝ := fun u => if u = v₀ then 1 else 0
    have hy : IsFeasibleDualPair Γ f y := by
      refine ⟨fun u => by dsimp only [y]; split_ifs <;> norm_num, fun u v _ => ?_⟩
      unfold sqDist f y
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      by_cases hu : u = v₀ <;> by_cases hv : v = v₀ <;> simp [hu, hv]
    have hvar : (1 / 6 : ℝ) ≤ ∑ i : Fin k, μ i *
        ∑ j : Fin 1, (f i j - ∑ u : Fin k, μ u * f u j) ^ 2 := by
      rw [variance_eq_secondMoment_sub_meanSq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, f]
      have h1 : ∑ i : Fin k, μ i * (if i = v₀ then (1 : ℝ) else 0) ^ 2 = μ v₀ := by
        rw [Finset.sum_eq_single v₀]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : ∑ u : Fin k, μ u * (if u = v₀ then (1 : ℝ) else 0) = μ v₀ := by
        rw [Finset.sum_eq_single v₀]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2]
      nlinarith [hμ_half v₀]
    have hcost := gammaInfty_le_of_uncentered_dualPair μ hw hy (by norm_num : (0 : ℝ) < 1 / 6) hvar
    have hsum : ∑ i : Fin k, w i * y i = w v₀ := by
      dsimp only [y]
      rw [Finset.sum_eq_single v₀]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum] at hcost
    linarith [hB0 v₀]
  push Not at hheavy
  -- Easy Case 1: `μ(V') ≤ 2/3` (so `μ(V'ᶜ) ≥ 1/3`)
  by_cases hV'_small : ∑ i ∈ V', μ i ≤ 2 / 3
  · have hVhi_mass : 1 / 3 ≤ ∑ i ∈ V'ᶜ, μ i := by
      have hcomp := Finset.sum_add_sum_compl V' (fun i => μ i)
      rw [μ.sum_eq_one] at hcomp; linarith
    let f : Fin k → Fin k → ℝ := fun u j => if u ∈ V'ᶜ ∧ j = u then 1 else 0
    let y : Fin k → ℝ := fun u => if u ∈ V'ᶜ then 2 else 0
    have hy : IsFeasibleDualPair Γ f y := by
      refine ⟨fun u => by dsimp only [y]; split_ifs <;> norm_num, fun u v _ => ?_⟩
      unfold sqDist f y
      have hnorm : ∀ a : Fin k, ∑ j : Fin k, (if a ∈ V'ᶜ ∧ j = a then (1 : ℝ) else 0) ^ 2 =
          if a ∈ V'ᶜ then 1 else 0 := fun a => by
        by_cases ha : a ∈ V'ᶜ
        · rw [if_pos ha, Finset.sum_eq_single a]
          · simp [ha]
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg ha]; simp [ha]
      have hle : ∑ j : Fin k, ((if u ∈ V'ᶜ ∧ j = u then (1 : ℝ) else 0) -
          (if v ∈ V'ᶜ ∧ j = v then 1 else 0)) ^ 2 ≤
          2 * (∑ j : Fin k, (if u ∈ V'ᶜ ∧ j = u then (1 : ℝ) else 0) ^ 2) +
          2 * (∑ j : Fin k, (if v ∈ V'ᶜ ∧ j = v then (1 : ℝ) else 0) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => by
          nlinarith [sq_nonneg
            ((if u ∈ V'ᶜ ∧ j = u then (1 : ℝ) else 0) + (if v ∈ V'ᶜ ∧ j = v then 1 else 0))]
      rw [hnorm u, hnorm v] at hle
      split_ifs at hle ⊢ <;> linarith
    have hvar : (2 / 9 : ℝ) ≤ ∑ i : Fin k, μ i *
        ∑ j : Fin k, (f i j - ∑ u : Fin k, μ u * f u j) ^ 2 := by
      rw [variance_eq_secondMoment_sub_meanSq]
      have hsec : ∑ i : Fin k, μ i * ∑ j : Fin k, (f i j) ^ 2 = ∑ i ∈ V'ᶜ, μ i := by
        have hpt : ∀ i : Fin k, ∑ j : Fin k, (f i j) ^ 2 = if i ∈ V'ᶜ then 1 else 0 := fun i => by
          dsimp only [f]
          by_cases hi : i ∈ V'ᶜ
          · rw [if_pos hi, Finset.sum_eq_single i]
            · simp [hi]
            · intro b _ hb; simp [hb]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [if_neg hi]; simp [hi]
        simp_rw [hpt, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
      have hmean : ∑ j : Fin k, (∑ u : Fin k, μ u * f u j) ^ 2 = ∑ j ∈ V'ᶜ, (μ j) ^ 2 := by
        have hpt : ∀ j : Fin k, (∑ u : Fin k, μ u * f u j) ^ 2 =
            if j ∈ V'ᶜ then (μ j) ^ 2 else 0 := fun j => by
          dsimp only [f]
          by_cases hj : j ∈ V'ᶜ
          · rw [if_pos hj, Finset.sum_eq_single j]
            · simp [hj]
            · intro u _ hu; simp [Ne.symm hu]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [if_neg hj]
            have h0 : ∑ u : Fin k, μ u * (if u ∈ V'ᶜ ∧ j = u then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero fun u _ => by
                by_cases hju : j = u
                · subst hju; simp [hj]
                · simp [hju]
            rw [h0]; norm_num
        simp_rw [hpt, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hsq_le : ∑ j ∈ V'ᶜ, (μ j) ^ 2 ≤ (1 / 3) * ∑ j ∈ V'ᶜ, μ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hj := hheavy j
        nlinarith [μ.pos j]
      rw [hsec, hmean]; linarith
    have hcost := gammaInfty_le_of_uncentered_dualPair μ hw hy (by norm_num : (0 : ℝ) < 2 / 9) hvar
    have hsum : ∑ i : Fin k, w i * y i = 2 * ∑ u ∈ V'ᶜ, w u := by
      dsimp only [y]
      rw [Finset.mul_sum]
      have hrew : ∀ i : Fin k, w i * (if i ∈ V'ᶜ then (2 : ℝ) else 0) =
          if i ∈ V'ᶜ then 2 * w i else 0 := fun i => by split_ifs <;> ring
      simp_rw [hrew, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum] at hcost
    linarith [hB1]
  push Not at hV'_small
  -- Easy Case 2: some sphere `v₀ ∈ V'_sph` is `2/3`-balanced on `V'`
  by_cases hbal_sph : ∃ v₀ ∈ V', isBall v₀ = false ∧
      (∑ u ∈ V'.filter (fun u => u ≠ v₀ ∧ ¬ Γ.Adj u v₀ ∧
        ∃ z ∈ mixedObj (isBall u) (c u) (r u), dist z (c v₀) < r v₀), μ u) ≤ 2 / 3 ∧
      (∑ u ∈ V'.filter (fun u => u ≠ v₀ ∧ ¬ Γ.Adj u v₀ ∧
        ∃ z ∈ mixedObj (isBall u) (c u) (r u), r v₀ < dist z (c v₀)), μ u) ≤ 2 / 3
  · obtain ⟨v₀, hv₀, hv₀_sph, hIn_le, hOut_le⟩ := hbal_sph
    let InS := V'.filter (fun u => u ≠ v₀ ∧ ¬ Γ.Adj u v₀ ∧
      ∃ z ∈ mixedObj (isBall u) (c u) (r u), dist z (c v₀) < r v₀)
    let OutS := V'.filter (fun u => u ≠ v₀ ∧ ¬ Γ.Adj u v₀ ∧
      ∃ z ∈ mixedObj (isBall u) (c u) (r u), r v₀ < dist z (c v₀))
    let Z := V'ᶜ ∪ V'.filter (fun u => u = v₀ ∨ Γ.Adj u v₀)
    -- Every `u ∈ Fin k` belongs to exactly one of `InS`, `OutS`, `Z`, and no edge crosses `InS`–`OutS`!
    have hdisj_IO : Disjoint InS OutS := by
      rw [Finset.disjoint_left]; intro u h1 h2
      obtain ⟨_, huv, hnadj, z1, hz1, hlt⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, _, _, z2, hz2, hgt⟩ := Finset.mem_filter.mp h2
      have hdisj_sph : (mixedObj (isBall u) (c u) (r u) ∩ Metric.sphere (c v₀) (r v₀)).Nonempty →
          False := fun hne => hnadj ((hadj u v₀).mpr ⟨huv, by simpa [mixedObj, hv₀_sph] using hne⟩)
      have hs := mixedObj_side_of_disjoint_sphere hd2 (hr u) (hr v₀) hz1 hdisj_sph
      exact not_lt_of_gt (hs.2.1 hlt z2 hz2) hgt
    have hdisj_IZ : Disjoint InS Z := by
      rw [Finset.disjoint_left]; intro u h1 h2
      obtain ⟨huV', huv, hnadj, _⟩ := Finset.mem_filter.mp h1
      rcases Finset.mem_union.mp h2 with hcomp | hnb
      · exact (Finset.mem_compl.mp hcomp) huV'
      · rcases (Finset.mem_filter.mp hnb).2 with rfl | hadju
        · exact huv rfl
        · exact hnadj hadju
    have hdisj_OZ : Disjoint OutS Z := by
      rw [Finset.disjoint_left]; intro u h1 h2
      obtain ⟨huV', huv, hnadj, _⟩ := Finset.mem_filter.mp h1
      rcases Finset.mem_union.mp h2 with hcomp | hnb
      · exact (Finset.mem_compl.mp hcomp) huV'
      · rcases (Finset.mem_filter.mp hnb).2 with rfl | hadju
        · exact huv rfl
        · exact hnadj hadju
    have hcover : ∀ u : Fin k, u ∈ InS ∨ u ∈ OutS ∨ u ∈ Z := by
      intro u
      by_cases huZ : u ∈ Z
      · exact Or.inr (Or.inr huZ)
      · have huV' : u ∈ V' := by
          by_contra hnot; exact huZ (Finset.mem_union_left _ (Finset.mem_compl.mpr hnot))
        have huv : u ≠ v₀ := fun h =>
          huZ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huV', Or.inl h⟩))
        have hnadj : ¬ Γ.Adj u v₀ := fun h =>
          huZ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huV', Or.inr h⟩))
        let z0 : EuclideanSpace ℝ (Fin d) := c u + r u • stdUnit ⟨0, by omega⟩
        have hz0_dist : dist z0 (c u) = r u := by
          rw [dist_eq_norm, show z0 - c u = r u • stdUnit ⟨0, by omega⟩ by dsimp only [z0]; abel,
            norm_smul, Real.norm_eq_abs, abs_of_pos (hr u), stdUnit_norm, mul_one]
        have hz0_mem : z0 ∈ mixedObj (isBall u) (c u) (r u) := by
          cases hb : isBall u
          · simp only [mixedObj, Bool.false_eq_true, ↓reduceIte, Metric.mem_sphere]; exact hz0_dist
          · simp only [mixedObj, ↓reduceIte, Metric.mem_closedBall]; exact le_of_eq hz0_dist
        have hdisj_sph : (mixedObj (isBall u) (c u) (r u) ∩ Metric.sphere (c v₀) (r v₀)).Nonempty →
            False := fun hne => hnadj ((hadj u v₀).mpr ⟨huv, by simpa [mixedObj, hv₀_sph] using hne⟩)
        have hne := (mixedObj_side_of_disjoint_sphere hd2 (hr u) (hr v₀) hz0_mem hdisj_sph).1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl (Finset.mem_filter.mpr ⟨huV', huv, hnadj, z0, hz0_mem, hlt⟩)
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨huV', huv, hnadj, z0, hz0_mem, hgt⟩))
    have hno_edge_IO : ∀ u ∈ InS, ∀ w ∈ OutS, ¬ Γ.Adj u w := by
      intro u hu w hw hadjuw
      obtain ⟨_, huv, hnadj_u, z1, hz1, hlt⟩ := Finset.mem_filter.mp hu
      obtain ⟨_, hwv, hnadj_w, z2, hz2, hgt⟩ := Finset.mem_filter.mp hw
      obtain ⟨_, z, hzu, hzw⟩ := (hadj u w).mp hadjuw
      have hdisj_u : (mixedObj (isBall u) (c u) (r u) ∩ Metric.sphere (c v₀) (r v₀)).Nonempty →
          False := fun hne => hnadj_u ((hadj u v₀).mpr ⟨huv, by simpa [mixedObj, hv₀_sph] using hne⟩)
      have hdisj_w : (mixedObj (isBall w) (c w) (r w) ∩ Metric.sphere (c v₀) (r v₀)).Nonempty →
          False := fun hne => hnadj_w ((hadj w v₀).mpr ⟨hwv, by simpa [mixedObj, hv₀_sph] using hne⟩)
      have h1 := (mixedObj_side_of_disjoint_sphere hd2 (hr u) (hr v₀) hz1 hdisj_u).2.1 hlt z hzu
      have h2 := (mixedObj_side_of_disjoint_sphere hd2 (hr w) (hr v₀) hz2 hdisj_w).2.2 hgt z hzw
      linarith
    -- Embedding `f : Fin k → Fin (2 + k) → ℝ`: `e_0` on `InS`, `e_1` on `OutS`, `e_{2 + u}` on `Z`
    let f : Fin k → Fin (2 + k) → ℝ := fun u j =>
      if u ∈ InS then (if j.val = 0 then 1 else 0)
      else if u ∈ OutS then (if j.val = 1 then 1 else 0)
      else (if j.val = 2 + u.val then 1 else 0)
    let y : Fin k → ℝ := fun u => if u ∈ Z then 2 else 0
    have hf_unit_norm : ∀ u : Fin k, ∑ j : Fin (2 + k), (f u j) ^ 2 = 1 := by
      intro u; dsimp only [f]
      split_ifs with h1 h2
      · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 + k))]
        · simp
        · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (2 + k))]
        · simp
        · intro j _ hj; have : j.val ≠ 1 := fun h => hj (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single (⟨2 + u.val, by omega⟩ : Fin (2 + k))]
        · simp
        · intro j _ hj; have : j.val ≠ 2 + u.val := fun h => hj (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hy : IsFeasibleDualPair Γ f y := by
      refine ⟨fun u => by dsimp only [y]; split_ifs <;> norm_num, fun u v huv => ?_⟩
      by_cases huI : u ∈ InS
      · by_cases hvI : v ∈ InS
        · have h0 : sqDist f u v = 0 := Finset.sum_eq_zero fun j _ => by simp [f, huI, hvI]
          rw [h0]; exact add_nonneg (by dsimp only [y]; split_ifs <;> norm_num)
            (by dsimp only [y]; split_ifs <;> norm_num)
        · have hvZ : v ∈ Z := by
            rcases hcover v with h | h | h
            · exact absurd h hvI
            · exact absurd huv (hno_edge_IO u huI v h)
            · exact h
          have hle : sqDist f u v ≤ 2 * (∑ j, (f u j) ^ 2) + 2 * (∑ j, (f v j) ^ 2) := by
            unfold sqDist; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (f u j + f v j)]
          -- Better: `f u` and `f v` have disjoint support, so `sqDist f u v = 2`!
          have hsq2 : sqDist f u v ≤ 2 := by
            have hinner : ∑ j : Fin (2 + k), f u j * f v j = 0 :=
              Finset.sum_eq_zero fun j _ => by
                have hvO : v ∉ OutS := Finset.disjoint_right.mp hdisj_OZ hvZ
                dsimp only [f]; rw [if_pos huI, if_neg hvI, if_neg hvO]
                split_ifs with h0 h2 <;> try norm_num
                omega
            have hexp : sqDist f u v =
                (∑ j, (f u j) ^ 2) + (∑ j, (f v j) ^ 2) - 2 * ∑ j, f u j * f v j := by
              unfold sqDist; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro j _; ring
            rw [hexp, hf_unit_norm u, hf_unit_norm v, hinner]; norm_num
          have hy_ge : 2 ≤ y u + y v := by
            dsimp only [y]; rw [if_pos hvZ]; split_ifs <;> norm_num
          linarith
      · by_cases huO : u ∈ OutS
        · by_cases hvO : v ∈ OutS
          · have h0 : sqDist f u v = 0 := Finset.sum_eq_zero fun j _ => by
              have hvI : v ∉ InS := Finset.disjoint_right.mp hdisj_IO hvO
              simp [f, huI, huO, hvI, hvO]
            rw [h0]; exact add_nonneg (by dsimp only [y]; split_ifs <;> norm_num)
              (by dsimp only [y]; split_ifs <;> norm_num)
          · have hvZ : v ∈ Z := by
              rcases hcover v with h | h | h
              · exact absurd huv.symm (hno_edge_IO v h u huO)
              · exact absurd h hvO
              · exact h
            have hsq2 : sqDist f u v ≤ 2 := by
              have hinner : ∑ j : Fin (2 + k), f u j * f v j = 0 :=
                Finset.sum_eq_zero fun j _ => by
                  have hvI : v ∉ InS := Finset.disjoint_right.mp hdisj_IZ hvZ
                  dsimp only [f]; rw [if_neg huI, if_pos huO, if_neg hvI, if_neg hvO]
                  split_ifs with h1 h2 <;> try norm_num
                  omega
              have hexp : sqDist f u v =
                  (∑ j, (f u j) ^ 2) + (∑ j, (f v j) ^ 2) - 2 * ∑ j, f u j * f v j := by
                unfold sqDist; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl; intro j _; ring
              rw [hexp, hf_unit_norm u, hf_unit_norm v, hinner]; norm_num
            have hy_ge : 2 ≤ y u + y v := by
              dsimp only [y]; rw [if_pos hvZ]; split_ifs <;> norm_num
            linarith
        · have huZ : u ∈ Z := by rcases hcover u with h | h | h <;> tauto
          have hsq2 : sqDist f u v ≤ 2 := by
            have hinner_nn : 0 ≤ ∑ j : Fin (2 + k), f u j * f v j :=
              Finset.sum_nonneg fun j _ =>
                mul_nonneg (by dsimp only [f]; split_ifs <;> norm_num)
                  (by dsimp only [f]; split_ifs <;> norm_num)
            have hexp : sqDist f u v =
                (∑ j, (f u j) ^ 2) + (∑ j, (f v j) ^ 2) - 2 * ∑ j, f u j * f v j := by
              unfold sqDist; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro j _; ring
            rw [hexp, hf_unit_norm u, hf_unit_norm v]; linarith
          have hy_ge : 2 ≤ y u + y v := by
            dsimp only [y]; rw [if_pos huZ]; split_ifs <;> norm_num
          linarith
    have hvar : (1 / 3 : ℝ) ≤ ∑ i : Fin k, μ i *
        ∑ j : Fin (2 + k), (f i j - ∑ u : Fin k, μ u * f u j) ^ 2 := by
      rw [variance_eq_secondMoment_sub_meanSq]
      have hsec : ∑ i : Fin k, μ i * ∑ j : Fin (2 + k), (f i j) ^ 2 = 1 := by
        simp_rw [hf_unit_norm, mul_one]; exact μ.sum_eq_one
      have hmean_le : ∑ j : Fin (2 + k), (∑ u : Fin k, μ u * f u j) ^ 2 ≤ 2 / 3 := by
        have hpt : ∀ j : Fin (2 + k),
            (∑ u : Fin k, μ u * f u j) ≤ 2 / 3 := by
          intro j
          by_cases hj0 : j.val = 0
          · have heq : ∑ u : Fin k, μ u * f u j = ∑ u ∈ InS, μ u := by
              have hrew : ∀ u : Fin k, μ u * f u j = if u ∈ InS then μ u else 0 := fun u => by
                dsimp only [f]
                by_cases huI : u ∈ InS
                · simp [huI, hj0]
                · by_cases huO : u ∈ OutS
                  · simp [huI, huO, hj0]
                  · have : j.val ≠ 2 + u.val := by omega
                    simp [huI, huO, this]
              simp_rw [hrew, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            rw [heq]; exact hIn_le
          · by_cases hj1 : j.val = 1
            · have heq : ∑ u : Fin k, μ u * f u j = ∑ u ∈ OutS, μ u := by
                have hrew : ∀ u : Fin k, μ u * f u j = if u ∈ OutS then μ u else 0 := fun u => by
                  dsimp only [f]
                  by_cases huO : u ∈ OutS
                  · have huI : u ∉ InS := Finset.disjoint_right.mp hdisj_IO huO
                    simp [huI, huO, hj1]
                  · by_cases huI : u ∈ InS
                    · simp [huI, huO, hj1]
                    · have : j.val ≠ 2 + u.val := by omega
                      simp [huI, huO, this]
                simp_rw [hrew, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
              rw [heq]; exact hOut_le
            · let u0 : Fin k := ⟨j.val - 2, by omega⟩
              have hle : ∑ u : Fin k, μ u * f u j ≤ μ u0 := by
                rw [Finset.sum_eq_single u0]
                · have hfu : f u0 j ≤ 1 := by dsimp only [f]; split_ifs <;> norm_num
                  exact mul_le_of_le_one_right (le_of_lt (μ.pos u0)) hfu
                · intro u _ hu
                  have h0 : f u j = 0 := by
                    dsimp only [f]
                    have hne : j.val ≠ 2 + u.val := fun h =>
                      hu (Fin.ext (show u.val = j.val - 2 by omega))
                    by_cases hI : u ∈ InS
                    · rw [if_pos hI, if_neg hj0]
                    · by_cases hO : u ∈ OutS
                      · rw [if_neg hI, if_pos hO, if_neg hj1]
                      · rw [if_neg hI, if_neg hO, if_neg hne]
                  rw [h0, mul_zero]
                · intro h; exact absurd (Finset.mem_univ _) h
              linarith [hheavy u0]
        have hmean_sum : ∑ j : Fin (2 + k), (∑ u : Fin k, μ u * f u j) = 1 := by
          rw [Finset.sum_comm]
          have h1 : ∀ u : Fin k, ∑ j : Fin (2 + k), μ u * f u j = μ u := by
            intro u; rw [← Finset.mul_sum]
            have hf1 : ∑ j : Fin (2 + k), f u j = 1 := by
              have hsq : ∀ j, f u j = (f u j) ^ 2 := fun j => by
                dsimp only [f]
                by_cases hI : u ∈ InS
                · rw [if_pos hI]; split_ifs <;> norm_num
                · by_cases hO : u ∈ OutS
                  · rw [if_neg hI, if_pos hO]; split_ifs <;> norm_num
                  · rw [if_neg hI, if_neg hO]; split_ifs <;> norm_num
              rw [Finset.sum_congr rfl fun j _ => hsq j]; exact hf_unit_norm u
            rw [hf1, mul_one]
          simp_rw [h1]; exact μ.sum_eq_one
        calc
          ∑ j : Fin (2 + k), (∑ u : Fin k, μ u * f u j) ^ 2
              ≤ ∑ j : Fin (2 + k), (2 / 3) * (∑ u : Fin k, μ u * f u j) := by
                refine Finset.sum_le_sum fun j _ => ?_
                have hnn : 0 ≤ ∑ u : Fin k, μ u * f u j :=
                  Finset.sum_nonneg fun u _ => mul_nonneg (le_of_lt (μ.pos u))
                    (by dsimp only [f]; split_ifs <;> norm_num)
                nlinarith [hpt j]
          _ = (2 / 3) * ∑ j : Fin (2 + k), (∑ u : Fin k, μ u * f u j) := (Finset.mul_sum _ _ _).symm
          _ = 2 / 3 := by rw [hmean_sum, mul_one]
      rw [hsec]; linarith
    have hcost := gammaInfty_le_of_uncentered_dualPair μ hw hy (by norm_num : (0 : ℝ) < 1 / 3) hvar
    have hsum : ∑ i : Fin k, w i * y i ≤
        2 * ((∑ u ∈ V'ᶜ, w u) + ∑ u ∈ V'.filter (fun u => u = v₀ ∨ Γ.Adj u v₀), w u) := by
      have hrew : ∑ i : Fin k, w i * y i = 2 * ∑ u ∈ Z, w u := by
        have hpt : ∀ i : Fin k, w i * y i = if i ∈ Z then 2 * w i else 0 := fun i => by
          dsimp only [y]; split_ifs <;> ring
        simp_rw [hpt, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.mul_sum]
      rw [hrew]
      have hsub : ∑ u ∈ Z, w u ≤
          (∑ u ∈ V'ᶜ, w u) + ∑ u ∈ V'.filter (fun u => u = v₀ ∨ Γ.Adj u v₀), w u := by
        have h1 := Finset.sum_union_inter (s₁ := V'ᶜ)
          (s₂ := V'.filter (fun u => u = v₀ ∨ Γ.Adj u v₀)) (f := w)
        have h2 : 0 ≤ ∑ u ∈ V'ᶜ ∩ V'.filter (fun u => u = v₀ ∨ Γ.Adj u v₀), w u :=
          Finset.sum_nonneg fun i _ => le_of_lt (hw i)
        dsimp only [Z]; linarith
      linarith
    linarith [hB2 v₀ hv₀ hv₀_sph]
  -- Main Case: build `LightCapSetup` and average random-antichain embedding `f_R` over `ω`!
  push Not at hbal_sph
  have hno_bal : ∀ v ∈ V', isBall v = false →
      2 / 3 < ∑ u ∈ V'.filter (fun u => u ≠ v ∧ ¬ Γ.Adj u v ∧
        ∃ z ∈ mixedObj (isBall u) (c u) (r u), dist z (c v) < r v), μ u ∨
      2 / 3 < ∑ u ∈ V'.filter (fun u => u ≠ v ∧ ¬ Γ.Adj u v ∧
        ∃ z ∈ mixedObj (isBall u) (c u) (r u), r v < dist z (c v)), μ u := by
    intro v hv hvsph
    by_cases h1 : 2 / 3 < ∑ u ∈ V'.filter (fun u => u ≠ v ∧ ¬ Γ.Adj u v ∧
        ∃ z ∈ mixedObj (isBall u) (c u) (r u), dist z (c v) < r v), μ u
    · exact Or.inl h1
    · push Not at h1
      exact Or.inr (hbal_sph v hv hvsph h1)
  obtain ⟨S⟩ := exists_lightCapSetup hd2 hr hadj hV'_small (fun i _ => hheavy i) hno_bal
  let P := {v : Fin k // v ∈ V' ∧ isBall v = false}
  let probP : P → ℝ := fun v => prob v.1
  have hpP0 : ∀ v : P, 0 ≤ probP v := fun v => hp0 v.1
  have hpP1 : ∀ v : P, probP v ≤ 1 := fun v => hp1 v.1
  have hpP_deg : ∀ v : P, probP v ≤ 1 / (((V'.filter (fun u => Γ.Adj v.1 u)).card : ℝ) + 1) :=
    fun v => hp_deg v.1 v.2.1 v.2.2
  let qOpenP : P → ℝ := fun v =>
    ∑ ω : P → Bool, bernoulliWeight probP ω *
      (if greedyOpen S.ltCap S.ltCap_irrefl S.ltCap_trans ω v then 1 else 0)
  let qOpen : Fin k → ℝ := fun i =>
    if h : i ∈ V' ∧ isBall i = false then qOpenP ⟨i, h⟩ else 0
  have hqOpen_bds : ∀ i : Fin k, 0 ≤ qOpen i ∧ qOpen i ≤ 1 := by
    intro i; dsimp only [qOpen]
    split_ifs with h
    · refine ⟨Finset.sum_nonneg fun ω _ =>
        mul_nonneg (bernoulliWeight_nonneg hpP0 hpP1 ω) (by split_ifs <;> norm_num), ?_⟩
      calc qOpenP ⟨i, h⟩ ≤ ∑ ω : P → Bool, bernoulliWeight probP ω * 1 :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
              (by split_ifs <;> norm_num) (bernoulliWeight_nonneg hpP0 hpP1 ω)
        _ = 1 := by simp [sum_bernoulliWeight_eq_one]
    · norm_num
  have hsph_pack : ∑ i ∈ V'.filter (fun i => isBall i = false),
      (prob i * qOpen i) * (S.ρL i) ^ d ≤ 48 * (16 : ℝ) ^ d := by
    have h1 := S.sphere_antichain_pack hpP0 hpP1 hpP_deg
    have heq : ∑ i ∈ V'.filter (fun i => isBall i = false),
        (prob i * qOpen i) * (S.ρL i) ^ d =
        ∑ v : P, (probP v * qOpenP v) * (S.ρL v.1) ^ d := by
      have h2 := Finset.sum_coe_sort (V'.filter (fun i => isBall i = false))
        (fun i => (prob i * qOpen i) * (S.ρL i) ^ d)
      rw [← h2]
      refine Fintype.sum_equiv
        { toFun := fun v => ⟨v.1, (Finset.mem_filter.mp v.2).1, (Finset.mem_filter.mp v.2).2⟩
          invFun := fun v => ⟨v.1, Finset.mem_filter.mpr ⟨v.2.1, v.2.2⟩⟩
          left_inv := fun v => Subtype.ext rfl
          right_inv := fun v => Subtype.ext rfl } _ _ fun v => ?_
      have hv : v.1 ∈ V' ∧ isBall v.1 = false := Finset.mem_filter.mp v.2
      simp [qOpen, probP, hv]
    rw [heq]; exact h1
  let yOf : (P → Bool) → Fin k → ℝ := lightCapDualY S
  have hper_omega : ∀ ω : P → Bool,
      gammaInfty (bidirectedDigraph Γ) μ (vertexCostCapacities _ w hw) ≤
        18 * ∑ u : Fin k, w u * yOf ω u := fun ω =>
    mixedBallSphere_per_omega_gammaInfty_le hadj hV'_small hw S ω
  -- 4. Average `hper_omega` over `ω : P → Bool` with `bernoulliWeight probP ω`!
  have havg : gammaInfty (bidirectedDigraph Γ) μ (vertexCostCapacities _ w hw) ≤
      18 * ∑ u : Fin k, w u * ∑ ω : P → Bool, bernoulliWeight probP ω * yOf ω u := by
    have h1 : ∑ ω : P → Bool, bernoulliWeight probP ω *
          gammaInfty (bidirectedDigraph Γ) μ (vertexCostCapacities _ w hw) ≤
        ∑ ω : P → Bool, bernoulliWeight probP ω * (18 * ∑ u : Fin k, w u * yOf ω u) :=
      Finset.sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (hper_omega ω) (bernoulliWeight_nonneg hpP0 hpP1 ω)
    rw [← Finset.sum_mul, sum_bernoulliWeight_eq_one probP, one_mul] at h1
    have h2 : ∑ ω : P → Bool, bernoulliWeight probP ω * (18 * ∑ u : Fin k, w u * yOf ω u) =
        18 * ∑ u : Fin k, w u * ∑ ω : P → Bool, bernoulliWeight probP ω * yOf ω u := by
      have hstep : ∀ ω, bernoulliWeight probP ω * (18 * ∑ u : Fin k, w u * yOf ω u) =
          18 * ∑ u : Fin k, w u * (bernoulliWeight probP ω * yOf ω u) := fun ω => by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _; ring
      simp_rw [hstep, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      rw [← Finset.mul_sum]
    rwa [h2] at h1
  -- Evaluate `∑ u, w u * ∑ ω, bernoulliWeight probP ω * yOf ω u`
  have hexp_eq :
      ∑ u : Fin k, w u * ∑ ω : P → Bool, bernoulliWeight probP ω * yOf ω u =
        4 * (∑ u ∈ V'ᶜ, w u) +
        16 * (∑ u ∈ V'.filter (fun u => isBall u = true), w u * (S.ρL u) ^ 2) +
        16 * (∑ u ∈ V'.filter (fun u => isBall u = false), w u * qOpen u * (S.ρL u) ^ 2) +
        64 * (∑ v ∈ V'.filter (fun v => isBall v = false),
          (prob v * qOpen v) *
            (∑ u ∈ V'.filter (fun u => u = v ∨ Γ.Adj u v), w u) * (S.ρL v) ^ 2) := by
    have hEy : ∀ u : Fin k, ∑ ω : P → Bool, bernoulliWeight probP ω * yOf ω u =
        if u ∈ V' then
          (if isBall u = true then 16 * (S.ρL u) ^ 2 else 16 * qOpen u * (S.ρL u) ^ 2) +
          64 * ∑ v ∈ Finset.univ.filter (fun v : P => u = v.1 ∨ Γ.Adj u v.1),
            (probP v * qOpenP v) * (S.ρL v.1) ^ 2
        else 4 := by
      intro u; dsimp only [yOf, lightCapDualY]
      by_cases hu : u ∈ V'
      · rw [if_pos hu]; simp_rw [dif_pos hu, mul_add, Finset.sum_add_distrib]
        congr 1
        · by_cases hb : isBall u = true
          · simp only [hb, ↓reduceIte, ← Finset.sum_mul, sum_bernoulliWeight_eq_one probP, one_mul]
          · have hbf : isBall u = false := Bool.eq_false_iff.mpr hb
            simp only [if_neg hb, dif_pos hbf]
            have hq : qOpen u = qOpenP ⟨u, hu, hbf⟩ := by simp [qOpen, hu, hbf]
            rw [hq]
            have hstep : ∀ ω : P → Bool,
                bernoulliWeight probP ω *
                  (if greedyOpen S.ltCap S.ltCap_irrefl S.ltCap_trans ω ⟨u, hu, hbf⟩
                   then 16 * (S.ρL u) ^ 2 else 0) =
                (16 * (S.ρL u) ^ 2) * (bernoulliWeight probP ω *
                  (if greedyOpen S.ltCap S.ltCap_irrefl S.ltCap_trans ω ⟨u, hu, hbf⟩
                   then 1 else 0)) := fun ω => by split_ifs <;> ring
            rw [Finset.sum_congr rfl fun ω _ => hstep ω, ← Finset.mul_sum]
            dsimp only [qOpenP]; ring
        · have hrew : ∀ ω : P → Bool,
              bernoulliWeight probP ω * (64 * ∑ v ∈ Finset.univ.filter (fun v : P =>
                greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans ω v = true ∧
                (u = v.1 ∨ Γ.Adj u v.1)), (S.ρL v.1) ^ 2) =
              64 * ∑ v ∈ Finset.univ.filter (fun v : P => u = v.1 ∨ Γ.Adj u v.1),
                (bernoulliWeight probP ω *
                  (if greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans ω v = true then 1 else 0)) *
                  (S.ρL v.1) ^ 2 := by
            intro ω
            rw [Finset.mul_sum, Finset.mul_sum]
            have hfilt : Finset.univ.filter (fun v : P =>
                greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans ω v = true ∧
                (u = v.1 ∨ Γ.Adj u v.1)) =
              (Finset.univ.filter (fun v : P => u = v.1 ∨ Γ.Adj u v.1)).filter
                (fun v : P => greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans ω v = true) := by
              ext v; simp [and_comm]
            rw [hfilt, Finset.sum_filter, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
          rw [Finset.sum_congr rfl fun ω _ => hrew ω, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro v _
          rw [← Finset.sum_mul, sum_bernoulliWeight_greedyAntichain S.ltCap S.ltCap_irrefl S.ltCap_trans]
      · rw [if_neg hu]; simp_rw [dif_neg hu, ← Finset.sum_mul, sum_bernoulliWeight_eq_one probP, one_mul]
    simp_rw [hEy]
    rw [← Finset.sum_add_sum_compl V']
    have hcomp : ∑ u ∈ V'ᶜ, w u * (if u ∈ V' then
        (if isBall u = true then 16 * (S.ρL u) ^ 2 else 16 * qOpen u * (S.ρL u) ^ 2) +
        64 * ∑ v ∈ Finset.univ.filter (fun v : P => u = v.1 ∨ Γ.Adj u v.1),
          (probP v * qOpenP v) * (S.ρL v.1) ^ 2 else 4) = 4 * ∑ u ∈ V'ᶜ, w u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [if_neg (Finset.mem_compl.mp hu)]; ring
    rw [hcomp]
    have hV'_eq : ∑ u ∈ V', w u * (if u ∈ V' then
        (if isBall u = true then 16 * (S.ρL u) ^ 2 else 16 * qOpen u * (S.ρL u) ^ 2) +
        64 * ∑ v ∈ Finset.univ.filter (fun v : P => u = v.1 ∨ Γ.Adj u v.1),
          (probP v * qOpenP v) * (S.ρL v.1) ^ 2 else 4) =
        16 * (∑ u ∈ V'.filter (fun u => isBall u = true), w u * (S.ρL u) ^ 2) +
        16 * (∑ u ∈ V'.filter (fun u => isBall u = false), w u * qOpen u * (S.ρL u) ^ 2) +
        64 * (∑ v ∈ V'.filter (fun v => isBall v = false),
          (prob v * qOpen v) *
            (∑ u ∈ V'.filter (fun u => u = v ∨ Γ.Adj u v), w u) * (S.ρL v) ^ 2) := by
      have h1 : ∀ u ∈ V', w u * (if u ∈ V' then
          (if isBall u = true then 16 * (S.ρL u) ^ 2 else 16 * qOpen u * (S.ρL u) ^ 2) +
          64 * ∑ v ∈ Finset.univ.filter (fun v : P => u = v.1 ∨ Γ.Adj u v.1),
            (probP v * qOpenP v) * (S.ρL v.1) ^ 2 else 4) =
          (if isBall u = true then 16 * (w u * (S.ρL u) ^ 2) else 0) +
          (if isBall u = false then 16 * (w u * qOpen u * (S.ρL u) ^ 2) else 0) +
          64 * ∑ v : P, if u = v.1 ∨ Γ.Adj u v.1 then
            w u * ((probP v * qOpenP v) * (S.ρL v.1) ^ 2) else 0 := by
        intro u hu; rw [if_pos hu, mul_add]
        have hpart1 : w u * (if isBall u = true then 16 * (S.ρL u) ^ 2
              else 16 * qOpen u * (S.ρL u) ^ 2) =
            (if isBall u = true then 16 * (w u * (S.ρL u) ^ 2) else 0) +
            (if isBall u = false then 16 * (w u * qOpen u * (S.ρL u) ^ 2) else 0) := by
          cases isBall u
          · simp; ring
          · simp; ring
        have hpart2 : w u * (64 * ∑ v ∈ Finset.univ.filter (fun v : P => u = v.1 ∨ Γ.Adj u v.1),
              (probP v * qOpenP v) * (S.ρL v.1) ^ 2) =
            64 * ∑ v : P, if u = v.1 ∨ Γ.Adj u v.1 then
              w u * ((probP v * qOpenP v) * (S.ρL v.1) ^ 2) else 0 := by
          rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
        rw [hpart1, hpart2]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      have hswap : ∑ v : P, ∑ u ∈ V', (if u = v.1 ∨ Γ.Adj u v.1 then
            w u * ((probP v * qOpenP v) * (S.ρL v.1) ^ 2) else 0) =
          ∑ v ∈ V'.filter (fun v => isBall v = false),
            (prob v * qOpen v) *
              (∑ u ∈ V'.filter (fun u => u = v ∨ Γ.Adj u v), w u) * (S.ρL v) ^ 2 := by
        have h2 := Finset.sum_coe_sort (V'.filter (fun v => isBall v = false))
          (fun v => (prob v * qOpen v) *
            (∑ u ∈ V'.filter (fun u => u = v ∨ Γ.Adj u v), w u) * (S.ρL v) ^ 2)
        rw [← h2]
        refine Fintype.sum_equiv
          { toFun := fun v => ⟨v.1, Finset.mem_filter.mpr ⟨v.2.1, v.2.2⟩⟩
            invFun := fun v => ⟨v.1, (Finset.mem_filter.mp v.2).1, (Finset.mem_filter.mp v.2).2⟩
            left_inv := fun v => Subtype.ext rfl
            right_inv := fun v => Subtype.ext rfl } _ _ fun v => ?_
        rw [← Finset.sum_filter, ← Finset.sum_mul]
        have hv : v.1 ∈ V' ∧ isBall v.1 = false := v.2
        simp only [Equiv.coe_fn_mk, qOpen, probP, dif_pos hv]
        ring
      rw [hswap]
    rw [hV'_eq]; ring
  rw [hexp_eq] at havg
  exact havg.trans (hB3 S.ρL qOpen (fun i => ⟨S.ρL_pos i, S.ρL_lt2 i⟩) hqOpen_bds S.ball_pack hsph_pack)

/-! ### Part 7C: Unconditional `d ≥ 4` Eigenvalue & `d = 3` Degree-Weighted `γ_{5/3}` Bounds (ZERO `L`!) -/

/-- Helper: for `4 ≤ d`, `(48 * 16^d)^{2/d} ≤ 2048` (pure absolute constant, ZERO `d`-dependence!). -/
private lemma rpow_48_16_d4_le {d : ℕ} (hd4 : 4 ≤ d) :
    (48 * (16 : ℝ) ^ d) ^ ((2 : ℝ) / d) ≤ 2048 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h2d_le : (2 : ℝ) / d ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 2)]
    have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
    linarith
  rw [Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_natCast (16 : ℝ) d, ← Real.rpow_mul (by norm_num),
    mul_div_cancel₀ 2 (ne_of_gt hd_pos), Real.rpow_two]
  have h48 : (48 : ℝ) ^ ((2 : ℝ) / d) ≤ 8 := by
    calc (48 : ℝ) ^ ((2 : ℝ) / d)
        ≤ (48 : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2d_le
      _ ≤ (64 : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 8 := by
          rw [show (64 : ℝ) = 8 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
  linarith [mul_le_mul_of_nonneg_right h48 (by norm_num : (0 : ℝ) ≤ 16 ^ 2)]

/-- Helper: at `d = 3`, `(48 * 16^3)^{2/3} ≤ 4096`. -/
private lemma rpow_48_16_d3_le :
    (48 * (16 : ℝ) ^ 3) ^ ((2 : ℝ) / 3) ≤ 4096 := by
  have hle : (48 : ℝ) * (16 : ℝ) ^ 3 ≤ (64 : ℝ) ^ 3 := by norm_num
  calc (48 * (16 : ℝ) ^ 3) ^ ((2 : ℝ) / 3)
      ≤ ((64 : ℝ) ^ 3) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (by norm_num) hle (by norm_num)
    _ = (64 : ℝ) ^ (2 : ℝ) := by
        rw [← Real.rpow_natCast (64 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num
    _ = 4096 := by norm_num

/-- Three-term AM-GM Hölder helper for `4 ≤ d`:
if `∑_{i ∈ S} (1 / a i) * f i * ρ i ^ d ≤ Cpack`, `∑_{i ∈ S} a i ≤ D`, `S.card ≤ n`,
and `0 ≤ f i ≤ 1`, then `∑_{i ∈ S} f i * ρ i ^ 2 ≤ Cpack^{2/d} * D^{2/d} * n^{1 - 4/d}`. -/
private lemma holder_threeTerm_d4 {k d : ℕ} (hd4 : 4 ≤ d)
    (S : Finset (Fin k)) {a f ρ : Fin k → ℝ} {Cpack D N : ℝ}
    (hCpack : 0 < Cpack) (hD : 0 < D) (hN : 0 < N)
    (hcard : (S.card : ℝ) ≤ N)
    (ha : ∀ i ∈ S, 0 < a i) (hf : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ 1) (hρ : ∀ i ∈ S, 0 < ρ i)
    (hpack : ∑ i ∈ S, (1 / a i) * f i * (ρ i) ^ d ≤ Cpack)
    (hsum_a : ∑ i ∈ S, a i ≤ D) :
    ∑ i ∈ S, f i * (ρ i) ^ 2 ≤
      Cpack ^ ((2 : ℝ) / d) * D ^ ((2 : ℝ) / d) * N ^ (1 - (4 : ℝ) / d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h4d_le1 : (4 : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd4)
  have h2d_le1 : (2 : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast (by omega : 2 ≤ d))
  set Kden : ℝ := Cpack ^ ((2 : ℝ) / d) * D ^ ((2 : ℝ) / d) * N ^ (-(4 : ℝ) / d)
  have hKden_pos : 0 < Kden := by positivity
  have hpt : ∀ i ∈ S, f i * (ρ i) ^ 2 / Kden ≤
      ((2 : ℝ) / d) * (N * ((1 / a i) * f i * (ρ i) ^ d) / Cpack) +
      ((2 : ℝ) / d) * (N * a i / D) + (1 - (4 : ℝ) / d) := by
    intro i hi
    have ha_nn : 0 ≤ N * ((1 / a i) * f i * (ρ i) ^ d) / Cpack := by
      have := (hf i hi).1; have := hρ i hi; have := ha i hi; positivity
    have hb_nn : 0 ≤ N * a i / D := by have := ha i hi; positivity
    have ham := weighted_amgm_three' hd4 ha_nn hb_nn
    have hprod : (N * ((1 / a i) * f i * (ρ i) ^ d) / Cpack) ^ ((2 : ℝ) / d) *
        (N * a i / D) ^ ((2 : ℝ) / d) = (f i) ^ ((2 : ℝ) / d) * (ρ i) ^ 2 / Kden := by
      rw [← Real.mul_rpow ha_nn hb_nn]
      have hsimp : (N * ((1 / a i) * f i * (ρ i) ^ d) / Cpack) * (N * a i / D) =
          (f i * (ρ i) ^ d) * (N ^ 2 / (Cpack * D)) := by
        field_simp [ne_of_gt (ha i hi), ne_of_gt hCpack, ne_of_gt hD]
      rw [hsimp,
        Real.mul_rpow (mul_nonneg (hf i hi).1 (pow_nonneg (le_of_lt (hρ i hi)) d)) (by positivity),
        Real.mul_rpow (hf i hi).1 (pow_nonneg (le_of_lt (hρ i hi)) d),
        ← Real.rpow_natCast (ρ i) d, ← Real.rpow_mul (le_of_lt (hρ i hi)),
        mul_div_cancel₀ 2 (ne_of_gt hd_pos), Real.rpow_two,
        Real.div_rpow (sq_nonneg N) (by positivity),
        Real.mul_rpow (le_of_lt hCpack) (le_of_lt hD),
        ← Real.rpow_natCast N 2, ← Real.rpow_mul (le_of_lt hN), Nat.cast_ofNat,
        show (2 : ℝ) * ((2 : ℝ) / d) = (4 : ℝ) / d by ring]
      dsimp only [Kden]
      rw [show -(4 : ℝ) / d = -((4 : ℝ) / d) by ring, Real.rpow_neg (le_of_lt hN)]
      have h1 : Cpack ^ ((2 : ℝ) / d) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hCpack _)
      have h2 : D ^ ((2 : ℝ) / d) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hD _)
      have h3 : N ^ ((4 : ℝ) / d) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hN _)
      field_simp [h1, h2, h3]
    have hf_le : f i ≤ (f i) ^ ((2 : ℝ) / d) := by
      by_cases hf0 : f i = 0
      · rw [hf0, Real.zero_rpow (by positivity)]
      · have hf_pos : 0 < f i := lt_of_le_of_ne (hf i hi).1 (Ne.symm hf0)
        conv_lhs => rw [← Real.rpow_one (f i)]
        exact Real.rpow_le_rpow_of_exponent_ge hf_pos (hf i hi).2 h2d_le1
    have hmono : f i * (ρ i) ^ 2 / Kden ≤ (f i) ^ ((2 : ℝ) / d) * (ρ i) ^ 2 / Kden :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hf_le (sq_nonneg _)) (le_of_lt hKden_pos)
    exact hmono.trans (hprod ▸ ham)
  have hsum_div : (∑ i ∈ S, f i * (ρ i) ^ 2) / Kden ≤ N := by
    calc (∑ i ∈ S, f i * (ρ i) ^ 2) / Kden
        = ∑ i ∈ S, f i * (ρ i) ^ 2 / Kden := Finset.sum_div _ _ _
      _ ≤ ∑ i ∈ S, (((2 : ℝ) / d) * (N * ((1 / a i) * f i * (ρ i) ^ d) / Cpack) +
            ((2 : ℝ) / d) * (N * a i / D) + (1 - (4 : ℝ) / d)) := Finset.sum_le_sum hpt
      _ = ((2 : ℝ) / d) * (N * (∑ i ∈ S, (1 / a i) * f i * (ρ i) ^ d) / Cpack) +
          ((2 : ℝ) / d) * (N * (∑ i ∈ S, a i) / D) + (1 - (4 : ℝ) / d) * (S.card : ℝ) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
            ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((2 : ℝ) / d) * (N * Cpack / Cpack) + ((2 : ℝ) / d) * (N * D / D) +
          (1 - (4 : ℝ) / d) * N := by
          have h1 : N * (∑ i ∈ S, (1 / a i) * f i * (ρ i) ^ d) / Cpack ≤ N * Cpack / Cpack :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpack (le_of_lt hN)) (le_of_lt hCpack)
          have h2 : N * (∑ i ∈ S, a i) / D ≤ N * D / D :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_a (le_of_lt hN)) (le_of_lt hD)
          have h3 : (1 - (4 : ℝ) / d) * (S.card : ℝ) ≤ (1 - (4 : ℝ) / d) * N :=
            mul_le_mul_of_nonneg_left hcard (by linarith)
          have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / d)
          have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / d)
          linarith
      _ = N := by
          rw [mul_div_cancel_right₀ _ (ne_of_gt hCpack), mul_div_cancel_right₀ _ (ne_of_gt hD)]
          ring
  have hmul := (div_le_iff₀ hKden_pos).mp hsum_div
  have hrew : N * Kden = Cpack ^ ((2 : ℝ) / d) * D ^ ((2 : ℝ) / d) * N ^ (1 - (4 : ℝ) / d) := by
    dsimp only [Kden]
    have hn_pow : N * N ^ (-(4 : ℝ) / d) = N ^ (1 - (4 : ℝ) / d) := by
      conv_lhs => lhs; rw [← Real.rpow_one N]
      rw [← Real.rpow_add hN]; congr 1; ring
    rw [← hn_pow]; ring
  linarith

/-- Two-term AM-GM Hölder helper at `d = 3`:
for `p0 ∈ [2/3, 1]`, if `∑_{v ∈ S} (a v)^{-(1+p0)} * f v * ρ v ^ 3 ≤ C3` and
`∑_{v ∈ S} (a v)^{2-p0} ≤ Mdeg`, with `0 ≤ f v ≤ 1`, then
`∑_{v ∈ S} (a v)^{-p0} * f v * ρ v ^ 2 ≤ C3^{2/3} * Mdeg^{1/3}`. -/
private lemma holder_twoTerm_d3 {k : ℕ} (S : Finset (Fin k))
    {a f ρ : Fin k → ℝ} {p0 C3 Mdeg : ℝ}
    (hC3 : 0 < C3) (hMdeg : 0 < Mdeg)
    (ha : ∀ v ∈ S, 0 < a v) (hf : ∀ v ∈ S, 0 ≤ f v ∧ f v ≤ 1) (hρ : ∀ v ∈ S, 0 < ρ v)
    (hpack : ∑ v ∈ S, (a v) ^ (-(1 + p0)) * f v * (ρ v) ^ 3 ≤ C3)
    (hsum_a : ∑ v ∈ S, (a v) ^ (2 - p0) ≤ Mdeg) :
    ∑ v ∈ S, (a v) ^ (-p0) * f v * (ρ v) ^ 2 ≤
      C3 ^ ((2 : ℝ) / 3) * Mdeg ^ ((1 : ℝ) / 3) := by
  set K : ℝ := C3 ^ ((2 : ℝ) / 3) * Mdeg ^ ((1 : ℝ) / 3)
  have hK_pos : 0 < K := by positivity
  have hpt : ∀ v ∈ S, (a v) ^ (-p0) * f v * (ρ v) ^ 2 / K ≤
      (2 / 3) * ((a v) ^ (-(1 + p0)) * f v * (ρ v) ^ 3 / C3) +
      (1 / 3) * ((a v) ^ (2 - p0) / Mdeg) := by
    intro v hv
    have ha_nn : 0 ≤ (a v) ^ (-(1 + p0)) * f v * (ρ v) ^ 3 / C3 := by
      have := Real.rpow_nonneg (le_of_lt (ha v hv)) (-(1 + p0))
      have := (hf v hv).1; have := hρ v hv; positivity
    have hb_nn : 0 ≤ (a v) ^ (2 - p0) / Mdeg :=
      div_nonneg (Real.rpow_nonneg (le_of_lt (ha v hv)) _) (le_of_lt hMdeg)
    have ham := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num : (0 : ℝ) ≤ 1 / 3) ha_nn hb_nn (by norm_num)
    have hlhs : ((a v) ^ (-(1 + p0)) * f v * (ρ v) ^ 3 / C3) ^ ((2 : ℝ) / 3) *
        ((a v) ^ (2 - p0) / Mdeg) ^ ((1 : ℝ) / 3) =
        (a v) ^ (-p0) * (f v) ^ ((2 : ℝ) / 3) * (ρ v) ^ 2 / K := by
      rw [Real.div_rpow (mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt (ha v hv)) _) (hf v hv).1)
            (pow_nonneg (le_of_lt (hρ v hv)) 3)) (le_of_lt hC3),
        Real.div_rpow (Real.rpow_nonneg (le_of_lt (ha v hv)) _) (le_of_lt hMdeg),
        Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (le_of_lt (ha v hv)) _) (hf v hv).1)
          (pow_nonneg (le_of_lt (hρ v hv)) 3),
        Real.mul_rpow (Real.rpow_nonneg (le_of_lt (ha v hv)) _) (hf v hv).1,
        ← Real.rpow_natCast (ρ v) 3, ← Real.rpow_mul (le_of_lt (hρ v hv)), Nat.cast_ofNat,
        show (3 : ℝ) * ((2 : ℝ) / 3) = 2 by norm_num, Real.rpow_two,
        ← Real.rpow_mul (le_of_lt (ha v hv)), ← Real.rpow_mul (le_of_lt (ha v hv))]
      have hcomb : (a v) ^ (-(1 + p0) * ((2 : ℝ) / 3)) * (a v) ^ ((2 - p0) * ((1 : ℝ) / 3)) =
          (a v) ^ (-p0) := by
        rw [← Real.rpow_add (ha v hv)]; congr 1; ring
      dsimp only [K]
      rw [div_mul_div_comm]
      congr 1
      rw [← hcomb]; ring
    have hf_le : f v ≤ (f v) ^ ((2 : ℝ) / 3) := by
      by_cases hf0 : f v = 0
      · rw [hf0, Real.zero_rpow (by norm_num)]
      · have hfp : 0 < f v := lt_of_le_of_ne (hf v hv).1 (Ne.symm hf0)
        conv_lhs => rw [← Real.rpow_one (f v)]
        exact Real.rpow_le_rpow_of_exponent_ge hfp (hf v hv).2 (by norm_num)
    have hmono : (a v) ^ (-p0) * f v * (ρ v) ^ 2 / K ≤
        (a v) ^ (-p0) * (f v) ^ ((2 : ℝ) / 3) * (ρ v) ^ 2 / K :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hf_le (Real.rpow_nonneg (le_of_lt (ha v hv)) _))
          (sq_nonneg _))
        (le_of_lt hK_pos)
    exact hmono.trans (hlhs ▸ ham)
  have hsum_div : (∑ v ∈ S, (a v) ^ (-p0) * f v * (ρ v) ^ 2) / K ≤ 1 := by
    calc _ = ∑ v ∈ S, (a v) ^ (-p0) * f v * (ρ v) ^ 2 / K := Finset.sum_div _ _ _
      _ ≤ ∑ v ∈ S, ((2 / 3) * ((a v) ^ (-(1 + p0)) * f v * (ρ v) ^ 3 / C3) +
            (1 / 3) * ((a v) ^ (2 - p0) / Mdeg)) := Finset.sum_le_sum hpt
      _ = (2 / 3) * ((∑ v ∈ S, (a v) ^ (-(1 + p0)) * f v * (ρ v) ^ 3) / C3) +
          (1 / 3) * ((∑ v ∈ S, (a v) ^ (2 - p0)) / Mdeg) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.sum_div, ← Finset.sum_div]
      _ ≤ (2 / 3) * 1 + (1 / 3) * 1 := by
          have h1 : (∑ v ∈ S, (a v) ^ (-(1 + p0)) * f v * (ρ v) ^ 3) / C3 ≤ 1 :=
            (div_le_one hC3).mpr hpack
          have h2 : (∑ v ∈ S, (a v) ^ (2 - p0)) / Mdeg ≤ 1 := (div_le_one hMdeg).mpr hsum_a
          linarith
      _ = 1 := by norm_num
  exact (div_le_one hK_pos).mp hsum_div

/-- **Unconditional hereditary `λ₂*` bound for ALL `d ≥ 4` mixed ball–sphere graphs
(ZERO nesting height `L`, ZERO ply, ZERO `d`-dependence!)**:
for any `4 ≤ d`, `4 ≤ n`, `IsMixedBallSphereGraph d Γ`, induced subgraph `Γ.comap ι`, and
`μ : ProbMeasure k` with `∀ i, μ i ≤ 2 / n`:
`λ₂*(Γ.comap ι, μ) ≤ 4194304 · ((∑ v, (deg_Γ(v) + 1)) / n²)^{2/d}`! -/
theorem mixedBallSphere_unconditional_lambda2Star_sub_le {n k d : ℕ}
    (hn : 4 ≤ n) (hd4 : 4 ≤ d)
    {Γ : SimpleGraph (Fin n)} (hmix : IsMixedBallSphereGraph d Γ)
    (ι : Fin k ↪ Fin n) (μ : ProbMeasure k)
    (hμ : ∀ i : Fin k, μ i ≤ 2 / (n : ℝ)) :
    lambda2Star (Γ.comap ι) μ ≤
      4194304 * ((∑ v : Fin n, ((deg Γ v : ℝ) + 1)) / (n : ℝ) ^ 2) ^ ((2 : ℝ) / d) := by
  classical
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_le_n : k ≤ n := by
    have := Fintype.card_le_of_injective ι ι.injective; simpa using this
  have hμ_half : ∀ i : Fin k, μ i ≤ 1 / 2 := fun i => (hμ i).trans <| by
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  obtain ⟨_, isBall, c, r, hr, hadj⟩ := hmix.comap ι
  let Γ' := Γ.comap ι
  set D : ℝ := ∑ v : Fin n, ((deg Γ v : ℝ) + 1)
  have hD_ge_n : (n : ℝ) ≤ D := by
    calc (n : ℝ) = ∑ _v : Fin n, (1 : ℝ) := by simp
      _ ≤ D := Finset.sum_le_sum fun v _ => by linarith [Nat.cast_nonneg (α := ℝ) (deg Γ v)]
  have hD_le_n2 : D ≤ (n : ℝ) ^ 2 := by
    calc D ≤ ∑ _v : Fin n, (n : ℝ) := Finset.sum_le_sum fun v _ => by
          have hlt : deg Γ v < n := by
            unfold deg
            have hss : Finset.univ.filter (fun w => Γ.Adj v w) ⊆ Finset.univ.erase v := by
              intro w hw
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ w⟩
              intro h; subst h; exact Γ.loopless.irrefl w (Finset.mem_filter.mp hw).2
            have h1 := Finset.card_le_card hss
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin] at h1
            omega
          exact_mod_cast (by omega : deg Γ v + 1 ≤ n)
      _ = (n : ℝ) ^ 2 := by simp [sq]
  have hD_pos : 0 < D := lt_of_lt_of_le hn_pos hD_ge_n
  have hdeg_le : ∀ i : Fin k, deg Γ' i ≤ deg Γ (ι i) := fun i => by
    unfold deg
    have hsub : (Finset.univ.filter (fun j => Γ'.Adj i j)).image ι ⊆
        Finset.univ.filter (fun w => Γ.Adj (ι i) w) := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    have h1 := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ ι.injective] at h1
  have hsum_deg'_le : ∑ i : Fin k, ((deg Γ' i : ℝ) + 1) ≤ D := by
    calc ∑ i : Fin k, ((deg Γ' i : ℝ) + 1)
        ≤ ∑ i : Fin k, ((deg Γ (ι i) : ℝ) + 1) :=
          Finset.sum_le_sum fun i _ => by exact_mod_cast Nat.add_le_add_right (hdeg_le i) 1
      _ = ∑ v ∈ Finset.univ.image ι, ((deg Γ v : ℝ) + 1) := by
          rw [Finset.sum_image (fun a _ b _ h => ι.injective h)]
      _ ≤ D := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  set ratio : ℝ := D / (n : ℝ) ^ 2
  have hratio_pos : 0 < ratio := div_pos hD_pos (sq_pos_of_pos hn_pos)
  have hratio_le1 : ratio ≤ 1 := (div_le_one (sq_pos_of_pos hn_pos)).mpr hD_le_n2
  set R2d : ℝ := ratio ^ ((2 : ℝ) / d)
  have hR2d_pos : 0 < R2d := Real.rpow_pos_of_pos hratio_pos _
  have h2d_le_half : (2 : ℝ) / d ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 2)]
    have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
    linarith
  have hinv_n_le_R2d : 1 / (n : ℝ) ≤ R2d := by
    have h1 : 1 / (n : ℝ) ≤ ratio := by
      dsimp only [ratio]; rw [div_le_div_iff₀ hn_pos (sq_pos_of_pos hn_pos)]; nlinarith
    have h2 : ratio ≤ R2d := by
      dsimp only [R2d]; conv_lhs => rw [← Real.rpow_one ratio]
      exact Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le1 (by linarith)
    exact h1.trans h2
  set Δ : ℝ := D ^ (1 - (2 : ℝ) / d) * (n : ℝ) ^ ((4 : ℝ) / d - 1)
  have hΔ_pos : 0 < Δ := by positivity
  have hD_div_nΔ : D / ((n : ℝ) * Δ) = R2d := by
    dsimp only [R2d, ratio, Δ]
    rw [Real.div_rpow (le_of_lt hD_pos) (sq_nonneg (n : ℝ)),
      ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (le_of_lt hn_pos), Nat.cast_ofNat,
      show (2 : ℝ) * ((2 : ℝ) / d) = (4 : ℝ) / d by ring]
    have hD_eq : D = D ^ (1 - (2 : ℝ) / d) * D ^ ((2 : ℝ) / d) := by
      rw [← Real.rpow_add hD_pos]; norm_num
    have hn_eq : (n : ℝ) * (n : ℝ) ^ ((4 : ℝ) / d - 1) = (n : ℝ) ^ ((4 : ℝ) / d) := by
      conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have h1 : (n : ℝ) * (D ^ (1 - (2 : ℝ) / d) * (n : ℝ) ^ ((4 : ℝ) / d - 1)) =
        D ^ (1 - (2 : ℝ) / d) * (n : ℝ) ^ ((4 : ℝ) / d) := by rw [← hn_eq]; ring
    rw [h1]
    conv_lhs => arg 1; rw [hD_eq]
    have hne : D ^ (1 - (2 : ℝ) / d) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hD_pos _)
    have hne2 : (n : ℝ) ^ ((4 : ℝ) / d) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn_pos _)
    field_simp [hne, hne2]
  have hΔ_div_n : Δ / (n : ℝ) ≤ R2d := by
    have heq : Δ / (n : ℝ) = ratio ^ (1 - (2 : ℝ) / d) := by
      dsimp only [Δ, ratio]
      rw [Real.div_rpow (le_of_lt hD_pos) (sq_nonneg (n : ℝ)),
        ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (le_of_lt hn_pos), Nat.cast_ofNat,
        show (2 : ℝ) * (1 - (2 : ℝ) / d) = 2 - (4 : ℝ) / d by ring]
      have hn_eq : (n : ℝ) ^ ((4 : ℝ) / d - 1) / (n : ℝ) = ((n : ℝ) ^ (2 - (4 : ℝ) / d))⁻¹ := by
        rw [← Real.rpow_neg (le_of_lt hn_pos), div_eq_mul_inv, ← Real.rpow_neg_one,
          ← Real.rpow_add hn_pos]; congr 1; ring
      rw [mul_div_assoc, hn_eq, ← div_eq_mul_inv]
    rw [heq]
    exact Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le1 (by linarith)
  let V' : Finset (Fin k) := Finset.univ.filter (fun i => ((deg Γ' i : ℝ) + 1) ≤ Δ)
  let degV' : Fin k → ℝ := fun i => ((V'.filter (fun j => Γ'.Adj i j)).card : ℝ) + 1
  have hdegV'_pos : ∀ i, 0 < degV' i := fun i => by dsimp only [degV']; positivity
  have hdegV'_le : ∀ i, degV' i ≤ (deg Γ' i : ℝ) + 1 := fun i => by
    dsimp only [degV', deg]
    have hsub : V'.filter (fun j => Γ'.Adj i j) ⊆ Finset.univ.filter (fun j => Γ'.Adj i j) :=
      fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    exact_mod_cast Nat.add_le_add_right (Finset.card_le_card hsub) 1
  let prob : Fin k → ℝ := fun i => 1 / degV' i
  have hp0 : ∀ i, 0 ≤ prob i := fun i => le_of_lt (one_div_pos.mpr (hdegV'_pos i))
  have hp1 : ∀ i, prob i ≤ 1 := fun i => (div_le_one (hdegV'_pos i)).mpr (by
    dsimp only [degV']; linarith [Nat.cast_nonneg (α := ℝ) (V'.filter (fun j => Γ'.Adj i j)).card])
  have hVhi_le : ∑ u ∈ V'ᶜ, μ u ≤ 2 * R2d := by
    have h1 : ∑ u ∈ V'ᶜ, μ u ≤ (2 / (n : ℝ)) * (D / Δ) := by
      calc ∑ u ∈ V'ᶜ, μ u
          ≤ ∑ u ∈ V'ᶜ, (2 / (n : ℝ)) * (((deg Γ' u : ℝ) + 1) / Δ) := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hgt : Δ < (deg Γ' u : ℝ) + 1 := by
              have hnot := Finset.mem_compl.mp hu
              simp only [V', Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
              exact hnot
            exact (hμ u).trans (le_mul_of_one_le_right (by positivity)
              ((one_le_div hΔ_pos).mpr (le_of_lt hgt)))
        _ = (2 / (n : ℝ)) * ((∑ u ∈ V'ᶜ, ((deg Γ' u : ℝ) + 1)) / Δ) := by
            rw [← Finset.mul_sum, ← Finset.sum_div]
        _ ≤ (2 / (n : ℝ)) * (D / Δ) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ => by positivity)).trans hsum_deg'_le) (le_of_lt hΔ_pos)) (by positivity)
    have h2 : (2 / (n : ℝ)) * (D / Δ) = 2 * R2d := by rw [← hD_div_nΔ]; ring
    linarith
  have hbi := isBidirectedOf_bidirectedDigraph Γ'
  have hgamma : gammaInfty (bidirectedDigraph Γ') μ (vertexCostCapacities _ μ μ.pos) ≤
      8388608 * R2d := by
    refine mixedBallSphere_antichain_gammaInfty_le_of_bounds hd2 hr hadj μ hμ_half μ.pos V'
      hp0 hp1 (fun _ _ _ => le_refl _) ?_ ?_ ?_ ?_
    · -- hB0
      intro v
      have h1 : 2 / (n : ℝ) ≤ 2 * R2d := by
        linarith [hinv_n_le_R2d, show 2 / (n : ℝ) = 2 * (1 / (n : ℝ)) by ring]
      linarith [hμ v]
    · -- hB1
      linarith
    · -- hB2
      intro v hv _
      have hnb_card : (V'.filter (fun u => u = v ∨ Γ'.Adj u v)).card ≤ deg Γ' v + 1 := by
        have hsub : V'.filter (fun u => u = v ∨ Γ'.Adj u v) ⊆
            insert v (Finset.univ.filter (fun u => Γ'.Adj v u)) := by
          intro u hu
          rcases (Finset.mem_filter.mp hu).2 with rfl | huv
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hnb_le : ∑ u ∈ V'.filter (fun u => u = v ∨ Γ'.Adj u v), μ u ≤ 2 * R2d := by
        have h1 : ∑ u ∈ V'.filter (fun u => u = v ∨ Γ'.Adj u v), μ u ≤
            ((V'.filter (fun u => u = v ∨ Γ'.Adj u v)).card : ℝ) * (2 / (n : ℝ)) := by
          calc _ ≤ ∑ _u ∈ V'.filter (fun u => u = v ∨ Γ'.Adj u v), (2 / (n : ℝ)) :=
                Finset.sum_le_sum fun u _ => hμ u
            _ = _ := by simp
        have hcard_le : ((V'.filter (fun u => u = v ∨ Γ'.Adj u v)).card : ℝ) ≤ Δ :=
          (by exact_mod_cast hnb_card : _ ≤ (deg Γ' v : ℝ) + 1).trans (Finset.mem_filter.mp hv).2
        have h2 := mul_le_mul_of_nonneg_right hcard_le (by positivity : 0 ≤ 2 / (n : ℝ))
        have h3 : Δ * (2 / (n : ℝ)) = 2 * (Δ / (n : ℝ)) := by ring
        linarith [hΔ_div_n]
      change 12 * ((∑ u ∈ V'ᶜ, μ u) + ∑ u ∈ V'.filter (fun u => u = v ∨ Γ'.Adj u v), μ u) ≤ _
      linarith
    · -- hB3
      intro ρL qOpen hρL hqOpen hball_pack hsph_pack
      have hC_le : (48 * (16 : ℝ) ^ d) ^ ((2 : ℝ) / d) ≤ 2048 := rpow_48_16_d4_le hd4
      have hscale : (2 / (n : ℝ)) * (D ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (4 : ℝ) / d)) =
          2 * R2d := by
        dsimp only [R2d, ratio]
        rw [Real.div_rpow (le_of_lt hD_pos) (sq_nonneg (n : ℝ)),
          ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (le_of_lt hn_pos), Nat.cast_ofNat,
          show (2 : ℝ) * ((2 : ℝ) / d) = (4 : ℝ) / d by ring]
        have hn_pow : (n : ℝ) ^ (1 - (4 : ℝ) / d) / (n : ℝ) = ((n : ℝ) ^ ((4 : ℝ) / d))⁻¹ := by
          rw [← Real.rpow_neg (le_of_lt hn_pos), div_eq_mul_inv, ← Real.rpow_neg_one,
            ← Real.rpow_add hn_pos]; congr 1; ring
        have h1 : (2 / (n : ℝ)) * (D ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (4 : ℝ) / d)) =
            2 * (D ^ ((2 : ℝ) / d) * ((n : ℝ) ^ (1 - (4 : ℝ) / d) / (n : ℝ))) := by ring
        rw [h1, hn_pow, ← div_eq_mul_inv]
      have hsum_degV' : ∀ S : Finset (Fin k), ∑ i ∈ S, degV' i ≤ D := fun S =>
        (Finset.sum_le_sum fun i _ => hdegV'_le i).trans <|
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => by positivity)).trans hsum_deg'_le
      have hcard_le_n : ∀ S : Finset (Fin k), (S.card : ℝ) ≤ (n : ℝ) := fun S => by
        have h1 : S.card ≤ k := (Finset.card_le_univ S).trans_eq (Finset.card_fin k)
        exact_mod_cast h1.trans hk_le_n
      have hTball : ∑ u ∈ V'.filter (fun u => isBall u = true), μ u * (ρL u) ^ 2 ≤ 4096 * R2d := by
        have h1 : ∑ u ∈ V'.filter (fun u => isBall u = true), μ u * (ρL u) ^ 2 ≤
            (2 / (n : ℝ)) * ∑ u ∈ V'.filter (fun u => isBall u = true), 1 * (ρL u) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u _ => ?_
          rw [one_mul]; exact mul_le_mul_of_nonneg_right (hμ u) (sq_nonneg _)
        have hpack' : ∑ i ∈ V'.filter (fun i => isBall i = true),
            (1 / degV' i) * (1 : ℝ) * (ρL i) ^ d ≤ 48 * (16 : ℝ) ^ d := by
          simp_rw [mul_one]
          have hle : 16 * (16 : ℝ) ^ d ≤ 48 * (16 : ℝ) ^ d := by
            linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) d]
          exact hball_pack.trans hle
        have h2 := holder_threeTerm_d4 hd4 (V'.filter (fun u => isBall u = true))
          (by positivity) hD_pos hn_pos (hcard_le_n _)
          (fun i _ => hdegV'_pos i) (fun _ _ => ⟨zero_le_one, le_refl 1⟩)
          (fun i _ => (hρL i).1) hpack' (hsum_degV' _)
        calc _ ≤ (2 / (n : ℝ)) * ((48 * (16 : ℝ) ^ d) ^ ((2 : ℝ) / d) *
                D ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (4 : ℝ) / d)) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          _ = (48 * (16 : ℝ) ^ d) ^ ((2 : ℝ) / d) * (2 * R2d) := by rw [← hscale]; ring
          _ ≤ 2048 * (2 * R2d) := mul_le_mul_of_nonneg_right hC_le (by positivity)
          _ = 4096 * R2d := by ring
      have hSph_sum : ∑ u ∈ V'.filter (fun u => isBall u = false), qOpen u * (ρL u) ^ 2 ≤
          (48 * (16 : ℝ) ^ d) ^ ((2 : ℝ) / d) * D ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (4 : ℝ) / d) :=
        holder_threeTerm_d4 hd4 (V'.filter (fun u => isBall u = false))
          (by positivity) hD_pos hn_pos (hcard_le_n _)
          (fun i _ => hdegV'_pos i) (fun i _ => hqOpen i) (fun i _ => (hρL i).1)
          hsph_pack (hsum_degV' _)
      have hSph_scaled : (2 / (n : ℝ)) *
          ∑ u ∈ V'.filter (fun u => isBall u = false), qOpen u * (ρL u) ^ 2 ≤ 4096 * R2d := by
        calc _ ≤ (2 / (n : ℝ)) * ((48 * (16 : ℝ) ^ d) ^ ((2 : ℝ) / d) *
                D ^ ((2 : ℝ) / d) * (n : ℝ) ^ (1 - (4 : ℝ) / d)) :=
              mul_le_mul_of_nonneg_left hSph_sum (by positivity)
          _ = (48 * (16 : ℝ) ^ d) ^ ((2 : ℝ) / d) * (2 * R2d) := by rw [← hscale]; ring
          _ ≤ 2048 * (2 * R2d) := mul_le_mul_of_nonneg_right hC_le (by positivity)
          _ = 4096 * R2d := by ring
      have hTsph1 : ∑ u ∈ V'.filter (fun u => isBall u = false), μ u * qOpen u * (ρL u) ^ 2 ≤
          4096 * R2d := by
        have h1 : ∑ u ∈ V'.filter (fun u => isBall u = false), μ u * qOpen u * (ρL u) ^ 2 ≤
            (2 / (n : ℝ)) * ∑ u ∈ V'.filter (fun u => isBall u = false), qOpen u * (ρL u) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u _ => ?_
          have hnn : 0 ≤ qOpen u * (ρL u) ^ 2 := mul_nonneg (hqOpen u).1 (sq_nonneg _)
          have := mul_le_mul_of_nonneg_right (hμ u) hnn; linarith
        exact h1.trans hSph_scaled
      have hTsph2 : ∑ v ∈ V'.filter (fun v => isBall v = false),
          (prob v * qOpen v) * (∑ u ∈ V'.filter (fun u => u = v ∨ Γ'.Adj u v), μ u) * (ρL v) ^ 2 ≤
          4096 * R2d := by
        have hnb_le : ∀ v : Fin k,
            ∑ u ∈ V'.filter (fun u => u = v ∨ Γ'.Adj u v), μ u ≤ (2 / (n : ℝ)) * degV' v := by
          intro v
          have hsub : V'.filter (fun u => u = v ∨ Γ'.Adj u v) ⊆
              insert v (V'.filter (fun u => Γ'.Adj v u)) := by
            intro u hu
            have ⟨huV', hcond⟩ := Finset.mem_filter.mp hu
            rcases hcond with rfl | huv
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨huV', huv.symm⟩)
          have hcard : ((V'.filter (fun u => u = v ∨ Γ'.Adj u v)).card : ℝ) ≤ degV' v := by
            dsimp only [degV']
            exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          calc _ ≤ ∑ _u ∈ V'.filter (fun u => u = v ∨ Γ'.Adj u v), (2 / (n : ℝ)) :=
                Finset.sum_le_sum fun u _ => hμ u
            _ = ((V'.filter (fun u => u = v ∨ Γ'.Adj u v)).card : ℝ) * (2 / (n : ℝ)) := by simp
            _ ≤ degV' v * (2 / (n : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = (2 / (n : ℝ)) * degV' v := by ring
        have h1 : ∑ v ∈ V'.filter (fun v => isBall v = false),
            (prob v * qOpen v) * (∑ u ∈ V'.filter (fun u => u = v ∨ Γ'.Adj u v), μ u) * (ρL v) ^ 2 ≤
            (2 / (n : ℝ)) * ∑ v ∈ V'.filter (fun v => isBall v = false), qOpen v * (ρL v) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v _ => ?_
          have hnn : 0 ≤ (prob v * qOpen v) * (ρL v) ^ 2 :=
            mul_nonneg (mul_nonneg (hp0 v) (hqOpen v).1) (sq_nonneg _)
          have hstep : (prob v * qOpen v) *
              (∑ u ∈ V'.filter (fun u => u = v ∨ Γ'.Adj u v), μ u) * (ρL v) ^ 2 ≤
              (prob v * qOpen v) * ((2 / (n : ℝ)) * degV' v) * (ρL v) ^ 2 := by
            have := mul_le_mul_of_nonneg_left (hnb_le v) hnn; linarith
          have hcancel : (prob v * qOpen v) * ((2 / (n : ℝ)) * degV' v) * (ρL v) ^ 2 =
              (2 / (n : ℝ)) * (qOpen v * (ρL v) ^ 2) := by
            dsimp only [prob]; field_simp [ne_of_gt (hdegV'_pos v)]
          linarith
        exact h1.trans hSph_scaled
      change 18 * (4 * (∑ u ∈ V'ᶜ, μ u) +
        16 * (∑ u ∈ V'.filter (fun u => isBall u = true), μ u * (ρL u) ^ 2) +
        16 * (∑ u ∈ V'.filter (fun u => isBall u = false), μ u * qOpen u * (ρL u) ^ 2) +
        64 * (∑ v ∈ V'.filter (fun v => isBall v = false),
          (prob v * qOpen v) * (∑ u ∈ V'.filter (fun u => u = v ∨ Γ'.Adj u v), μ u) * (ρL v) ^ 2)) ≤ _
      linarith
  have hcap_eq : vertexCostCapacities (bidirectedDigraph Γ') μ μ.pos =
      vertexCapacities (bidirectedDigraph Γ') μ := by
    simp [vertexCostCapacities, vertexCapacities]
  rw [hcap_eq, gammaInfty_eq_two_lambda2Star hbi μ] at hgamma
  linarith

/-- **Unconditional `d = 3` degree-weighted balanced `γ_{5/3}` bound (ZERO nesting height `L`!)**:
for EVERY 3D mixed ball–sphere graph `Γ` on `Fin n` (`4 ≤ n`), bidirected realization `G`,
uniform `π`, and ANY exponent `p₀ ∈ [2/3, 1]` (in particular `p₀ = 1` for Branch 2 and
`p₀ = 2/3` for Branch 3 of `tUnifiedVertexCut`!),
`γ_{5/3}(G, π, (deg + 1)^{-p₀}) ≤ 33554432 · (∑ v, (deg_Γ(v) + 1))^{1 / (2 + p₀)}`! -/
theorem mixedBallSphere_unconditional_gamma3_degPow_le {n m : ℕ} (hn : 4 ≤ n)
    {G : Digraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (hmix : IsMixedBallSphereGraph 3 Γ)
    {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ))
    {p0 : ℝ} (hp0_lo : 2 / 3 ≤ p0) (hp0_hi : p0 ≤ 1) :
    let w : Fin n → ℝ := fun v => ((deg Γ v : ℝ) + 1) ^ (-p0)
    have hw : ∀ v : Fin n, 0 < w v := fun v => Real.rpow_pos_of_pos (by positivity) _
    gammaKappa G π (vertexCostCapacities G w hw) (5 / 3) ≤
      33554432 * (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ (1 / (2 + p0)) := by
  classical
  intro w hw
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set D : ℝ := ∑ v : Fin n, ((deg Γ v : ℝ) + 1)
  have hD_ge_n : (n : ℝ) ≤ D := by
    calc (n : ℝ) = ∑ _v : Fin n, (1 : ℝ) := by simp
      _ ≤ D := Finset.sum_le_sum fun v _ => by linarith [Nat.cast_nonneg (α := ℝ) (deg Γ v)]
  have hD_ge1 : 1 ≤ D := (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n).trans hD_ge_n
  have hD_pos : 0 < D := by linarith
  have hpi_half : ∀ v : Fin n, π v ≤ 1 / 2 := fun v => by
    rw [hπ v]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
  set E3 : ℝ := D ^ (1 / (2 + p0))
  have hE3_ge1 : 1 ≤ E3 := Real.one_le_rpow hD_ge1 (by positivity)
  have hE3_pos : 0 < E3 := by linarith
  set lam : ℝ := 16777216 * E3
  have hlam_nn : 0 ≤ lam := by positivity
  have hhered : ∀ (k : ℕ) (ι : Fin k ↪ Fin n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * π (ι i)) →
      gammaInfty (bidirectedDigraph (Γ.comap ι)) μ
        (vertexCostCapacities _
          (fun i => w (ι i) * μ i / π (ι i))
          (fun i => div_pos (mul_pos (hw (ι i)) (μ.pos i)) (π.pos (ι i)))) ≤ lam := by
    intro k ι μ hμ
    have hk_le_n : k ≤ n := by
      have := Fintype.card_le_of_injective ι ι.injective; simpa using this
    have hμ_half : ∀ i : Fin k, μ i ≤ 1 / 2 := fun i => by
      have h1 := hμ i; rw [hπ (ι i)] at h1
      have h2 : 2 * (1 / (n : ℝ)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact h1.trans h2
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
    have hw_sub_le : ∀ i : Fin k, w_sub i ≤ 2 * ((deg Γ (ι i) : ℝ) + 1) ^ (-p0) := fun i => by
      dsimp only [w_sub, w]
      have h1 : μ i / π (ι i) ≤ 2 := (div_le_iff₀ (π.pos (ι i))).mpr (hμ i)
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (hw (ι i)))
      dsimp only [w] at h2
      linarith [show ((deg Γ (ι i) : ℝ) + 1) ^ (-p0) * μ i / π (ι i) =
        ((deg Γ (ι i) : ℝ) + 1) ^ (-p0) * (μ i / π (ι i)) by ring]
    have hw_sub_le2 : ∀ i : Fin k, w_sub i ≤ 2 := fun i => by
      refine (hw_sub_le i).trans ?_
      have hle1 : ((deg Γ (ι i) : ℝ) + 1) ^ (-p0) ≤ 1 := by
        rw [Real.rpow_neg (by positivity)]
        exact inv_le_one_of_one_le₀
          (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (deg Γ (ι i))]) (by linarith))
      linarith
    have hsum_deg_le : ∑ i : Fin k, ((deg Γ (ι i) : ℝ) + 1) ≤ D := by
      rw [← Finset.sum_image (f := fun v => ((deg Γ v : ℝ) + 1)) (fun a _ b _ h => ι.injective h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    set Δ : ℝ := E3
    let V' : Finset (Fin k) := Finset.univ.filter (fun i => ((deg Γ (ι i) : ℝ) + 1) ≤ Δ)
    let degV' : Fin k → ℝ := fun i => ((V'.filter (fun j => Γ'.Adj i j)).card : ℝ) + 1
    have hdegV'_pos : ∀ i, 0 < degV' i := fun i => by dsimp only [degV']; positivity
    have hdegV'_ge1 : ∀ i, 1 ≤ degV' i := fun i => by
      dsimp only [degV']; linarith [Nat.cast_nonneg (α := ℝ) (V'.filter (fun j => Γ'.Adj i j)).card]
    have hdegV'_le : ∀ i, degV' i ≤ (deg Γ (ι i) : ℝ) + 1 := fun i => by
      dsimp only [degV']
      have h1 : (V'.filter (fun j => Γ'.Adj i j)).card ≤ deg Γ' i := by
        unfold deg
        exact Finset.card_le_card fun j hj =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      exact_mod_cast Nat.add_le_add_right (h1.trans (hdeg_le i)) 1
    let prob : Fin k → ℝ := fun i => (degV' i) ^ (-(1 + p0))
    have hp0 : ∀ i, 0 ≤ prob i := fun i => Real.rpow_nonneg (le_of_lt (hdegV'_pos i)) _
    have hp1 : ∀ i, prob i ≤ 1 := fun i => by
      dsimp only [prob]; rw [Real.rpow_neg (le_of_lt (hdegV'_pos i))]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (hdegV'_ge1 i) (by linarith))
    have hp_deg : ∀ v ∈ V', isBall v = false → prob v ≤ 1 / degV' v := fun v _ _ => by
      dsimp only [prob]; rw [one_div, ← Real.rpow_neg_one (degV' v)]
      exact Real.rpow_le_rpow_of_exponent_le (hdegV'_ge1 v) (by linarith)
    have hVhi_le : ∑ u ∈ V'ᶜ, w_sub u ≤ 2 * E3 := by
      have hpow_eq : D / Δ ^ (1 + p0) = E3 := by
        dsimp only [Δ, E3]
        rw [← Real.rpow_mul (le_of_lt hD_pos), div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hD_pos)]
        conv_lhs => lhs; rw [← Real.rpow_one D]
        rw [← Real.rpow_add hD_pos]; congr 1
        field_simp [show (2 : ℝ) + p0 ≠ 0 by linarith]; ring
      calc ∑ u ∈ V'ᶜ, w_sub u
          ≤ ∑ u ∈ V'ᶜ, 2 * (((deg Γ (ι u) : ℝ) + 1) / Δ ^ (1 + p0)) := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hgt : Δ < (deg Γ (ι u) : ℝ) + 1 := by
              have hnot := Finset.mem_compl.mp hu
              simp only [V', Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
              exact hnot
            have h1 : Δ ^ (1 + p0) ≤ ((deg Γ (ι u) : ℝ) + 1) ^ (1 + p0) :=
              Real.rpow_le_rpow (le_of_lt hE3_pos) (le_of_lt hgt) (by linarith)
            have h2 : ((deg Γ (ι u) : ℝ) + 1) ^ (-p0) =
                ((deg Γ (ι u) : ℝ) + 1) / ((deg Γ (ι u) : ℝ) + 1) ^ (1 + p0) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
              conv_rhs => lhs; rw [← Real.rpow_one ((deg Γ (ι u) : ℝ) + 1)]
              rw [← Real.rpow_add (by positivity)]; congr 1; ring
            have h3 : ((deg Γ (ι u) : ℝ) + 1) ^ (-p0) ≤
                ((deg Γ (ι u) : ℝ) + 1) / Δ ^ (1 + p0) := by
              rw [h2]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1
            exact (hw_sub_le u).trans (by linarith)
        _ = 2 * ((∑ u ∈ V'ᶜ, ((deg Γ (ι u) : ℝ) + 1)) / Δ ^ (1 + p0)) := by
            rw [← Finset.mul_sum, ← Finset.sum_div]
        _ ≤ 2 * (D / Δ ^ (1 + p0)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ => by positivity)).trans hsum_deg_le) (by positivity)) (by norm_num)
        _ = 2 * E3 := by rw [hpow_eq]
    refine mixedBallSphere_antichain_gammaInfty_le_of_bounds (by omega : 2 ≤ 3) hr hadj μ hμ_half
      hw_sub V' hp0 hp1 hp_deg ?_ ?_ ?_ ?_
    · intro v; dsimp only [lam]; linarith [hw_sub_le2 v, hE3_ge1]
    · dsimp only [lam]; linarith
    · intro v hv _
      have hnb_card : (V'.filter (fun u => u = v ∨ Γ'.Adj u v)).card ≤ deg Γ (ι v) + 1 := by
        have hsub : V'.filter (fun u => u = v ∨ Γ'.Adj u v) ⊆
            insert v (Finset.univ.filter (fun u => Γ'.Adj v u)) := by
          intro u hu
          rcases (Finset.mem_filter.mp hu).2 with rfl | huv
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm⟩)
        exact ((Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)).trans
          (Nat.add_le_add_right (hdeg_le v) 1)
      have hnb_le : ∑ u ∈ V'.filter (fun u => u = v ∨ Γ'.Adj u v), w_sub u ≤ 2 * E3 := by
        have h1 : ∑ u ∈ V'.filter (fun u => u = v ∨ Γ'.Adj u v), w_sub u ≤
            ((V'.filter (fun u => u = v ∨ Γ'.Adj u v)).card : ℝ) * 2 := by
          calc _ ≤ ∑ _u ∈ V'.filter (fun u => u = v ∨ Γ'.Adj u v), (2 : ℝ) :=
                Finset.sum_le_sum fun u _ => hw_sub_le2 u
            _ = _ := by simp
        have hcard_le : ((V'.filter (fun u => u = v ∨ Γ'.Adj u v)).card : ℝ) ≤ E3 :=
          (by exact_mod_cast hnb_card : _ ≤ (deg Γ (ι v) : ℝ) + 1).trans (Finset.mem_filter.mp hv).2
        linarith
      change 12 * ((∑ u ∈ V'ᶜ, w_sub u) + ∑ u ∈ V'.filter (fun u => u = v ∨ Γ'.Adj u v), w_sub u) ≤ lam
      dsimp only [lam]; linarith
    · intro ρL qOpen hρL hqOpen hball_pack hsph_pack
      have hC3 : (48 * (16 : ℝ) ^ 3) ^ ((2 : ℝ) / 3) ≤ 4096 := rpow_48_16_d3_le
      set C3 : ℝ := 48 * (16 : ℝ) ^ 3
      have hC3_pos : 0 < C3 := by positivity
      -- Ball term via `holder_twoTerm_d3` at `p0 = 0`? Even cleaner: at `p0' = 2/3` with `a = degV'`!
      -- Wait: at `p0' = 2/3`, `-(1 + 2/3)` is `-5/3`, whereas `ball_pack` has `degV'⁻¹` (`p0' = 0`!).
      -- Directly: `∑ (degV' u)^{-2/3} ρL u² ≤ C3^{2/3} * n^{1/3}` via `a = (degV' u)^{2/3}` at `p0 = 1/2`?
      -- Even simpler: `holder_twoTerm_d3` with `p0' := 2/3` on `a u := (degV' u)^(3/5)`? No, just 15 lines directly!
      have hTball : ∑ u ∈ V'.filter (fun u => isBall u = true), w_sub u * (ρL u) ^ 2 ≤ 8192 * E3 := by
        have hball3 : ∑ u ∈ V'.filter (fun u => isBall u = true),
            (degV' u) ^ (-(2 : ℝ) / 3) * (ρL u) ^ 2 ≤
            C3 ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
          set Kb : ℝ := C3 ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)
          have hKb_pos : 0 < Kb := by positivity
          have hpt : ∀ u ∈ V'.filter (fun u => isBall u = true),
              (degV' u) ^ (-(2 : ℝ) / 3) * (ρL u) ^ 2 / Kb ≤
                (2 / 3) * ((1 / degV' u) * (ρL u) ^ 3 / C3) + (1 / 3) * (1 / (n : ℝ)) := by
            intro u _
            have ha_nn : 0 ≤ (1 / degV' u) * (ρL u) ^ 3 / C3 := by
              have := (hρL u).1; have := hdegV'_pos u; positivity
            have ham := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 2 / 3)
              (by norm_num : (0 : ℝ) ≤ 1 / 3) ha_nn (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)) (by norm_num)
            have hlhs : ((1 / degV' u) * (ρL u) ^ 3 / C3) ^ ((2 : ℝ) / 3) *
                (1 / (n : ℝ)) ^ ((1 : ℝ) / 3) = (degV' u) ^ (-(2 : ℝ) / 3) * (ρL u) ^ 2 / Kb := by
              rw [Real.div_rpow (mul_nonneg (le_of_lt (one_div_pos.mpr (hdegV'_pos u)))
                    (pow_nonneg (le_of_lt (hρL u).1) 3)) (le_of_lt hC3_pos),
                Real.mul_rpow (le_of_lt (one_div_pos.mpr (hdegV'_pos u)))
                  (pow_nonneg (le_of_lt (hρL u).1) 3),
                one_div, Real.inv_rpow (le_of_lt (hdegV'_pos u)),
                ← Real.rpow_neg (le_of_lt (hdegV'_pos u)),
                show -((2 : ℝ) / 3) = -(2 : ℝ) / 3 by ring,
                ← Real.rpow_natCast (ρL u) 3, ← Real.rpow_mul (le_of_lt (hρL u).1), Nat.cast_ofNat,
                show (3 : ℝ) * ((2 : ℝ) / 3) = 2 by norm_num, Real.rpow_two,
                one_div, Real.inv_rpow (le_of_lt hn_pos)]
              dsimp only [Kb]
              field_simp [ne_of_gt (Real.rpow_pos_of_pos hC3_pos _),
                ne_of_gt (Real.rpow_pos_of_pos hn_pos _)]
            rwa [← hlhs]
          have hdiv : (∑ u ∈ V'.filter (fun u => isBall u = true),
              (degV' u) ^ (-(2 : ℝ) / 3) * (ρL u) ^ 2) / Kb ≤ 1 := by
            calc _ = ∑ u ∈ V'.filter (fun u => isBall u = true),
                  (degV' u) ^ (-(2 : ℝ) / 3) * (ρL u) ^ 2 / Kb := Finset.sum_div _ _ _
              _ ≤ ∑ u ∈ V'.filter (fun u => isBall u = true),
                  ((2 / 3) * ((1 / degV' u) * (ρL u) ^ 3 / C3) + (1 / 3) * (1 / (n : ℝ))) :=
                  Finset.sum_le_sum hpt
              _ = (2 / 3) * ((∑ u ∈ V'.filter (fun u => isBall u = true),
                    (1 / degV' u) * (ρL u) ^ 3) / C3) +
                  (1 / 3) * (((V'.filter (fun u => isBall u = true)).card : ℝ) / (n : ℝ)) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const,
                    nsmul_eq_mul]; ring
              _ ≤ (2 / 3) * 1 + (1 / 3) * 1 := by
                  have h1 : (∑ u ∈ V'.filter (fun u => isBall u = true),
                      (1 / degV' u) * (ρL u) ^ 3) / C3 ≤ 1 :=
                    (div_le_one hC3_pos).mpr (hball_pack.trans (by dsimp only [C3]; norm_num))
                  have h2 : ((V'.filter (fun u => isBall u = true)).card : ℝ) / (n : ℝ) ≤ 1 :=
                    (div_le_one hn_pos).mpr (by
                      have : (V'.filter (fun u => isBall u = true)).card ≤ k :=
                        (Finset.card_le_univ _).trans_eq (Finset.card_fin k)
                      exact_mod_cast this.trans hk_le_n)
                  linarith
              _ = 1 := by norm_num
          exact (div_le_one hKb_pos).mp hdiv
        have hn13_le : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ E3 := by
          calc (n : ℝ) ^ ((1 : ℝ) / 3) ≤ D ^ ((1 : ℝ) / 3) :=
                Real.rpow_le_rpow (le_of_lt hn_pos) hD_ge_n (by norm_num)
            _ ≤ D ^ (1 / (2 + p0)) := Real.rpow_le_rpow_of_exponent_le hD_ge1
                (one_div_le_one_div_of_le (by linarith) (by linarith))
        have hmono : ∑ u ∈ V'.filter (fun u => isBall u = true), w_sub u * (ρL u) ^ 2 ≤
            2 * ∑ u ∈ V'.filter (fun u => isBall u = true),
              (degV' u) ^ (-(2 : ℝ) / 3) * (ρL u) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u _ => ?_
          have h1 : ((deg Γ (ι u) : ℝ) + 1) ^ (-p0) ≤ (degV' u) ^ (-(2 : ℝ) / 3) :=
            (Real.rpow_le_rpow_of_nonpos (hdegV'_pos u) (hdegV'_le u) (by linarith)).trans
              (Real.rpow_le_rpow_of_exponent_le (hdegV'_ge1 u) (by linarith))
          have h2 : w_sub u ≤ 2 * (degV' u) ^ (-(2 : ℝ) / 3) := (hw_sub_le u).trans (by linarith)
          linarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (ρL u))]
        calc _ ≤ 2 * (C3 ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) :=
              hmono.trans (mul_le_mul_of_nonneg_left hball3 (by norm_num))
          _ ≤ 2 * (4096 * E3) := mul_le_mul_of_nonneg_left
              (mul_le_mul hC3 hn13_le (by positivity) (by norm_num)) (by norm_num)
          _ = 8192 * E3 := by ring
      -- Sphere core via `holder_twoTerm_d3`!
      set Mdeg : ℝ := Δ ^ (1 - p0) * D
      have hMdeg_pos : 0 < Mdeg := by positivity
      have hMdeg_pow : Mdeg ^ ((1 : ℝ) / 3) = E3 := by
        dsimp only [Mdeg, Δ, E3]
        rw [← Real.rpow_mul (le_of_lt hD_pos)]
        conv_lhs => arg 1; arg 2; rw [← Real.rpow_one D]
        rw [← Real.rpow_add hD_pos, ← Real.rpow_mul (le_of_lt hD_pos)]
        congr 1; field_simp [show (2 : ℝ) + p0 ≠ 0 by linarith]; ring
      have hsum_deg_pow : ∑ v ∈ V'.filter (fun v => isBall v = false),
          (degV' v) ^ (2 - p0) ≤ Mdeg := by
        calc _ ≤ ∑ v ∈ V'.filter (fun v => isBall v = false),
              Δ ^ (1 - p0) * ((deg Γ (ι v) : ℝ) + 1) := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hvV' : (deg Γ (ι v) : ℝ) + 1 ≤ Δ :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
              have hsplit : (degV' v) ^ (2 - p0) = (degV' v) ^ (1 - p0) * degV' v := by
                conv_rhs => rhs; rw [← Real.rpow_one (degV' v)]
                rw [← Real.rpow_add (hdegV'_pos v)]; congr 1; ring
              rw [hsplit]
              exact mul_le_mul (Real.rpow_le_rpow (le_of_lt (hdegV'_pos v))
                ((hdegV'_le v).trans hvV') (by linarith)) (hdegV'_le v) (le_of_lt (hdegV'_pos v))
                (by positivity)
          _ = Δ ^ (1 - p0) * ∑ v ∈ V'.filter (fun v => isBall v = false),
              ((deg Γ (ι v) : ℝ) + 1) := (Finset.mul_sum _ _ _).symm
          _ ≤ Mdeg := mul_le_mul_of_nonneg_left
              ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ => by positivity)).trans hsum_deg_le) (by positivity)
      have hSphCore : ∑ v ∈ V'.filter (fun v => isBall v = false),
          (degV' v) ^ (-p0) * qOpen v * (ρL v) ^ 2 ≤ 4096 * E3 := by
        have h1 := holder_twoTerm_d3 (V'.filter (fun v => isBall v = false))
          hC3_pos hMdeg_pos (fun v _ => hdegV'_pos v) (fun v _ => hqOpen v)
          (fun v _ => (hρL v).1) hsph_pack hsum_deg_pow
        rw [hMdeg_pow] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hC3 (le_of_lt hE3_pos))
      have hTsph1 : ∑ u ∈ V'.filter (fun u => isBall u = false), w_sub u * qOpen u * (ρL u) ^ 2 ≤
          8192 * E3 := by
        have h1 : ∑ u ∈ V'.filter (fun u => isBall u = false), w_sub u * qOpen u * (ρL u) ^ 2 ≤
            2 * ∑ u ∈ V'.filter (fun u => isBall u = false),
              (degV' u) ^ (-p0) * qOpen u * (ρL u) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u _ => ?_
          have hle : w_sub u ≤ 2 * (degV' u) ^ (-p0) :=
            (hw_sub_le u).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (hdegV'_pos u) (hdegV'_le u) (by linarith)) (by norm_num))
          have hnn : 0 ≤ qOpen u * (ρL u) ^ 2 := mul_nonneg (hqOpen u).1 (sq_nonneg _)
          linarith [mul_le_mul_of_nonneg_right hle hnn]
        linarith
      have hTsph2 : ∑ v ∈ V'.filter (fun v => isBall v = false),
          (prob v * qOpen v) * (∑ u ∈ V'.filter (fun u => u = v ∨ Γ'.Adj u v), w_sub u) * (ρL v) ^ 2 ≤
          8192 * E3 := by
        have hnb_le : ∀ v : Fin k,
            ∑ u ∈ V'.filter (fun u => u = v ∨ Γ'.Adj u v), w_sub u ≤ 2 * degV' v := by
          intro v
          have hsub : V'.filter (fun u => u = v ∨ Γ'.Adj u v) ⊆
              insert v (V'.filter (fun u => Γ'.Adj v u)) := by
            intro u hu
            have ⟨huV', hcond⟩ := Finset.mem_filter.mp hu
            rcases hcond with rfl | huv
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨huV', huv.symm⟩)
          have hcard : ((V'.filter (fun u => u = v ∨ Γ'.Adj u v)).card : ℝ) ≤ degV' v := by
            dsimp only [degV']
            exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          calc _ ≤ ∑ _u ∈ V'.filter (fun u => u = v ∨ Γ'.Adj u v), (2 : ℝ) :=
                Finset.sum_le_sum fun u _ => hw_sub_le2 u
            _ = ((V'.filter (fun u => u = v ∨ Γ'.Adj u v)).card : ℝ) * 2 := by simp
            _ ≤ 2 * degV' v := by linarith
        have h1 : ∑ v ∈ V'.filter (fun v => isBall v = false),
            (prob v * qOpen v) * (∑ u ∈ V'.filter (fun u => u = v ∨ Γ'.Adj u v), w_sub u) * (ρL v) ^ 2 ≤
            2 * ∑ v ∈ V'.filter (fun v => isBall v = false),
              (degV' v) ^ (-p0) * qOpen v * (ρL v) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v _ => ?_
          have hnn : 0 ≤ (prob v * qOpen v) * (ρL v) ^ 2 :=
            mul_nonneg (mul_nonneg (hp0 v) (hqOpen v).1) (sq_nonneg _)
          have hstep : (prob v * qOpen v) *
              (∑ u ∈ V'.filter (fun u => u = v ∨ Γ'.Adj u v), w_sub u) * (ρL v) ^ 2 ≤
              (prob v * qOpen v) * (2 * degV' v) * (ρL v) ^ 2 := by
            have := mul_le_mul_of_nonneg_left (hnb_le v) hnn; linarith
          have hdeg_comb : prob v * degV' v = (degV' v) ^ (-p0) := by
            dsimp only [prob]; conv_lhs => rhs; rw [← Real.rpow_one (degV' v)]
            rw [← Real.rpow_add (hdegV'_pos v)]; congr 1; ring
          have hrew : (prob v * qOpen v) * (2 * degV' v) * (ρL v) ^ 2 =
              2 * ((degV' v) ^ (-p0) * qOpen v * (ρL v) ^ 2) := by rw [← hdeg_comb]; ring
          linarith
        linarith
      change 18 * (4 * (∑ u ∈ V'ᶜ, w_sub u) +
        16 * (∑ u ∈ V'.filter (fun u => isBall u = true), w_sub u * (ρL u) ^ 2) +
        16 * (∑ u ∈ V'.filter (fun u => isBall u = false), w_sub u * qOpen u * (ρL u) ^ 2) +
        64 * (∑ v ∈ V'.filter (fun v => isBall v = false),
          (prob v * qOpen v) * (∑ u ∈ V'.filter (fun u => u = v ∨ Γ'.Adj u v), w_sub u) * (ρL v) ^ 2)) ≤ lam
      dsimp only [lam]; linarith
  have hbal := gamma_balanced_le_two_of_hereditary_gammaInfty hbi π hpi_half hw hlam_nn hhered
  linarith [show 2 * lam = 33554432 * E3 by dsimp only [lam]; ring]

/-- Unconditional `d = 3` inverse-degree `γ_{5/3}` bound (ZERO `L`!):
`γ_{5/3}(G, π, (deg + 1)^{-1}) ≤ 33554432 · (2m + n)^{1/3}` (feeds Branch 2 of
`tUnifiedVertexCut` to give optimal `Õ((2m + n)^{2/3})` = `Õ(n^{2/3})` on sparse 3D mixed
ball–sphere graphs!). -/
theorem mixedBallSphere_unconditional_gamma3_invDeg_le {n m : ℕ} (hn : 4 ≤ n)
    {G : Digraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (hmix : IsMixedBallSphereGraph 3 Γ)
    {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) :
    let w : Fin n → ℝ := fun v => ((deg Γ v : ℝ) + 1)⁻¹
    have hw : ∀ v : Fin n, 0 < w v := fun v => inv_pos.mpr (by positivity)
    gammaKappa G π (vertexCostCapacities G w hw) (5 / 3) ≤
      33554432 * (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / 3) := by
  intro w hw
  have h := mixedBallSphere_unconditional_gamma3_degPow_le hn hbi hmix hπ
    (p0 := 1) (by norm_num) (le_refl 1)
  have hcap : vertexCostCapacities G w hw =
      vertexCostCapacities G (fun v => ((deg Γ v : ℝ) + 1) ^ (-(1 : ℝ)))
        (fun v => Real.rpow_pos_of_pos (by positivity) _) := by
    simp only [vertexCostCapacities, w]
    congr 1; funext v; congr 1; rw [Real.rpow_neg_one]
  rw [hcap]
  simpa only [show (1 : ℝ) / (2 + 1) = (1 : ℝ) / 3 by norm_num] using h

/-- Unconditional `d = 3` `(deg + 1)^{-2/3}` `γ_{5/3}` bound (ZERO `L`!):
`γ_{5/3}(G, π, (deg + 1)^{-2/3}) ≤ 33554432 · (2m + n)^{3/8}` (feeds Branch 3 of
`tUnifiedVertexCut`!). -/
theorem mixedBallSphere_unconditional_gamma3_twoThirds_le {n m : ℕ} (hn : 4 ≤ n)
    {G : Digraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (hmix : IsMixedBallSphereGraph 3 Γ)
    {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) :
    let w : Fin n → ℝ := fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / 3)
    have hw : ∀ v : Fin n, 0 < w v := fun v => Real.rpow_pos_of_pos (by positivity) _
    gammaKappa G π (vertexCostCapacities G w hw) (5 / 3) ≤
      33554432 * (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((3 : ℝ) / 8) := by
  intro w hw
  have h := mixedBallSphere_unconditional_gamma3_degPow_le hn hbi hmix hπ
    (p0 := 2 / 3) (le_refl _) (by norm_num)
  have hcap : vertexCostCapacities G w hw =
      vertexCostCapacities G (fun v => ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)))
        (fun v => Real.rpow_pos_of_pos (by positivity) _) := by
    simp only [vertexCostCapacities, w]
    congr 1; funext v; congr 1; congr 1; ring
  rw [hcap]
  simpa only [show (1 : ℝ) / (2 + (2 : ℝ) / 3) = (3 : ℝ) / 8 by norm_num] using h

/-- **Acceptance-level unconditional `d ≥ 4` mixed ball–sphere balanced vertex separator
(ZERO nesting height `L`, ZERO ply, ZERO `d`-dependence!)**:
for EVERY `4 ≤ d`, `4 ≤ n`, `IsMixedBallSphereGraph d Γ`, `tDirectedSpectralCut` outputs a
balanced cut with directed vertex expansion
`O(√(2 + ln(1 + 2 m / n)) · ((2 m + n) / n²)^{1/d} + δ)`! -/
theorem accepts_mixedBallSphere_unconditional_d4_separator (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    (hn4 : 4 ≤ x.1.n) {d : ℕ} (hd4 : 4 ≤ d)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hmix : IsMixedBallSphereGraph d Γ)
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
        4096 * cutExpansionConst *
          Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) *
          ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) +
          cutExpansionConst * x.1.δ := by
  let G := x.1.toDigraph
  let π := x.1.toMeasure x.2
  have hn2 : 2 ≤ x.1.n := by omega
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by exact_mod_cast (by omega : 0 < x.1.n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hpi_half : ∀ v : Fin x.1.n, π v ≤ 1 / 2 := fun v => by
    change (x.1.toMeasure x.2) v ≤ 1 / 2
    rw [hπ v]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn2)
  set D_ub : ℝ := 2 * m_undir + (x.1.n : ℝ)
  have hD_le : ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ≤ D_ub := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    dsimp only [D_ub]; linarith
  set lam : ℝ := 4194304 * (D_ub / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d)
  have hhered : ∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * π (ι i)) → lambda2Star (Γ.comap ι) μ ≤ lam := by
    intro k ι μ hμ
    have h1 := mixedBallSphere_unconditional_lambda2Star_sub_le hn4 hd4 hmix ι μ fun i => by
      have hi := hμ i; change μ i ≤ 2 * (x.1.toMeasure x.2) (ι i) at hi
      rw [hπ (ι i), mul_one_div] at hi; exact hi
    have hpow : ((∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d) ≤
        (D_ub / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d) :=
      Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (sq_nonneg _))
        (div_le_div_of_nonneg_right hD_le (sq_nonneg _)) (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
  obtain ⟨hbal, hexp⟩ := DirectedCutInput.accepts_undirected_of_hereditary_lambda2Star
    x y hacc hbi hc hpi_half hk hκ (by positivity) hhered
  have hXi_le : ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤
      2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ)) := by
    rw [shadowGraph_vertexCapacities_bidirected hbi π]
    have hedge' : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤
        2 * (m_undir / (x.1.n : ℝ)) * (x.1.n : ℝ) := by
      have heq : 2 * (m_undir / (x.1.n : ℝ)) * (x.1.n : ℝ) = 2 * m_undir := by
        field_simp [ne_of_gt hn_pos]
      linarith
    have h1 := ballEntropyProfile_uniform_le_two_add_log hn2 hπ Γ (by positivity) hedge'
    have harg : 1 + 2 * (m_undir / (x.1.n : ℝ)) = 1 + 2 * m_undir / (x.1.n : ℝ) := by ring
    rwa [harg] at h1
  set B : ℝ := 2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    have hnn : 0 ≤ 2 * m_undir / (x.1.n : ℝ) := by positivity
    have h1 : 0 ≤ Real.log (1 + 2 * m_undir / (x.1.n : ℝ)) := Real.log_nonneg (by linarith)
    linarith
  have hsqrt : Real.sqrt (lam * ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) ≤
      2048 * Real.sqrt B * (D_ub / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) := by
    have hprod : lam * ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤
        4194304 * B * (D_ub / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d) := by
      have h1 := mul_le_mul_of_nonneg_left hXi_le (by positivity : 0 ≤ lam)
      dsimp only [lam] at h1
      linarith
    have hR_sq : Real.sqrt ((D_ub / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d)) =
        (D_ub / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
    calc _ ≤ Real.sqrt (4194304 * B * (D_ub / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d)) :=
          Real.sqrt_le_sqrt hprod
      _ = Real.sqrt (4194304 * B) * Real.sqrt ((D_ub / (x.1.n : ℝ) ^ 2) ^ ((2 : ℝ) / d)) :=
          Real.sqrt_mul (by positivity) _
      _ = 2048 * Real.sqrt B * (D_ub / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4194304 = 2048 by
            rw [show (4194304 : ℝ) = 2048 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num),
            hR_sq]
  refine ⟨hbal, ?_⟩
  have hc_nn : 0 ≤ cutExpansionConst := by norm_num [cutExpansionConst]
  have hmul := mul_le_mul_of_nonneg_left hsqrt (by linarith : 0 ≤ 2 * cutExpansionConst)
  linarith

/-- **Word-RAM unconditional `d ≥ 4` mixed ball–sphere balanced vertex separator theorem
(ZERO `L`, ZERO ply, ZERO `d`-dependence!)**: direct `.mono` lift of `tDirectedSpectralCut`. -/
theorem tDirectedSpectralCut_mixedBallSphere_unconditional_d4_separator (a : ℕ)
    (h : TDirectedSpectralCut a) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      (4 ≤ x.1.n → ∀ {d : ℕ}, 4 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ → IsMixedBallSphereGraph d Γ →
        ∀ {m_undir : ℝ}, 0 ≤ m_undir →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
          (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
          x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
          x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              4096 * cutExpansionConst *
                Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) *
                ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) +
                cutExpansionConst * x.1.δ)) a :=
  h.mono fun x y hacc =>
    ⟨hacc, fun hn4 {_d} hd4 {_Γ} hbi hmix {_} hm_nn hedge hπ hc hk hκ =>
      accepts_mixedBallSphere_unconditional_d4_separator x y hacc hn4 hd4 hbi hmix
        hm_nn hedge hπ hc hk hκ⟩

end UnconditionalMixedSpectralBounds

end Formalgo.Algorithms.DirectedSpectralCuts.Math
