import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.Cut

set_option linter.all false

/-!
# Stereographic Projection, Conformal Möbius Centering, and Radial-Cone Cap Packing

Self-contained Euclidean and spherical geometry toolkit in `ℝ^d` and `S^d ⊂ ℝ^{d+1}`,
reusable across geometric graph classes (ball graphs, sphere graphs, mixed ball–sphere
graphs, and `k`-nearest-neighbor graphs) with explicit constants and zero hidden
dimension-dependent factors:

1. **Stereographic projection** (`stereoProj`): maps `ℝ^d` injectively into the unit sphere
   `S^d ⊂ ℝ^{d+1}`, satisfies the exact chordal distance identity, and sends every Euclidean
   open ball, closed ball, and sphere to a spherical cap / boundary on `S^d`
   (`stereoProj_mem_ball_iff`).
2. **Conformal Möbius involution** (`mobiusMap`): for any `‖x‖ < 1`, preserves `S^d`,
   satisfies `mobiusMap (-x) (mobiusMap x q) = q`, and maps spherical caps to spherical caps
   (`mobiusMap_cap_iff`).
3. **Douady–Earle Möbius centering** (`exists_mobius_centered`, `exists_mobius_centered_two`,
   `exists_mobius_approx_centered`): centers any finite weighted point configuration on `S^d`
   via the conformal log-potential `mobiusEnergy`.
4. **Radial-cone ball packing on `B^{d+1}(0, 1)`** (`radialCone_weighted_cap_bound`,
   `radialCone_weighted_cap_bound_full`): translates pointwise fractional ply on `S^d` into
   explicit weighted `d`-th-power radius sums by packing disjoint Euclidean balls inside
   radial tubes and canceling `volume (Metric.ball 0 1)` identically.
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

open scoped RealInnerProductSpace

/-! ## Euclidean Helpers -/

private theorem euclid_norm_sq {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    ‖v‖ ^ 2 = ∑ i : Fin k, (v.ofLp i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  simp [Real.norm_eq_abs, sq_abs]

private theorem euclid_inner_eq {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    ⟪u, v⟫ = ∑ i : Fin k, u.ofLp i * v.ofLp i := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm]

/-! ## Stereographic Projection -/

/-- Inverse stereographic projection `ℝ^d → S^d ⊂ ℝ^{d+1}`, sending `v` to
`(2 v / (‖v‖² + 1), (‖v‖² - 1) / (‖v‖² + 1))`. -/
noncomputable def stereoProj {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2
    (Fin.snoc (fun i : Fin d => (2 / (‖v‖ ^ 2 + 1)) * v.ofLp i)
      ((‖v‖ ^ 2 - 1) / (‖v‖ ^ 2 + 1)))

private theorem stereoProj_castSucc {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (stereoProj v).ofLp (Fin.castSucc i) = (2 / (‖v‖ ^ 2 + 1)) * v.ofLp i := by
  simp [stereoProj]

private theorem stereoProj_last {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (stereoProj v).ofLp (Fin.last d) = (‖v‖ ^ 2 - 1) / (‖v‖ ^ 2 + 1) := by
  simp [stereoProj]

/-- Every stereographic image lies on the unit sphere `S^d`. -/
theorem stereoProj_norm_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖stereoProj v‖ ^ 2 = 1 := by
  have hden : ‖v‖ ^ 2 + 1 ≠ 0 := by positivity
  rw [euclid_norm_sq, Fin.sum_univ_castSucc]
  simp_rw [stereoProj_castSucc, stereoProj_last]
  have hsum : ∑ i : Fin d, ((2 / (‖v‖ ^ 2 + 1)) * v.ofLp i) ^ 2 =
      (2 / (‖v‖ ^ 2 + 1)) ^ 2 * ‖v‖ ^ 2 := by
    rw [euclid_norm_sq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  field_simp [hden]
  ring

/-- Unit-norm property `‖stereoProj v‖ = 1`. -/
theorem stereoProj_norm_eq_one {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖stereoProj v‖ = 1 := by
  have hsq := stereoProj_norm_sq v
  have hnn : 0 ≤ ‖stereoProj v‖ := norm_nonneg _
  nlinarith

/-- Inner product of two stereographic images. -/
theorem stereoProj_inner {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪stereoProj u, stereoProj v⟫ =
      (4 * ⟪u, v⟫ + (‖u‖ ^ 2 - 1) * (‖v‖ ^ 2 - 1)) / ((‖u‖ ^ 2 + 1) * (‖v‖ ^ 2 + 1)) := by
  have hu : ‖u‖ ^ 2 + 1 ≠ 0 := by positivity
  have hv : ‖v‖ ^ 2 + 1 ≠ 0 := by positivity
  rw [euclid_inner_eq, Fin.sum_univ_castSucc]
  simp_rw [stereoProj_castSucc, stereoProj_last]
  have hsum : ∑ i : Fin d, ((2 / (‖u‖ ^ 2 + 1)) * u.ofLp i) * ((2 / (‖v‖ ^ 2 + 1)) * v.ofLp i) =
      (4 / ((‖u‖ ^ 2 + 1) * (‖v‖ ^ 2 + 1))) * ⟪u, v⟫ := by
    rw [euclid_inner_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hu, hv]
    ring
  rw [hsum]
  field_simp [hu, hv]

/-- Exact chordal squared-distance formula for stereographic projection. -/
theorem stereoProj_dist_sq {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ‖stereoProj u - stereoProj v‖ ^ 2 =
      4 * ‖u - v‖ ^ 2 / ((‖u‖ ^ 2 + 1) * (‖v‖ ^ 2 + 1)) := by
  have hu : ‖u‖ ^ 2 + 1 ≠ 0 := by positivity
  have hv : ‖v‖ ^ 2 + 1 ≠ 0 := by positivity
  rw [norm_sub_sq_real, stereoProj_norm_sq u, stereoProj_norm_sq v, stereoProj_inner,
    norm_sub_sq_real]
  field_simp [hu, hv]
  ring

/-- Stereographic projection is injective. -/
theorem stereoProj_injective {d : ℕ} : Function.Injective (@stereoProj d) := by
  intro u v h
  have h0 : ‖stereoProj u - stereoProj v‖ ^ 2 = 0 := by simp [h]
  rw [stereoProj_dist_sq] at h0
  have hden : 0 < (‖u‖ ^ 2 + 1) * (‖v‖ ^ 2 + 1) := by positivity
  have hnum : 4 * ‖u - v‖ ^ 2 = 0 := (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt hden)
  have hnorm : ‖u - v‖ = 0 := by nlinarith [norm_nonneg (u - v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

private theorem iff_of_sq_sub_eq_mul {a b c d f : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 < d) (hf : 0 < f)
    (heq : c ^ 2 - d ^ 2 = f * (a ^ 2 - b ^ 2)) :
    (a < b ↔ c < d) ∧ (a ≤ b ↔ c ≤ d) ∧ (a = b ↔ c = d) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have h1 : a ^ 2 < b ^ 2 := by nlinarith
      have h2 : c ^ 2 < d ^ 2 := by nlinarith
      nlinarith
    · intro h
      have h2 : c ^ 2 < d ^ 2 := by nlinarith
      have h1 : a ^ 2 < b ^ 2 := by nlinarith
      nlinarith
  · constructor
    · intro h
      have h1 : a ^ 2 ≤ b ^ 2 := by nlinarith
      have h2 : c ^ 2 ≤ d ^ 2 := by nlinarith
      nlinarith
    · intro h
      have h2 : c ^ 2 ≤ d ^ 2 := by nlinarith
      have h1 : a ^ 2 ≤ b ^ 2 := by nlinarith
      nlinarith
  · constructor
    · intro h
      have h1 : a ^ 2 = b ^ 2 := by rw [h]
      have h2 : c ^ 2 = d ^ 2 := by nlinarith
      nlinarith
    · intro h
      have h2 : c ^ 2 = d ^ 2 := by rw [h]
      have h1 : a ^ 2 = b ^ 2 := by nlinarith
      nlinarith

/-- Stereographic projection maps every Euclidean ball `B(c, r)` (`0 < r`) and its boundary
sphere to a spherical cap `{q ∈ S^d | ‖q - a‖ < ρ}` (`‖a‖ = 1`, `0 < ρ < 2`) and its
corresponding closed cap / boundary. -/
theorem stereoProj_mem_ball_iff {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∃ (a : EuclideanSpace ℝ (Fin (d + 1))) (ρ : ℝ),
      ‖a‖ = 1 ∧ 0 < ρ ∧ ρ < 2 ∧
      (∀ v : EuclideanSpace ℝ (Fin d), dist v c < r ↔ ‖stereoProj v - a‖ < ρ) ∧
      (∀ v : EuclideanSpace ℝ (Fin d), dist v c ≤ r ↔ ‖stereoProj v - a‖ ≤ ρ) ∧
      (∀ v : EuclideanSpace ℝ (Fin d), dist v c = r ↔ ‖stereoProj v - a‖ = ρ) := by
  set s : ℝ := ‖c‖ ^ 2 - r ^ 2
  set τ : ℝ := 1 + s
  let w : EuclideanSpace ℝ (Fin (d + 1)) :=
    WithLp.toLp 2 (Fin.snoc (fun i : Fin d => 2 * c.ofLp i) (s - 1))
  have hw_sq : ‖w‖ ^ 2 = τ ^ 2 + 4 * r ^ 2 := by
    rw [euclid_norm_sq, Fin.sum_univ_castSucc]
    have hsum : ∑ i : Fin d, (w.ofLp (Fin.castSucc i)) ^ 2 = 4 * ‖c‖ ^ 2 := by
      rw [euclid_norm_sq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [w, Fin.snoc_castSucc]
      ring
    have hlast : w.ofLp (Fin.last d) = s - 1 := by simp [w]
    rw [hsum, hlast]
    dsimp only [τ, s]
    ring
  have hw_pos : 0 < ‖w‖ := by
    have hpos_sq : 0 < ‖w‖ ^ 2 := by nlinarith [sq_nonneg τ, sq_pos_of_pos hr]
    exact lt_of_le_of_ne (norm_nonneg w) (fun h => by rw [← h] at hpos_sq; norm_num at hpos_sq)
  have htau_lt : |τ| < ‖w‖ := by
    have h1 : |τ| ^ 2 < ‖w‖ ^ 2 := by rw [sq_abs, hw_sq]; nlinarith [sq_pos_of_pos hr]
    nlinarith [abs_nonneg τ, norm_nonneg w]
  have hratio_gt : -1 < τ / ‖w‖ := by
    rw [lt_div_iff₀ hw_pos]
    linarith [(abs_lt.mp htau_lt).1]
  have hratio_lt : τ / ‖w‖ < 1 := by
    rw [div_lt_one hw_pos]
    exact (abs_lt.mp htau_lt).2
  let a : EuclideanSpace ℝ (Fin (d + 1)) := (1 / ‖w‖) • w
  let ρ : ℝ := Real.sqrt (2 * (1 - τ / ‖w‖))
  have ha_norm : ‖a‖ = 1 := by
    dsimp only [a]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hw_pos),
      one_div_mul_cancel (ne_of_gt hw_pos)]
  have hρ_sq : ρ ^ 2 = 2 * (1 - τ / ‖w‖) := Real.sq_sqrt (by linarith)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
  have hρ_lt2 : ρ < 2 := by
    have hsq_lt : ρ ^ 2 < 4 := by linarith
    nlinarith
  have hkey : ∀ v : EuclideanSpace ℝ (Fin d),
      ‖stereoProj v - a‖ ^ 2 - ρ ^ 2 =
        (4 / (‖w‖ * (‖v‖ ^ 2 + 1))) * (‖v - c‖ ^ 2 - r ^ 2) := by
    intro v
    have hdenv : ‖v‖ ^ 2 + 1 ≠ 0 := by positivity
    have hinner_w : ⟪stereoProj v, w⟫ =
        (4 * ⟪v, c⟫ + (‖v‖ ^ 2 - 1) * (s - 1)) / (‖v‖ ^ 2 + 1) := by
      rw [euclid_inner_eq, Fin.sum_univ_castSucc]
      simp_rw [stereoProj_castSucc, stereoProj_last]
      have hsum : ∑ i : Fin d, ((2 / (‖v‖ ^ 2 + 1)) * v.ofLp i) * w.ofLp (Fin.castSucc i) =
          (4 / (‖v‖ ^ 2 + 1)) * ⟪v, c⟫ := by
        rw [euclid_inner_eq, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [w, Fin.snoc_castSucc]
        ring
      have hlast : w.ofLp (Fin.last d) = s - 1 := by simp [w]
      rw [hsum, hlast]
      field_simp [hdenv]
    have hinner_a : ⟪stereoProj v, a⟫ = ⟪stereoProj v, w⟫ / ‖w‖ := by
      dsimp only [a]
      rw [real_inner_smul_right]
      ring
    rw [norm_sub_sq_real, stereoProj_norm_sq, show ‖a‖ ^ 2 = 1 by rw [ha_norm]; norm_num,
      hρ_sq, hinner_a, hinner_w, norm_sub_sq_real]
    dsimp only [τ, s]
    have hw_ne : ‖w‖ ≠ 0 := ne_of_gt hw_pos
    field_simp [hw_ne, hdenv]
    ring
  have hiff : ∀ v : EuclideanSpace ℝ (Fin d),
      (dist v c < r ↔ ‖stereoProj v - a‖ < ρ) ∧
      (dist v c ≤ r ↔ ‖stereoProj v - a‖ ≤ ρ) ∧
      (dist v c = r ↔ ‖stereoProj v - a‖ = ρ) := by
    intro v
    rw [dist_eq_norm]
    exact iff_of_sq_sub_eq_mul (norm_nonneg _) hr (norm_nonneg _) hρ_pos
      (by positivity) (hkey v)
  exact ⟨a, ρ, ha_norm, hρ_pos, hρ_lt2,
    fun v => (hiff v).1, fun v => (hiff v).2.1, fun v => (hiff v).2.2⟩

/-! ## Conformal Möbius Involution on `S^d` -/

/-- Conformal Möbius transformation `q ↦ ((1 - ‖x‖²) / ‖q - x‖²) (q - x) - x` on
`ℝ^{d+1}`, preserving the unit sphere `S^d` whenever `‖x‖ < 1`. -/
noncomputable def mobiusMap {d : ℕ} (x q : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  ((1 - ‖x‖ ^ 2) / ‖q - x‖ ^ 2) • (q - x) - x

private theorem norm_sub_pos_of_unit_lt_one {d : ℕ} {x q : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : ‖x‖ < 1) (hq : ‖q‖ = 1) :
    0 < ‖q - x‖ := by
  have h1 : ‖q‖ - ‖x‖ ≤ ‖q - x‖ := norm_sub_norm_le q x
  linarith

/-- For `‖x‖ < 1` and `‖q‖ = 1`, `mobiusMap x q` has unit norm. -/
theorem mobiusMap_norm_sq {d : ℕ} {x q : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : ‖x‖ < 1) (hq : ‖q‖ = 1) :
    ‖mobiusMap x q‖ ^ 2 = 1 := by
  have hqx_pos : 0 < ‖q - x‖ := norm_sub_pos_of_unit_lt_one hx hq
  have hqx_sq_ne : ‖q - x‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hqx_pos)
  have hinner : 2 * ⟪q - x, x⟫ = 1 - ‖x‖ ^ 2 - ‖q - x‖ ^ 2 := by
    have h1 : ‖q - x‖ ^ 2 = 1 - 2 * ⟪q, x⟫ + ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, hq]; ring
    have h2 : ⟪q - x, x⟫ = ⟪q, x⟫ - ‖x‖ ^ 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
    linarith
  set lam : ℝ := (1 - ‖x‖ ^ 2) / ‖q - x‖ ^ 2
  change ‖lam • (q - x) - x‖ ^ 2 = 1
  rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left]
  have h1 : lam ^ 2 * ‖q - x‖ ^ 2 - 2 * (lam * ⟪q - x, x⟫) + ‖x‖ ^ 2 =
      lam ^ 2 * ‖q - x‖ ^ 2 - lam * (2 * ⟪q - x, x⟫) + ‖x‖ ^ 2 := by ring
  rw [h1, hinner]
  dsimp only [lam]
  field_simp [hqx_sq_ne]
  ring

/-- Unit-norm preservation `‖mobiusMap x q‖ = 1` for `‖x‖ < 1` and `‖q‖ = 1`. -/
theorem mobiusMap_norm_eq_one {d : ℕ} {x q : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : ‖x‖ < 1) (hq : ‖q‖ = 1) :
    ‖mobiusMap x q‖ = 1 := by
  have hsq := mobiusMap_norm_sq hx hq
  have hnn : 0 ≤ ‖mobiusMap x q‖ := norm_nonneg _
  nlinarith

/-- Involution property: `mobiusMap (-x) (mobiusMap x q) = q` for `‖x‖ < 1` and `‖q‖ = 1`. -/
theorem mobiusMap_involutive {d : ℕ} {x q : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : ‖x‖ < 1) (hq : ‖q‖ = 1) :
    mobiusMap (-x) (mobiusMap x q) = q := by
  have hqx_pos : 0 < ‖q - x‖ := norm_sub_pos_of_unit_lt_one hx hq
  have hqx_sq_ne : ‖q - x‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hqx_pos)
  have h1x_pos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h1x_ne : 1 - ‖x‖ ^ 2 ≠ 0 := ne_of_gt h1x_pos
  set lam : ℝ := (1 - ‖x‖ ^ 2) / ‖q - x‖ ^ 2
  have hlam_ne : lam ≠ 0 := div_ne_zero h1x_ne hqx_sq_ne
  have hdiff : mobiusMap x q - (-x) = lam • (q - x) := by
    unfold mobiusMap
    abel
  have hdiff_sq : ‖mobiusMap x q - (-x)‖ ^ 2 = lam ^ 2 * ‖q - x‖ ^ 2 := by
    rw [hdiff, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hcoeff : (1 - ‖-x‖ ^ 2) / ‖mobiusMap x q - (-x)‖ ^ 2 = lam⁻¹ := by
    rw [norm_neg, hdiff_sq]
    dsimp only [lam]
    field_simp [h1x_ne, hqx_sq_ne]
  change ((1 - ‖-x‖ ^ 2) / ‖mobiusMap x q - (-x)‖ ^ 2) • (mobiusMap x q - (-x)) - (-x) = q
  rw [hcoeff, hdiff, smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]
  abel

/-- Möbius transformations preserve spherical caps: for `‖x‖ < 1`, `‖a‖ = 1`, and
`0 < ρ < 2`, there exist `‖a'‖ = 1` and `0 < ρ' < 2` such that for all `q` with `‖q‖ = 1`,
`‖q - a‖ < ρ ↔ ‖mobiusMap x q - a'‖ < ρ'` (and likewise for `≤` and `=`). -/
theorem mobiusMap_cap_iff {d : ℕ} {x a : EuclideanSpace ℝ (Fin (d + 1))} {ρ : ℝ}
    (hx : ‖x‖ < 1) (ha : ‖a‖ = 1) (hρ0 : 0 < ρ) (hρ2 : ρ < 2) :
    ∃ (a' : EuclideanSpace ℝ (Fin (d + 1))) (ρ' : ℝ),
      ‖a'‖ = 1 ∧ 0 < ρ' ∧ ρ' < 2 ∧
      (∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
        (‖q - a‖ < ρ ↔ ‖mobiusMap x q - a'‖ < ρ')) ∧
      (∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
        (‖q - a‖ ≤ ρ ↔ ‖mobiusMap x q - a'‖ ≤ ρ')) ∧
      (∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
        (‖q - a‖ = ρ ↔ ‖mobiusMap x q - a'‖ = ρ')) := by
  set t : ℝ := 1 - ρ ^ 2 / 2
  have ht_gt : -1 < t := by dsimp only [t]; nlinarith
  have ht_lt : t < 1 := by dsimp only [t]; nlinarith
  set s : ℝ := ‖x‖ ^ 2
  set u : ℝ := ⟪x, a⟫
  have hs_lt : s < 1 := by dsimp only [s]; nlinarith [norm_nonneg x]
  let w' : EuclideanSpace ℝ (Fin (d + 1)) :=
    (1 - s) • a + (2 * (u - t)) • x
  set τ' : ℝ := t * (1 + s) - 2 * u
  have hw'_sq : ‖w'‖ ^ 2 - τ' ^ 2 = (1 - s) ^ 2 * (1 - t ^ 2) := by
    have hnorm : ‖w'‖ ^ 2 =
        (1 - s) ^ 2 + 4 * (1 - s) * (u - t) * u + 4 * (u - t) ^ 2 * s := by
      dsimp only [w']
      rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ha,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm]
      dsimp only [s, u]
      ring
    rw [hnorm]
    dsimp only [τ']
    ring
  have hpos_diff : 0 < ‖w'‖ ^ 2 - τ' ^ 2 := by
    rw [hw'_sq]
    exact mul_pos (sq_pos_of_pos (by linarith)) (by nlinarith)
  have hw'_pos : 0 < ‖w'‖ := by
    have hpos_sq : 0 < ‖w'‖ ^ 2 := by linarith [sq_nonneg τ']
    exact lt_of_le_of_ne (norm_nonneg w') (fun h => by rw [← h] at hpos_sq; norm_num at hpos_sq)
  have htau'_lt : |τ'| < ‖w'‖ := by
    have h1 : |τ'| ^ 2 < ‖w'‖ ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg τ', norm_nonneg w']
  have hratio_gt : -1 < τ' / ‖w'‖ := by
    rw [lt_div_iff₀ hw'_pos]
    linarith [(abs_lt.mp htau'_lt).1]
  have hratio_lt : τ' / ‖w'‖ < 1 := by
    rw [div_lt_one hw'_pos]
    exact (abs_lt.mp htau'_lt).2
  let a' : EuclideanSpace ℝ (Fin (d + 1)) := (1 / ‖w'‖) • w'
  let ρ' : ℝ := Real.sqrt (2 * (1 - τ' / ‖w'‖))
  have ha'_norm : ‖a'‖ = 1 := by
    dsimp only [a']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hw'_pos),
      one_div_mul_cancel (ne_of_gt hw'_pos)]
  have hρ'_sq : ρ' ^ 2 = 2 * (1 - τ' / ‖w'‖) := Real.sq_sqrt (by linarith)
  have hρ'_pos : 0 < ρ' := Real.sqrt_pos.mpr (by linarith)
  have hρ'_lt2 : ρ' < 2 := by
    have hsq_lt : ρ' ^ 2 < 4 := by linarith
    nlinarith
  have hkey : ∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
      ‖mobiusMap x q - a'‖ ^ 2 - ρ' ^ 2 =
        (‖mobiusMap x q + x‖ ^ 2 / ‖w'‖) * (‖q - a‖ ^ 2 - ρ ^ 2) := by
    intro q hq
    set y := mobiusMap x q
    have hy : ‖y‖ = 1 := mobiusMap_norm_eq_one hx hq
    have hq_eq : q = mobiusMap (-x) y := (mobiusMap_involutive hx hq).symm
    have hyx_pos : 0 < ‖y + x‖ := by
      have h1 : ‖y‖ - ‖-x‖ ≤ ‖y - (-x)‖ := norm_sub_norm_le y (-x)
      rw [norm_neg, sub_neg_eq_add] at h1
      linarith
    have hyx_sq_ne : ‖y + x‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hyx_pos)
    have hyx_sq : ‖y + x‖ ^ 2 = 1 + s + 2 * ⟪y, x⟫ := by
      rw [norm_add_sq_real, hy]
      dsimp only [s]
      ring
    have hqa : ⟪q, a⟫ = ((1 - s) * (⟪y, a⟫ + u) + u * ‖y + x‖ ^ 2) / ‖y + x‖ ^ 2 := by
      rw [hq_eq]
      unfold mobiusMap
      rw [norm_neg, sub_neg_eq_add, sub_neg_eq_add, inner_add_left, real_inner_smul_left,
        inner_add_left]
      dsimp only [s, u]
      field_simp [hyx_sq_ne]
    have hlin : (⟪q, a⟫ - t) * ‖y + x‖ ^ 2 = ⟪y, w'⟫ - τ' := by
      rw [hqa]
      have h1 : (((1 - s) * (⟪y, a⟫ + u) + u * ‖y + x‖ ^ 2) / ‖y + x‖ ^ 2 - t) * ‖y + x‖ ^ 2 =
          (1 - s) * (⟪y, a⟫ + u) + (u - t) * ‖y + x‖ ^ 2 := by
        field_simp [hyx_sq_ne]
        ring
      rw [h1, hyx_sq]
      dsimp only [w', τ']
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      ring
    have hqa_dist : ‖q - a‖ ^ 2 - ρ ^ 2 = 2 * (t - ⟪q, a⟫) := by
      rw [norm_sub_sq_real, hq, ha]
      dsimp only [t]
      ring
    have hya'_dist : ‖y - a'‖ ^ 2 - ρ' ^ 2 = (2 / ‖w'‖) * (τ' - ⟪y, w'⟫) := by
      rw [norm_sub_sq_real, hy, ha'_norm, hρ'_sq]
      have hinner : ⟪y, a'⟫ = ⟪y, w'⟫ / ‖w'‖ := by
        dsimp only [a']
        rw [real_inner_smul_right]
        ring
      rw [hinner]
      have hw'_ne : ‖w'‖ ≠ 0 := ne_of_gt hw'_pos
      field_simp [hw'_ne]
      ring
    rw [hya'_dist, hqa_dist]
    have hw'_ne : ‖w'‖ ≠ 0 := ne_of_gt hw'_pos
    have hlin' : τ' - ⟪y, w'⟫ = (t - ⟪q, a⟫) * ‖y + x‖ ^ 2 := by linarith
    rw [hlin']
    field_simp [hw'_ne]
  have hfac_pos : ∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
      0 < ‖mobiusMap x q + x‖ ^ 2 / ‖w'‖ := by
    intro q hq
    have hy : ‖mobiusMap x q‖ = 1 := mobiusMap_norm_eq_one hx hq
    have hyx : 0 < ‖mobiusMap x q + x‖ := by
      have h1 : ‖mobiusMap x q‖ - ‖-x‖ ≤ ‖mobiusMap x q - (-x)‖ :=
        norm_sub_norm_le (mobiusMap x q) (-x)
      rw [norm_neg, sub_neg_eq_add] at h1
      linarith
    exact div_pos (sq_pos_of_pos hyx) hw'_pos
  have hiff : ∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
      (‖q - a‖ < ρ ↔ ‖mobiusMap x q - a'‖ < ρ') ∧
      (‖q - a‖ ≤ ρ ↔ ‖mobiusMap x q - a'‖ ≤ ρ') ∧
      (‖q - a‖ = ρ ↔ ‖mobiusMap x q - a'‖ = ρ') := fun q hq =>
    iff_of_sq_sub_eq_mul (norm_nonneg _) hρ0 (norm_nonneg _) hρ'_pos
      (hfac_pos q hq) (hkey q hq)
  exact ⟨a', ρ', ha'_norm, hρ'_pos, hρ'_lt2,
    fun q hq => (hiff q hq).1, fun q hq => (hiff q hq).2.1, fun q hq => (hiff q hq).2.2⟩

/-! ## Douady–Earle Möbius Centering -/

/-- Conformal log-potential `E(x) = ∑_i μ_i ln(‖p_i - x‖² / (1 - ‖x‖²))` whose critical
points on the open unit ball are precisely the Möbius-centered points. -/
noncomputable def mobiusEnergy {d m : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin (d + 1))) (μ : ProbMeasure m)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  ∑ i : Fin m, μ i * Real.log (‖p i - x‖ ^ 2 / (1 - ‖x‖ ^ 2))

private theorem mobiusEnergy_zero {d m : ℕ}
    {p : Fin m → EuclideanSpace ℝ (Fin (d + 1))} (hp : ∀ i, ‖p i‖ = 1) (μ : ProbMeasure m) :
    mobiusEnergy p μ 0 = 0 := by
  unfold mobiusEnergy
  apply Finset.sum_eq_zero
  intro i _
  simp [hp i]

private theorem continuousOn_mobiusEnergy {d m : ℕ}
    {p : Fin m → EuclideanSpace ℝ (Fin (d + 1))} (hp : ∀ i, ‖p i‖ = 1) (μ : ProbMeasure m)
    {r : ℝ} (hr : r < 1) :
    ContinuousOn (mobiusEnergy p μ) (Metric.closedBall 0 r) := by
  unfold mobiusEnergy
  refine continuousOn_finsetSum _ (fun i _ => continuousOn_const.mul ?_)
  have hnorm_cont : Continuous (fun x : EuclideanSpace ℝ (Fin (d + 1)) => ‖x‖ ^ 2) :=
    continuous_norm.pow 2
  have hsub_cont : Continuous (fun x : EuclideanSpace ℝ (Fin (d + 1)) => ‖p i - x‖ ^ 2) :=
    (continuous_const.sub continuous_id).norm.pow 2
  refine ContinuousOn.log ?_ ?_
  · refine hsub_cont.continuousOn.div (continuous_const.sub hnorm_cont).continuousOn ?_
    intro x hx
    have hx_le : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have h1x : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    exact ne_of_gt h1x
  · intro x hx
    have hx_le : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hx_lt : ‖x‖ < 1 := lt_of_le_of_lt hx_le hr
    have hpx : 0 < ‖p i - x‖ := norm_sub_pos_of_unit_lt_one hx_lt (hp i)
    have h1x : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    exact ne_of_gt (div_pos (sq_pos_of_pos hpx) h1x)

/-- Directional derivative of `mobiusEnergy` at `x` (`‖x‖ < 1`) along `v`. -/
private theorem hasDerivAt_mobiusEnergy_dir {d m : ℕ}
    {p : Fin m → EuclideanSpace ℝ (Fin (d + 1))} (hp : ∀ i, ‖p i‖ = 1) (μ : ProbMeasure m)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : ‖x‖ < 1)
    (v : EuclideanSpace ℝ (Fin (d + 1))) :
    HasDerivAt (fun t : ℝ => mobiusEnergy p μ (x + t • v))
      ((-2 / (1 - ‖x‖ ^ 2)) * ⟪∑ i : Fin m, μ i • mobiusMap x (p i), v⟫) 0 := by
  have h1x_pos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h1x_ne : 1 - ‖x‖ ^ 2 ≠ 0 := ne_of_gt h1x_pos
  have hterm : ∀ i : Fin m,
      HasDerivAt (fun t : ℝ => μ i * Real.log (‖p i - (x + t • v)‖ ^ 2 / (1 - ‖x + t • v‖ ^ 2)))
        (μ i * ((-2 / (1 - ‖x‖ ^ 2)) * ⟪mobiusMap x (p i), v⟫)) 0 := by
    intro i
    have hpx_pos : 0 < ‖p i - x‖ := norm_sub_pos_of_unit_lt_one hx (hp i)
    have hpx_sq_pos : 0 < ‖p i - x‖ ^ 2 := sq_pos_of_pos hpx_pos
    have hpx_sq_ne : ‖p i - x‖ ^ 2 ≠ 0 := ne_of_gt hpx_sq_pos
    have hnum_eq : (fun t : ℝ => ‖p i - (x + t • v)‖ ^ 2) =
        fun t : ℝ => ‖p i - x‖ ^ 2 + (-2 * ⟪p i - x, v⟫) * t + ‖v‖ ^ 2 * t ^ 2 := by
      funext t
      have hsub : p i - (x + t • v) = (p i - x) - t • v := by abel
      rw [hsub, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        real_inner_smul_right]
      ring
    have hden_eq : (fun t : ℝ => 1 - ‖x + t • v‖ ^ 2) =
        fun t : ℝ => (1 - ‖x‖ ^ 2) + (-2 * ⟪x, v⟫) * t + (-‖v‖ ^ 2) * t ^ 2 := by
      funext t
      rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right]
      ring
    have hnum_deriv : HasDerivAt (fun t : ℝ => ‖p i - (x + t • v)‖ ^ 2)
        (-2 * ⟪p i - x, v⟫) 0 := by
      rw [hnum_eq]
      have h1 := ((hasDerivAt_const (0 : ℝ) (‖p i - x‖ ^ 2)).fun_add
        ((hasDerivAt_id (0 : ℝ)).const_mul (-2 * ⟪p i - x, v⟫))).fun_add
        (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖v‖ ^ 2)))
      simpa using h1
    have hden_deriv : HasDerivAt (fun t : ℝ => 1 - ‖x + t • v‖ ^ 2)
        (-2 * ⟪x, v⟫) 0 := by
      rw [hden_eq]
      have h1 := ((hasDerivAt_const (0 : ℝ) (1 - ‖x‖ ^ 2)).fun_add
        ((hasDerivAt_id (0 : ℝ)).const_mul (-2 * ⟪x, v⟫))).fun_add
        (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (-‖v‖ ^ 2)))
      simpa using h1
    have hq_deriv : HasDerivAt
        (fun t : ℝ => ‖p i - (x + t • v)‖ ^ 2 / (1 - ‖x + t • v‖ ^ 2))
        (((-2 * ⟪p i - x, v⟫) * (1 - ‖x‖ ^ 2) - ‖p i - x‖ ^ 2 * (-2 * ⟪x, v⟫)) /
          (1 - ‖x‖ ^ 2) ^ 2) 0 := by
      have h := hnum_deriv.fun_div hden_deriv (by simpa using h1x_ne)
      simpa using h
    have hq0_ne : (‖p i - (x + (0 : ℝ) • v)‖ ^ 2 / (1 - ‖x + (0 : ℝ) • v‖ ^ 2)) ≠ 0 := by
      simpa using div_ne_zero hpx_sq_ne h1x_ne
    have hlog_deriv := hq_deriv.log hq0_ne
    have hderiv_eq :
        (((-2 * ⟪p i - x, v⟫) * (1 - ‖x‖ ^ 2) - ‖p i - x‖ ^ 2 * (-2 * ⟪x, v⟫)) /
          (1 - ‖x‖ ^ 2) ^ 2) /
          (‖p i - (x + (0 : ℝ) • v)‖ ^ 2 / (1 - ‖x + (0 : ℝ) • v‖ ^ 2)) =
        (-2 / (1 - ‖x‖ ^ 2)) * ⟪mobiusMap x (p i), v⟫ := by
      simp only [zero_smul, add_zero]
      have hmob_in : ⟪mobiusMap x (p i), v⟫ =
          ((1 - ‖x‖ ^ 2) / ‖p i - x‖ ^ 2) * ⟪p i - x, v⟫ - ⟪x, v⟫ := by
        unfold mobiusMap
        rw [inner_sub_left, real_inner_smul_left]
      rw [hmob_in]
      field_simp [h1x_ne, hpx_sq_ne]
      ring
    rw [hderiv_eq] at hlog_deriv
    exact hlog_deriv.const_mul (μ i)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
  have hsum_val :
      (∑ i : Fin m, μ i * ((-2 / (1 - ‖x‖ ^ 2)) * ⟪mobiusMap x (p i), v⟫)) =
        (-2 / (1 - ‖x‖ ^ 2)) * ⟪∑ i : Fin m, μ i • mobiusMap x (p i), v⟫ := by
    rw [sum_inner, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_smul_left]
    ring
  rw [hsum_val] at hsum
  exact hsum

/-- Coercivity of `mobiusEnergy` near the boundary of the unit ball when every point has
weight strictly less than `1 / 2` and points are separated by `δ > 0`. -/
private theorem mobiusEnergy_coercive {d m : ℕ}
    {p : Fin m → EuclideanSpace ℝ (Fin (d + 1))} (hp : ∀ i, ‖p i‖ = 1) (μ : ProbMeasure m)
    {δ M_μ : ℝ} (hδ_pos : 0 < δ) (hδ_le : ∀ i j : Fin m, i ≠ j → δ ≤ ‖p i - p j‖)
    (hM_lt : M_μ < 1 / 2) (hM_ge : ∀ i : Fin m, μ i ≤ M_μ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ x : EuclideanSpace ℝ (Fin (d + 1)), r ≤ ‖x‖ → ‖x‖ < 1 → 0 < mobiusEnergy p μ x := by
  set γ : ℝ := 1 - 2 * M_μ
  have hγ_pos : 0 < γ := by linarith
  have hγ_le1 : γ ≤ 1 := by
    have hM_nn : 0 ≤ M_μ := le_trans (le_of_lt (μ.pos ⟨0, μ.pos_n⟩)) (hM_ge ⟨0, μ.pos_n⟩)
    linarith
  set C : ℝ := Real.log 2 + |Real.log (δ ^ 2 / 8)| + 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := by linarith [abs_nonneg (Real.log (δ ^ 2 / 8))]
  set r : ℝ := 1 - Real.exp (-C / γ) / 2
  have hexp_pos : 0 < Real.exp (-C / γ) := Real.exp_pos _
  have hexp_le1 : Real.exp (-C / γ) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hγ_pos)
  refine ⟨r, by dsimp only [r]; linarith, by dsimp only [r]; linarith, fun x hxr hx1 => ?_⟩
  have h1x_pos : 0 < 1 - ‖x‖ := by linarith
  have h1x_le : 1 - ‖x‖ < Real.exp (-C / γ) := by dsimp only [r] at hxr; linarith
  have hneglog_gt : C / γ < -Real.log (1 - ‖x‖) := by
    have h := Real.log_lt_log h1x_pos h1x_le
    rw [Real.log_exp] at h
    linarith [show -C / γ = -(C / γ) by ring]
  have hγC : C < γ * (-Real.log (1 - ‖x‖)) := by
    have := (div_lt_iff₀ hγ_pos).mp hneglog_gt
    linarith
  have hlog_neg_pos : 0 < -Real.log (1 - ‖x‖) := lt_trans (div_pos hC_pos hγ_pos) hneglog_gt
  have h1x_sq_le : 1 - ‖x‖ ^ 2 ≤ 2 * (1 - ‖x‖) := by nlinarith [norm_nonneg x]
  have h1x_sq_pos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hgen_lb : ∀ i : Fin m,
      Real.log (1 - ‖x‖) - Real.log 2 ≤ Real.log (‖p i - x‖ ^ 2 / (1 - ‖x‖ ^ 2)) := by
    intro i
    have hpx : 1 - ‖x‖ ≤ ‖p i - x‖ := by
      have h1 : ‖p i‖ - ‖x‖ ≤ ‖p i - x‖ := norm_sub_norm_le (p i) x
      linarith [hp i]
    have hquot : (1 - ‖x‖) / 2 ≤ ‖p i - x‖ ^ 2 / (1 - ‖x‖ ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) h1x_sq_pos]
      have hsq : (1 - ‖x‖) ^ 2 ≤ ‖p i - x‖ ^ 2 := by nlinarith
      nlinarith
    calc
      Real.log (1 - ‖x‖) - Real.log 2 = Real.log ((1 - ‖x‖) / 2) :=
        (Real.log_div (ne_of_gt h1x_pos) (by norm_num)).symm
      _ ≤ Real.log (‖p i - x‖ ^ 2 / (1 - ‖x‖ ^ 2)) := Real.log_le_log (by positivity) hquot
  have hfar_lb : ∀ i : Fin m, δ / 2 ≤ ‖p i - x‖ →
      Real.log (δ ^ 2 / 8) - Real.log (1 - ‖x‖) ≤
        Real.log (‖p i - x‖ ^ 2 / (1 - ‖x‖ ^ 2)) := by
    intro i hfar
    have hquot : (δ ^ 2 / 8) / (1 - ‖x‖) ≤ ‖p i - x‖ ^ 2 / (1 - ‖x‖ ^ 2) := by
      rw [div_le_div_iff₀ h1x_pos h1x_sq_pos]
      have hsq : δ ^ 2 / 4 ≤ ‖p i - x‖ ^ 2 := by nlinarith
      nlinarith
    calc
      Real.log (δ ^ 2 / 8) - Real.log (1 - ‖x‖) = Real.log ((δ ^ 2 / 8) / (1 - ‖x‖)) :=
        (Real.log_div (by positivity) (ne_of_gt h1x_pos)).symm
      _ ≤ Real.log (‖p i - x‖ ^ 2 / (1 - ‖x‖ ^ 2)) := Real.log_le_log (by positivity) hquot
  by_cases hclose : ∃ i₀ : Fin m, ‖p i₀ - x‖ < δ / 2
  · obtain ⟨i₀, hi₀⟩ := hclose
    have hothers : ∀ i : Fin m, i ≠ i₀ → δ / 2 ≤ ‖p i - x‖ := by
      intro i hi
      have htri : ‖p i - p i₀‖ ≤ ‖p i - x‖ + ‖p i₀ - x‖ := by
        calc
          ‖p i - p i₀‖ = ‖(p i - x) - (p i₀ - x)‖ := by congr 1; abel
          _ ≤ ‖p i - x‖ + ‖p i₀ - x‖ := norm_sub_le _ _
      linarith [hδ_le i i₀ hi]
    have hsplit : mobiusEnergy p μ x =
        μ i₀ * Real.log (‖p i₀ - x‖ ^ 2 / (1 - ‖x‖ ^ 2)) +
          ∑ i ∈ Finset.univ.erase i₀, μ i * Real.log (‖p i - x‖ ^ 2 / (1 - ‖x‖ ^ 2)) := by
      unfold mobiusEnergy
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hsum_rest : ∑ i ∈ Finset.univ.erase i₀, μ i = 1 - μ i₀ := by
      have h := Finset.add_sum_erase (s := Finset.univ) (f := fun i => μ i) (Finset.mem_univ i₀)
      linarith [μ.sum_eq_one]
    have hterm0 : μ i₀ * (Real.log (1 - ‖x‖) - Real.log 2) ≤
        μ i₀ * Real.log (‖p i₀ - x‖ ^ 2 / (1 - ‖x‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (hgen_lb i₀) (le_of_lt (μ.pos i₀))
    have hrest : (1 - μ i₀) * (Real.log (δ ^ 2 / 8) - Real.log (1 - ‖x‖)) ≤
        ∑ i ∈ Finset.univ.erase i₀, μ i * Real.log (‖p i - x‖ ^ 2 / (1 - ‖x‖ ^ 2)) := by
      calc
        (1 - μ i₀) * (Real.log (δ ^ 2 / 8) - Real.log (1 - ‖x‖))
            = (∑ i ∈ Finset.univ.erase i₀, μ i) *
                (Real.log (δ ^ 2 / 8) - Real.log (1 - ‖x‖)) := by rw [hsum_rest]
        _ = ∑ i ∈ Finset.univ.erase i₀, μ i * (Real.log (δ ^ 2 / 8) - Real.log (1 - ‖x‖)) :=
              Finset.sum_mul _ _ _
        _ ≤ ∑ i ∈ Finset.univ.erase i₀, μ i * Real.log (‖p i - x‖ ^ 2 / (1 - ‖x‖ ^ 2)) := by
              apply Finset.sum_le_sum
              intro i hi
              exact mul_le_mul_of_nonneg_left (hfar_lb i (hothers i (Finset.ne_of_mem_erase hi)))
                (le_of_lt (μ.pos i))
    have hμ0_le : μ i₀ ≤ M_μ := hM_ge i₀
    have h1_sub_nn : 0 ≤ 1 - μ i₀ := by linarith [μ.le_one i₀]
    have h1_sub_le1 : 1 - μ i₀ ≤ 1 := by linarith [μ.pos i₀]
    have h1 : γ * (-Real.log (1 - ‖x‖)) ≤ (1 - 2 * μ i₀) * (-Real.log (1 - ‖x‖)) := by nlinarith
    have h2 : -Real.log 2 ≤ -(μ i₀ * Real.log 2) := by nlinarith [μ.le_one i₀]
    have h3 : -|Real.log (δ ^ 2 / 8)| ≤ (1 - μ i₀) * Real.log (δ ^ 2 / 8) := by
      have habs : -|Real.log (δ ^ 2 / 8)| ≤ Real.log (δ ^ 2 / 8) := neg_abs_le _
      have h4 : -(1 - μ i₀) * |Real.log (δ ^ 2 / 8)| ≤ (1 - μ i₀) * Real.log (δ ^ 2 / 8) := by
        nlinarith
      have h5 : -|Real.log (δ ^ 2 / 8)| ≤ -(1 - μ i₀) * |Real.log (δ ^ 2 / 8)| := by
        nlinarith [abs_nonneg (Real.log (δ ^ 2 / 8))]
      linarith
    linarith
  · push Not at hclose
    have hall : Real.log (δ ^ 2 / 8) - Real.log (1 - ‖x‖) ≤ mobiusEnergy p μ x := by
      calc
        Real.log (δ ^ 2 / 8) - Real.log (1 - ‖x‖)
            = (∑ i : Fin m, μ i) * (Real.log (δ ^ 2 / 8) - Real.log (1 - ‖x‖)) := by
              rw [μ.sum_eq_one, one_mul]
        _ = ∑ i : Fin m, μ i * (Real.log (δ ^ 2 / 8) - Real.log (1 - ‖x‖)) :=
              Finset.sum_mul _ _ _
        _ ≤ mobiusEnergy p μ x := by
              unfold mobiusEnergy
              apply Finset.sum_le_sum
              intro i _
              exact mul_le_mul_of_nonneg_left (hfar_lb i (hclose i)) (le_of_lt (μ.pos i))
    have h1 : γ * (-Real.log (1 - ‖x‖)) ≤ -Real.log (1 - ‖x‖) := by nlinarith
    have habs : -|Real.log (δ ^ 2 / 8)| ≤ Real.log (δ ^ 2 / 8) := neg_abs_le _
    linarith

private theorem exists_min_sep {d m : ℕ}
    {p : Fin m → EuclideanSpace ℝ (Fin (d + 1))} (hm2 : 2 ≤ m)
    (hinj : Function.Injective p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j : Fin m, i ≠ j → δ ≤ ‖p i - p j‖ := by
  classical
  let pairs : Finset (Fin m × Fin m) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun q => q.1 ≠ q.2)
  have hpairs_ne : pairs.Nonempty := by
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    exact ⟨(i0, i1), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩⟩
  obtain ⟨q0, hq0_mem, hq0_min⟩ :=
    Finset.exists_min_image pairs (fun q => ‖p q.1 - p q.2‖) hpairs_ne
  refine ⟨‖p q0.1 - p q0.2‖, ?_, ?_⟩
  · exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => (Finset.mem_filter.mp hq0_mem).2 (hinj h)))
  · intro i j hij
    exact hq0_min (i, j) (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩)

/-- **Douady–Earle Möbius Centering Theorem**: for any injective finite point set `p` on
the unit sphere `S^d` and probability measure `μ` with `∀ i, μ i < 1 / 2`, there exists
`x` in the open unit ball (`‖x‖ < 1`) such that `∑_i μ_i • mobiusMap x (p i) = 0`. -/
theorem exists_mobius_centered {d m : ℕ}
    {p : Fin m → EuclideanSpace ℝ (Fin (d + 1))} (hp : ∀ i, ‖p i‖ = 1)
    (hinj : Function.Injective p) (μ : ProbMeasure m)
    (hμ : ∀ i : Fin m, μ i < 1 / 2) :
    ∃ x : EuclideanSpace ℝ (Fin (d + 1)),
      ‖x‖ < 1 ∧ ∑ i : Fin m, μ i • mobiusMap x (p i) = 0 := by
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by have := μ.pos_n; omega
    subst hm1
    have h1 := μ.sum_eq_one
    simp only [Fin.sum_univ_one] at h1
    linarith [hμ 0]
  obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_min_sep hm2 hinj
  have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr μ.nonempty
  set M_μ : ℝ := Finset.univ.sup' huniv_ne (fun i => μ i)
  have hM_lt : M_μ < 1 / 2 := (Finset.sup'_lt_iff huniv_ne).mpr (fun i _ => hμ i)
  have hM_ge : ∀ i : Fin m, μ i ≤ M_μ := fun i =>
    Finset.le_sup' (fun j => μ j) (Finset.mem_univ i)
  obtain ⟨r, hr_pos, hr_lt1, hcoercive⟩ :=
    mobiusEnergy_coercive hp μ hδ_pos hδ_le hM_lt hM_ge
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) r) :=
    isCompact_closedBall 0 r
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) r).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (le_of_lt hr_pos)⟩
  obtain ⟨x, hx_mem, hx_min⟩ :=
    hcomp.exists_isMinOn hne (continuousOn_mobiusEnergy hp μ hr_lt1)
  have hx_le : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx_mem
  have hx_lt_r : ‖x‖ < r := by
    rcases lt_or_eq_of_le hx_le with hlt | heq
    · exact hlt
    · exfalso
      have hpos := hcoercive x (by linarith) (by linarith)
      have hle0 : mobiusEnergy p μ x ≤ mobiusEnergy p μ 0 :=
        hx_min (Metric.mem_closedBall_self (le_of_lt hr_pos))
      rw [mobiusEnergy_zero hp μ] at hle0
      linarith
  have hx_lt1 : ‖x‖ < 1 := lt_trans hx_lt_r hr_lt1
  have hx_locMin : IsLocalMin (mobiusEnergy p μ) x := by
    have hnhds : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) r ∈ nhds x :=
      Filter.mem_of_superset
        (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hx_lt_r))
        Metric.ball_subset_closedBall
    exact Filter.mem_of_superset hnhds (fun y hy => hx_min hy)
  let v : EuclideanSpace ℝ (Fin (d + 1)) := ∑ i : Fin m, μ i • mobiusMap x (p i)
  have hloc0 : IsLocalMin (fun t : ℝ => mobiusEnergy p μ (x + t • v)) 0 := by
    have hcont : ContinuousAt (fun t : ℝ => x + t • v) (0 : ℝ) :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have htend : Filter.Tendsto (fun t : ℝ => x + t • v) (nhds (0 : ℝ)) (nhds x) := by
      simpa using hcont.tendsto
    change ∀ᶠ t : ℝ in nhds (0 : ℝ),
      mobiusEnergy p μ (x + (0 : ℝ) • v) ≤ mobiusEnergy p μ (x + t • v)
    simp only [zero_smul, add_zero]
    exact htend.eventually hx_locMin
  have hderiv0 := hloc0.hasDerivAt_eq_zero (hasDerivAt_mobiusEnergy_dir hp μ hx_lt1 v)
  have h1x_ne : (-2 / (1 - ‖x‖ ^ 2) : ℝ) ≠ 0 :=
    div_ne_zero (by norm_num) (ne_of_gt (by nlinarith [norm_nonneg x]))
  have hv_sq : ‖v‖ ^ 2 = 0 := by
    have hinner0 : ⟪v, v⟫ = 0 := (mul_eq_zero.mp hderiv0).resolve_left h1x_ne
    rwa [real_inner_self_eq_norm_sq] at hinner0
  have hv0 : v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hv_sq)
  exact ⟨x, hx_lt1, hv0⟩

/-- Exact Möbius centering for two distinct points on `S^d` with equal mass `1/2`:
explicit hyperbolic midpoint `x = (1 / (1 + √(1 - ‖(p₀ + p₁)/2‖²))) • ((p₀ + p₁)/2)`. -/
theorem exists_mobius_centered_two {d : ℕ}
    {p : Fin 2 → EuclideanSpace ℝ (Fin (d + 1))} (hp : ∀ i, ‖p i‖ = 1)
    (hinj : Function.Injective p) (μ : ProbMeasure 2)
    (hμ : ∀ i : Fin 2, μ i ≤ 1 / 2) :
    ∃ x : EuclideanSpace ℝ (Fin (d + 1)),
      ‖x‖ < 1 ∧ ∑ i : Fin 2, μ i • mobiusMap x (p i) = 0 := by
  have hsum := μ.sum_eq_one
  rw [Fin.sum_univ_two] at hsum
  have hμ0 : μ 0 = 1 / 2 := by linarith [hμ 0, hμ 1]
  have hμ1 : μ 1 = 1 / 2 := by linarith [hμ 0, hμ 1]
  let a : EuclideanSpace ℝ (Fin (d + 1)) := (1 / 2 : ℝ) • (p 0 + p 1)
  let b : EuclideanSpace ℝ (Fin (d + 1)) := (1 / 2 : ℝ) • (p 0 - p 1)
  have hp0_eq : p 0 = a + b := by dsimp only [a, b]; module
  have hp1_eq : p 1 = a - b := by dsimp only [a, b]; module
  have hab_orth : ⟪a, b⟫ = 0 := by
    dsimp only [a, b]
    rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (p 1) (p 0), hp 0, hp 1]
    ring
  have hab_pyth : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have h0 : ‖p 0‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b⟫ + ‖b‖ ^ 2 := by
      rw [hp0_eq, norm_add_sq_real]
    rw [hp 0, hab_orth] at h0
    linarith
  have hb_pos : 0 < ‖b‖ := by
    dsimp only [b]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hne : p 0 ≠ p 1 := fun h => by
      have := hinj h; exact (by decide : (0 : Fin 2) ≠ 1) this
    exact mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  set s : ℝ := ‖a‖ ^ 2
  have hs_lt1 : s < 1 := by dsimp only [s]; nlinarith [sq_pos_of_pos hb_pos]
  set u : ℝ := Real.sqrt (1 - s)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  set t : ℝ := 1 / (1 + u)
  have ht_pos : 0 < t := one_div_pos.mpr (by linarith)
  let x : EuclideanSpace ℝ (Fin (d + 1)) := t • a
  have hx_lt1 : ‖x‖ < 1 := by
    have hsq : ‖x‖ ^ 2 < 1 := by
      dsimp only [x]
      rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos ht_pos]
      have h1u : 1 + u ≠ 0 := by linarith
      have hdiff : 1 - t ^ 2 * s = (1 + 2 * u + u ^ 2 - s) / (1 + u) ^ 2 := by
        dsimp only [t]; field_simp [h1u]; ring
      have hnum_pos : 0 < 1 + 2 * u + u ^ 2 - s := by nlinarith
      have hgt : 0 < 1 - t ^ 2 * s := by
        rw [hdiff]; exact div_pos hnum_pos (sq_pos_of_pos (by linarith))
      dsimp only [s] at hgt
      linarith
    nlinarith [norm_nonneg x]
  have hd0 : ‖p 0 - x‖ ^ 2 = (1 - s) + (1 - t) ^ 2 * s := by
    have hsub : p 0 - x = (1 - t) • a + b := by rw [hp0_eq]; dsimp only [x]; module
    rw [hsub, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_left, hab_orth]
    dsimp only [s]
    linarith
  have hd1 : ‖p 1 - x‖ ^ 2 = (1 - s) + (1 - t) ^ 2 * s := by
    have hsub : p 1 - x = (1 - t) • a - b := by rw [hp1_eq]; dsimp only [x]; module
    rw [hsub, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_left, hab_orth]
    dsimp only [s]
    linarith
  set D : ℝ := (1 - s) + (1 - t) ^ 2 * s
  have hD_pos : 0 < D := by
    dsimp only [D]
    have hs_nn : 0 ≤ s := sq_nonneg ‖a‖
    nlinarith [sq_nonneg (1 - t)]
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hx_sq : ‖x‖ ^ 2 = t ^ 2 * s := by
    dsimp only [x, s]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos ht_pos]
  have hcancel : (1 - t ^ 2 * s) / D * (1 - t) - t = 0 := by
    have h1u : 1 + u ≠ 0 := by linarith
    have h1t : 1 - t = t * u := by dsimp only [t]; field_simp [h1u]; ring
    have hnum : (1 - t ^ 2 * s) * (1 - t) - t * D = 0 := by
      dsimp only [D]
      have hkey : (1 - t ^ 2 * s) * (1 - t) - t * ((1 - s) + (1 - t) ^ 2 * s) =
          (1 - t) ^ 2 - t ^ 2 * (1 - s) := by ring
      rw [hkey, h1t, ← hu_sq]
      ring
    rw [show (1 - t ^ 2 * s) / D * (1 - t) - t =
      ((1 - t ^ 2 * s) * (1 - t) - t * D) / D by field_simp [hD_ne]]
    rw [hnum, zero_div]
  refine ⟨x, hx_lt1, ?_⟩
  rw [Fin.sum_univ_two, hμ0, hμ1, ← smul_add]
  have hadd : mobiusMap x (p 0) + mobiusMap x (p 1) = 0 := by
    unfold mobiusMap
    rw [hd0, hd1, hx_sq]
    have hsum_v : (p 0 - x) + (p 1 - x) = (2 * (1 - t)) • a := by
      rw [hp0_eq, hp1_eq]; dsimp only [x]; module
    calc
      (((1 - t ^ 2 * s) / D) • (p 0 - x) - x) + (((1 - t ^ 2 * s) / D) • (p 1 - x) - x)
          = ((1 - t ^ 2 * s) / D) • ((p 0 - x) + (p 1 - x)) - (2 : ℝ) • x := by module
      _ = ((1 - t ^ 2 * s) / D) • ((2 * (1 - t)) • a) - (2 : ℝ) • (t • a) := by rw [hsum_v]
      _ = (2 * ((1 - t ^ 2 * s) / D * (1 - t) - t)) • a := by module
      _ = 0 := by rw [hcancel, mul_zero, zero_smul]
  rw [hadd, smul_zero]

/-- Approximate Möbius centering for ALL injective finite point sets on `S^d` with
`∀ i, μ i ≤ 1 / 2`: for every `ε > 0`, there exists `‖x‖ < 1` with
`‖∑_i μ_i • mobiusMap x (p i)‖ < ε`. When `∀ i, μ i < 1 / 2`, exact centering holds. -/
theorem exists_mobius_approx_centered {d m : ℕ}
    {p : Fin m → EuclideanSpace ℝ (Fin (d + 1))} (hp : ∀ i, ‖p i‖ = 1)
    (hinj : Function.Injective p) (μ : ProbMeasure m)
    (hμ : ∀ i : Fin m, μ i ≤ 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : EuclideanSpace ℝ (Fin (d + 1)),
      ‖x‖ < 1 ∧ ‖∑ i : Fin m, μ i • mobiusMap x (p i)‖ < ε := by
  classical
  by_cases hlt : ∀ i : Fin m, μ i < 1 / 2
  · obtain ⟨x, hx, h0⟩ := exists_mobius_centered hp hinj μ hlt
    exact ⟨x, hx, by rw [h0, norm_zero]; exact hε⟩
  · push Not at hlt
    obtain ⟨i₀, hi₀_ge⟩ := hlt
    have hi₀_eq : μ i₀ = 1 / 2 := le_antisymm (hμ i₀) hi₀_ge
    have hrest_ne : (Finset.univ.erase i₀).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have h1 := Finset.add_sum_erase (s := Finset.univ) (f := fun i => μ i) (Finset.mem_univ i₀)
      rw [hemp, Finset.sum_empty, add_zero, μ.sum_eq_one] at h1
      linarith
    set δ : ℝ := (Finset.univ.erase i₀).inf' hrest_ne (fun i => ‖p i - p i₀‖)
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro i hi
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => Finset.ne_of_mem_erase hi (hinj h)))
    have hδ_le : ∀ i : Fin m, i ≠ i₀ → δ ≤ ‖p i - p i₀‖ := fun i hi =>
      Finset.inf'_le (fun j => ‖p j - p i₀‖) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    set η : ℝ := min (1 / 2) (min (δ / 2) (ε * δ ^ 2 / 128))
    have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
    have hη_le_δ : η ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hη_le_ε : η ≤ ε * δ ^ 2 / 128 := (min_le_right _ _).trans (min_le_right _ _)
    let x : EuclideanSpace ℝ (Fin (d + 1)) := (1 - η) • p i₀
    have hx_norm : ‖x‖ = 1 - η := by
      dsimp only [x]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hp i₀, mul_one]
    have hx_lt1 : ‖x‖ < 1 := by linarith
    have h1x_pos : 0 < 1 - ‖x‖ ^ 2 := by rw [hx_norm]; nlinarith
    have hmob0 : mobiusMap x (p i₀) = p i₀ := by
      unfold mobiusMap
      have hsub : p i₀ - x = η • p i₀ := by dsimp only [x]; module
      have hsub_sq : ‖p i₀ - x‖ ^ 2 = η ^ 2 := by
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos, hp i₀, mul_one]
      rw [hx_norm, hsub_sq, hsub]
      have hcoeff : (1 - (1 - η) ^ 2) / η ^ 2 * η - (1 - η) = 1 := by
        field_simp [ne_of_gt hη_pos]; ring
      calc
        ((1 - (1 - η) ^ 2) / η ^ 2) • (η • p i₀) - (1 - η) • p i₀
            = ((1 - (1 - η) ^ 2) / η ^ 2 * η - (1 - η)) • p i₀ := by module
        _ = p i₀ := by rw [hcoeff, one_smul]
    have hmob_other : ∀ i : Fin m, i ≠ i₀ → ‖mobiusMap x (p i) + p i₀‖ < ε := by
      intro i hi
      have hpi_x : δ / 2 ≤ ‖p i - x‖ := by
        have htri : ‖p i - p i₀‖ ≤ ‖p i - x‖ + ‖p i₀ - x‖ := by
          calc
            ‖p i - p i₀‖ = ‖(p i - x) - (p i₀ - x)‖ := by congr 1; abel
            _ ≤ ‖p i - x‖ + ‖p i₀ - x‖ := norm_sub_le _ _
        have hpx0 : ‖p i₀ - x‖ = η := by
          have hsub : p i₀ - x = η • p i₀ := by dsimp only [x]; module
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos, hp i₀, mul_one]
        linarith [hδ_le i hi]
      have hadd_eq : mobiusMap x (p i) + p i₀ =
          ((1 - ‖x‖ ^ 2) / ‖p i - x‖ ^ 2) • (p i - x) + η • p i₀ := by
        unfold mobiusMap
        dsimp only [x]
        module
      rw [hadd_eq]
      have hnorm1 : ‖((1 - ‖x‖ ^ 2) / ‖p i - x‖ ^ 2) • (p i - x)‖ =
          (1 - ‖x‖ ^ 2) / ‖p i - x‖ := by
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos h1x_pos (sq_pos_of_pos (by linarith)))]
        have hne : ‖p i - x‖ ≠ 0 := ne_of_gt (by linarith)
        field_simp [hne]
      have hnorm2 : ‖η • p i₀‖ = η := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos, hp i₀, mul_one]
      have htri : ‖((1 - ‖x‖ ^ 2) / ‖p i - x‖ ^ 2) • (p i - x) + η • p i₀‖ ≤
          (1 - ‖x‖ ^ 2) / ‖p i - x‖ + η := by
        calc
          ‖((1 - ‖x‖ ^ 2) / ‖p i - x‖ ^ 2) • (p i - x) + η • p i₀‖
              ≤ ‖((1 - ‖x‖ ^ 2) / ‖p i - x‖ ^ 2) • (p i - x)‖ + ‖η • p i₀‖ := norm_add_le _ _
          _ = (1 - ‖x‖ ^ 2) / ‖p i - x‖ + η := by rw [hnorm1, hnorm2]
      have h1x_le : 1 - ‖x‖ ^ 2 ≤ 2 * η := by rw [hx_norm]; nlinarith
      have hterm1 : (1 - ‖x‖ ^ 2) / ‖p i - x‖ ≤ 4 * η / δ := by
        calc
          (1 - ‖x‖ ^ 2) / ‖p i - x‖ ≤ (2 * η) / (δ / 2) :=
            div_le_div₀ (by positivity) h1x_le (by positivity) hpi_x
          _ = 4 * η / δ := by field_simp [ne_of_gt hδ_pos]; ring
      have hδ_le2 : δ ≤ 2 := by
        obtain ⟨j, hj⟩ := hrest_ne
        have h1 := hδ_le j (Finset.ne_of_mem_erase hj)
        have h2 : ‖p j - p i₀‖ ≤ 2 := by
          calc
            ‖p j - p i₀‖ ≤ ‖p j‖ + ‖p i₀‖ := norm_sub_le _ _
            _ = 2 := by rw [hp j, hp i₀]; norm_num
        linarith
      have hδsq : δ ^ 2 ≤ 4 := by nlinarith
      have h4η : 4 * η / δ ≤ ε / 2 := by
        rw [div_le_iff₀ hδ_pos]
        have h1 : 4 * η ≤ ε * δ ^ 2 / 32 := by linarith
        have h2 : ε * δ ^ 2 / 32 ≤ ε / 2 * δ := by nlinarith
        linarith
      have hη_half : η < ε / 2 := by
        have h1 : ε * δ ^ 2 / 128 ≤ ε / 32 := by nlinarith
        linarith
      linarith
    have hsum_rest : ∑ i ∈ Finset.univ.erase i₀, μ i = 1 / 2 := by
      have h := Finset.add_sum_erase (s := Finset.univ) (f := fun i => μ i) (Finset.mem_univ i₀)
      linarith [μ.sum_eq_one]
    have hrew : ∑ i : Fin m, μ i • mobiusMap x (p i) =
        ∑ i ∈ Finset.univ.erase i₀, μ i • (mobiusMap x (p i) + p i₀) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hmob0, hi₀_eq]
      have hshift : ∑ i ∈ Finset.univ.erase i₀, μ i • (mobiusMap x (p i) + p i₀) =
          (∑ i ∈ Finset.univ.erase i₀, μ i • mobiusMap x (p i)) +
            (∑ i ∈ Finset.univ.erase i₀, μ i) • p i₀ := by
        simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
      rw [hshift, hsum_rest]
      exact add_comm _ _
    refine ⟨x, hx_lt1, ?_⟩
    rw [hrew]
    calc
      ‖∑ i ∈ Finset.univ.erase i₀, μ i • (mobiusMap x (p i) + p i₀)‖
          ≤ ∑ i ∈ Finset.univ.erase i₀, ‖μ i • (mobiusMap x (p i) + p i₀)‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.univ.erase i₀, μ i * ‖mobiusMap x (p i) + p i₀‖ := by
            apply Finset.sum_congr rfl
            intro i _
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (μ.pos i)]
      _ < ∑ i ∈ Finset.univ.erase i₀, μ i * ε := by
            apply Finset.sum_lt_sum_of_nonempty hrest_ne
            intro i hi
            exact mul_lt_mul_of_pos_left (hmob_other i (Finset.ne_of_mem_erase hi)) (μ.pos i)
      _ = (1 / 2 : ℝ) * ε := by rw [← Finset.sum_mul, hsum_rest]
      _ < ε := by linarith

/-! ## Radial-Cone Ball Packing on `B^{d+1}(0, 1)` -/

section RadialConePacking

open MeasureTheory

/-- Disjoint ball packing along the ray `[1/2, 1] • a` inside the radial cone of a
spherical cap `{q ∈ S^d | ‖q - a‖ < r}` (`0 < r ≤ 1`). -/
private def radialTube {d : ℕ} (a : EuclideanSpace ℝ (Fin (d + 1))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  ⋃ j : Fin (Nat.floor (1 / r)),
    Metric.ball (((1 / 2 : ℝ) + ((j.val : ℝ) + 1 / 2) * (r / 2)) • a) (r / 8)

private theorem radialTube_measurableSet {d : ℕ}
    (a : EuclideanSpace ℝ (Fin (d + 1))) (r : ℝ) :
    MeasurableSet (radialTube a r) :=
  MeasurableSet.iUnion (fun _ => Metric.isOpen_ball.measurableSet)

private theorem radialTube_subset_unitBall {d : ℕ}
    {a : EuclideanSpace ℝ (Fin (d + 1))} (ha : ‖a‖ = 1) {r : ℝ} (hr0 : 0 < r) :
    radialTube a r ⊆ Metric.ball 0 1 := by
  intro z hz
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
  rw [Metric.mem_ball, dist_eq_norm] at hj
  rw [Metric.mem_ball, dist_zero_right]
  set t : ℝ := 1 / 2 + ((j.val : ℝ) + 1 / 2) * (r / 2)
  have hk_le : (Nat.floor (1 / r) : ℝ) ≤ 1 / r := Nat.floor_le (by positivity)
  have hj_le : (j.val : ℝ) + 1 ≤ (Nat.floor (1 / r) : ℝ) := by exact_mod_cast j.isLt
  have hjr : ((j.val : ℝ) + 1) * r ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right (hj_le.trans hk_le) (le_of_lt hr0)
    rwa [one_div_mul_cancel (ne_of_gt hr0)] at h1
  have ht_pos : 0 ≤ t := by positivity
  have ht_norm : ‖t • a‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_pos, ha, mul_one]
  have ht_eq : t = 1 / 2 + ((j.val : ℝ) + 1) * r / 2 - r / 4 := by dsimp only [t]; ring
  have htri : ‖z‖ ≤ ‖z - t • a‖ + ‖t • a‖ := by
    calc
      ‖z‖ = ‖(z - t • a) + t • a‖ := by congr 1; abel
      _ ≤ ‖z - t • a‖ + ‖t • a‖ := norm_add_le _ _
  linarith

private theorem radialTube_proj_mem_cap {d : ℕ}
    {a : EuclideanSpace ℝ (Fin (d + 1))} (ha : ‖a‖ = 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {z : EuclideanSpace ℝ (Fin (d + 1))} (hz : z ∈ radialTube a r) :
    0 < ‖z‖ ∧ ‖(1 / ‖z‖) • z - a‖ < r := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
  rw [Metric.mem_ball, dist_eq_norm] at hj
  set t : ℝ := 1 / 2 + ((j.val : ℝ) + 1 / 2) * (r / 2)
  have ht_ge : 1 / 2 ≤ t := by
    have hnn : 0 ≤ ((j.val : ℝ) + 1 / 2) * (r / 2) := by positivity
    dsimp only [t]
    linarith
  have ht_norm : ‖t • a‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), ha, mul_one]
  have hnorm_diff : |‖z‖ - t| < r / 8 := by
    have h1 : |‖z‖ - ‖t • a‖| ≤ ‖z - t • a‖ := abs_norm_sub_norm_le z (t • a)
    rw [ht_norm] at h1
    linarith
  have hz_gt : 1 / 4 < ‖z‖ := by
    linarith [(abs_lt.mp hnorm_diff).1]
  have hz_pos : 0 < ‖z‖ := by linarith
  have hvec : ‖z - ‖z‖ • a‖ < r / 4 := by
    calc
      ‖z - ‖z‖ • a‖ = ‖(z - t • a) + (t - ‖z‖) • a‖ := by congr 1; module
      _ ≤ ‖z - t • a‖ + ‖(t - ‖z‖) • a‖ := norm_add_le _ _
      _ = ‖z - t • a‖ + |‖z‖ - t| := by
            rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, ha, mul_one]
      _ < r / 4 := by linarith
  have hproj : ‖(1 / ‖z‖) • z - a‖ = ‖z - ‖z‖ • a‖ / ‖z‖ := by
    have h1 : (1 / ‖z‖) • z - a = (1 / ‖z‖) • (z - ‖z‖ • a) := by
      rw [smul_sub, smul_smul, one_div_mul_cancel (ne_of_gt hz_pos), one_smul]
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hz_pos), one_div_mul_eq_div]
  refine ⟨hz_pos, ?_⟩
  rw [hproj, div_lt_iff₀ hz_pos]
  nlinarith

private theorem radialTube_volume_ge {d : ℕ}
    {a : EuclideanSpace ℝ (Fin (d + 1))} (ha : ‖a‖ = 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ENNReal.ofReal (r ^ d / (16 * (8 : ℝ) ^ d)) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ≤
      volume (radialTube a r) := by
  let k : ℕ := Nat.floor (1 / r)
  have hdisj : Pairwise (fun j₁ j₂ : Fin k =>
      Disjoint
        (Metric.ball (((1 / 2 : ℝ) + ((j₁.val : ℝ) + 1 / 2) * (r / 2)) • a) (r / 8))
        (Metric.ball (((1 / 2 : ℝ) + ((j₂.val : ℝ) + 1 / 2) * (r / 2)) • a) (r / 8))) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    rw [Metric.mem_ball, dist_eq_norm] at hz₁ hz₂
    set t₁ : ℝ := 1 / 2 + ((j₁.val : ℝ) + 1 / 2) * (r / 2)
    set t₂ : ℝ := 1 / 2 + ((j₂.val : ℝ) + 1 / 2) * (r / 2)
    have hdist_centers : r / 2 ≤ ‖t₁ • a - t₂ • a‖ := by
      have hsub : t₁ • a - t₂ • a = (((j₁.val : ℝ) - (j₂.val : ℝ)) * (r / 2)) • a := by
        dsimp only [t₁, t₂]; module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < r / 2),
        ha, mul_one]
      have hge1 : (1 : ℝ) ≤ |(j₁.val : ℝ) - (j₂.val : ℝ)| := by
        have hval : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hval with hlt | hgt
        · have hnat : (j₁.val : ℝ) + 1 ≤ (j₂.val : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]
          linarith
        · have hnat : (j₂.val : ℝ) + 1 ≤ (j₁.val : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]
          linarith
      nlinarith
    have htri : ‖t₁ • a - t₂ • a‖ ≤ ‖z - t₁ • a‖ + ‖z - t₂ • a‖ := by
      calc
        ‖t₁ • a - t₂ • a‖ = ‖(z - t₂ • a) - (z - t₁ • a)‖ := by congr 1; abel
        _ ≤ ‖z - t₂ • a‖ + ‖z - t₁ • a‖ := norm_sub_le _ _
        _ = ‖z - t₁ • a‖ + ‖z - t₂ • a‖ := add_comm _ _
    linarith
  have hvol_eq : volume (radialTube a r) =
      ∑ j : Fin k, volume
        (Metric.ball (((1 / 2 : ℝ) + ((j.val : ℝ) + 1 / 2) * (r / 2)) • a) (r / 8)) := by
    unfold radialTube
    rw [measure_iUnion hdisj (fun _ => Metric.isOpen_ball.measurableSet), tsum_fintype]
  have hball_vol : ∀ c : EuclideanSpace ℝ (Fin (d + 1)),
      volume (Metric.ball c (r / 8)) =
        ENNReal.ofReal ((r / 8) ^ (d + 1)) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
    intro c
    rw [Measure.addHaar_ball_of_pos volume c (by positivity : 0 < r / 8),
      finrank_euclideanSpace_fin]
  have hvol_sum : volume (radialTube a r) =
      ENNReal.ofReal ((k : ℝ) * (r / 8) ^ (d + 1)) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
    rw [hvol_eq]
    simp_rw [hball_vol]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
  rw [hvol_sum]
  have hk_ge : 1 / (2 * r) ≤ (k : ℝ) := by
    have h1r : 1 ≤ 1 / r := (one_le_div hr0).mpr hr1
    have hlt : 1 / r < (k : ℝ) + 1 := Nat.lt_floor_add_one (1 / r)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      have : 1 ≤ k := Nat.floor_pos.mpr h1r
      exact_mod_cast this
    have h2 : 1 / (2 * r) = (1 / r) / 2 := by ring
    linarith
  have hreal_le : r ^ d / (16 * (8 : ℝ) ^ d) ≤ (k : ℝ) * (r / 8) ^ (d + 1) := by
    have h1 : (1 / (2 * r)) * (r / 8) ^ (d + 1) ≤ (k : ℝ) * (r / 8) ^ (d + 1) :=
      mul_le_mul_of_nonneg_right hk_ge (by positivity)
    have h2 : (1 / (2 * r)) * (r / 8) ^ (d + 1) = r ^ d / (16 * (8 : ℝ) ^ d) := by
      rw [div_pow, pow_succ, pow_succ]
      field_simp [ne_of_gt hr0]
      ring
    linarith
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hreal_le) _

/-- **Radial-cone ball packing on `B^{d+1}(0, 1)` (sharp truncated-radius form)**:
for any finite family of spherical caps `(a_i, ρ_i)` on `S^d` (`‖a_i‖ = 1`, `0 < ρ_i`)
with nonnegative weights `w_i` having pointwise fractional ply at most `P`,
`∑_i w_i * (min (ρ_i) 1)^d ≤ 16 * 8^d * P`. -/
theorem radialCone_weighted_cap_bound_sharp {d m : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin (d + 1))} (ha : ∀ i, ‖a i‖ = 1)
    {ρ : Fin m → ℝ} (hρ0 : ∀ i, 0 < ρ i)
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    {P : ℝ} (hP : 0 ≤ P)
    (hply : ∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
      (∑ i ∈ Finset.univ.filter (fun i => ‖q - a i‖ < ρ i), w i) ≤ P) :
    ∑ i : Fin m, w i * (min (ρ i) 1) ^ d ≤ 16 * (8 : ℝ) ^ d * P := by
  classical
  let r : Fin m → ℝ := fun i => min (ρ i) 1
  have hr0 : ∀ i, 0 < r i := fun i => lt_min (hρ0 i) zero_lt_one
  have hr1 : ∀ i, r i ≤ 1 := fun i => min_le_right _ _
  have hr_le_ρ : ∀ i, r i ≤ ρ i := fun i => min_le_left _ _
  let B : Set (EuclideanSpace ℝ (Fin (d + 1))) := Metric.ball 0 1
  let f : Fin m → EuclideanSpace ℝ (Fin (d + 1)) → ENNReal :=
    fun i => (radialTube (a i) (r i)).indicator (fun _ => ENNReal.ofReal (w i))
  have hmeas_f : ∀ i : Fin m, Measurable (f i) :=
    fun i => measurable_const.indicator (radialTube_measurableSet (a i) (r i))
  have hpt : ∀ z ∈ B, (∑ i : Fin m, f i z) ≤ ENNReal.ofReal P := by
    intro z _
    by_cases hz0 : z = 0
    · have hzero : ∀ i : Fin m, f i z = 0 := by
        intro i
        dsimp only [f]
        apply Set.indicator_of_notMem
        intro hmem
        have hpos := (radialTube_proj_mem_cap (ha i) (hr0 i) (hr1 i) hmem).1
        rw [hz0, norm_zero] at hpos
        exact lt_irrefl 0 hpos
      simp [hzero]
    · set q : EuclideanSpace ℝ (Fin (d + 1)) := (1 / ‖z‖) • z
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hq_norm : ‖q‖ = 1 := by
        dsimp only [q]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hz_pos),
          one_div_mul_cancel (ne_of_gt hz_pos)]
      have hle_ind : ∀ i : Fin m,
          f i z ≤ if ‖q - a i‖ < ρ i then ENNReal.ofReal (w i) else 0 := by
        intro i
        dsimp only [f]
        by_cases hmem : z ∈ radialTube (a i) (r i)
        · have hcap : ‖q - a i‖ < r i :=
            (radialTube_proj_mem_cap (ha i) (hr0 i) (hr1 i) hmem).2
          have hcap' : ‖q - a i‖ < ρ i := lt_of_lt_of_le hcap (hr_le_ρ i)
          simp [hmem, hcap']
        · simp [hmem]
      calc
        ∑ i : Fin m, f i z
            ≤ ∑ i : Fin m, (if ‖q - a i‖ < ρ i then ENNReal.ofReal (w i) else 0) :=
              Finset.sum_le_sum (fun i _ => hle_ind i)
        _ = ∑ i ∈ Finset.univ.filter (fun i => ‖q - a i‖ < ρ i), ENNReal.ofReal (w i) := by
              rw [Finset.sum_filter]
        _ = ENNReal.ofReal (∑ i ∈ Finset.univ.filter (fun i => ‖q - a i‖ < ρ i), w i) := by
              rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i)]
        _ ≤ ENNReal.ofReal P := ENNReal.ofReal_le_ofReal (hply q hq_norm)
  have hint_le : (∫⁻ z in B, ∑ i : Fin m, f i z) ≤ ∫⁻ _z in B, ENNReal.ofReal P :=
    setLIntegral_mono' Metric.isOpen_ball.measurableSet hpt
  have hlhs : (∫⁻ z in B, ∑ i : Fin m, f i z) =
      ∑ i : Fin m, ENNReal.ofReal (w i) * volume (radialTube (a i) (r i)) := by
    rw [lintegral_finsetSum _ (fun i _ => hmeas_f i)]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [f]
    rw [setLIntegral_indicator (radialTube_measurableSet (a i) (r i)),
      setLIntegral_const,
      Set.inter_eq_left.mpr (radialTube_subset_unitBall (ha i) (hr0 i))]
  have hrhs : (∫⁻ _z in B, ENNReal.ofReal P) = ENNReal.ofReal P * volume B :=
    setLIntegral_const B (ENNReal.ofReal P)
  have hsum_lb :
      ENNReal.ofReal (∑ i : Fin m, w i * (r i ^ d / (16 * (8 : ℝ) ^ d))) * volume B ≤
        ∑ i : Fin m, ENNReal.ofReal (w i) * volume (radialTube (a i) (r i)) := by
    have hnn_term : ∀ i : Fin m, 0 ≤ w i * (r i ^ d / (16 * (8 : ℝ) ^ d)) := fun i =>
      mul_nonneg (hw i) (div_nonneg (pow_nonneg (le_of_lt (hr0 i)) d) (by positivity))
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hnn_term i), Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [ENNReal.ofReal_mul (hw i), mul_assoc]
    exact mul_le_mul_right (radialTube_volume_ge (ha i) (hr0 i) (hr1 i)) _
  have hcomb :
      ENNReal.ofReal (∑ i : Fin m, w i * (r i ^ d / (16 * (8 : ℝ) ^ d))) * volume B ≤
        ENNReal.ofReal P * volume B :=
    hsum_lb.trans (hlhs ▸ hrhs ▸ hint_le)
  have hvol_ne_zero : volume B ≠ 0 :=
    ne_of_gt (Metric.measure_ball_pos volume 0 zero_lt_one)
  have hvol_ne_top : volume B ≠ ⊤ :=
    ne_of_lt
      (MeasureTheory.measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin (d + 1)))) (r := 1))
  have hofReal_le :
      ENNReal.ofReal (∑ i : Fin m, w i * (r i ^ d / (16 * (8 : ℝ) ^ d))) ≤ ENNReal.ofReal P :=
    (ENNReal.mul_le_mul_iff_left hvol_ne_zero hvol_ne_top).mp hcomb
  have hreal : ∑ i : Fin m, w i * (r i ^ d / (16 * (8 : ℝ) ^ d)) ≤ P :=
    (ENNReal.ofReal_le_ofReal_iff hP).mp hofReal_le
  have hfact : ∑ i : Fin m, w i * (r i ^ d / (16 * (8 : ℝ) ^ d)) =
      (∑ i : Fin m, w i * (r i) ^ d) / (16 * (8 : ℝ) ^ d) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hfact, div_le_iff₀ (by positivity : (0 : ℝ) < 16 * (8 : ℝ) ^ d)] at hreal
  linarith

/-- Radial-cone ball packing bound (standard form):
`∑_i w_i * (min (ρ_i) 1)^d ≤ 32 * 16^d * P`. -/
theorem radialCone_weighted_cap_bound {d m : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin (d + 1))} (ha : ∀ i, ‖a i‖ = 1)
    {ρ : Fin m → ℝ} (hρ0 : ∀ i, 0 < ρ i)
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    {P : ℝ} (hP : 0 ≤ P)
    (hply : ∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
      (∑ i ∈ Finset.univ.filter (fun i => ‖q - a i‖ < ρ i), w i) ≤ P) :
    ∑ i : Fin m, w i * (min (ρ i) 1) ^ d ≤ 32 * (16 : ℝ) ^ d * P := by
  have h1 := radialCone_weighted_cap_bound_sharp ha hρ0 hw hP hply
  have hpow : (8 : ℝ) ^ d ≤ (16 : ℝ) ^ d :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) d
  have h2 : 16 * (8 : ℝ) ^ d * P ≤ 32 * (16 : ℝ) ^ d * P := by
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8) d]
  exact h1.trans h2

/-- Radial-cone ball packing bound for full cap radii `ρ_i ∈ (0, 2]`:
`∑_i w_i * ρ_i^d ≤ 32 * 32^d * P`. -/
theorem radialCone_weighted_cap_bound_full {d m : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin (d + 1))} (ha : ∀ i, ‖a i‖ = 1)
    {ρ : Fin m → ℝ} (hρ0 : ∀ i, 0 < ρ i) (hρ2 : ∀ i, ρ i ≤ 2)
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    {P : ℝ} (hP : 0 ≤ P)
    (hply : ∀ q : EuclideanSpace ℝ (Fin (d + 1)), ‖q‖ = 1 →
      (∑ i ∈ Finset.univ.filter (fun i => ‖q - a i‖ < ρ i), w i) ≤ P) :
    ∑ i : Fin m, w i * (ρ i) ^ d ≤ 32 * (32 : ℝ) ^ d * P := by
  have hstep : ∑ i : Fin m, w i * (ρ i) ^ d ≤
      (2 : ℝ) ^ d * ∑ i : Fin m, w i * (min (ρ i) 1) ^ d := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hle : ρ i ≤ 2 * min (ρ i) 1 := by
      rcases le_total (ρ i) 1 with h1 | h1
      · rw [min_eq_left h1]; linarith [hρ0 i]
      · rw [min_eq_right h1]; linarith [hρ2 i]
    have hpow : (ρ i) ^ d ≤ (2 * min (ρ i) 1) ^ d :=
      pow_le_pow_left₀ (le_of_lt (hρ0 i)) hle d
    rw [mul_pow] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (hw i)
    linarith [show (2 : ℝ) ^ d * (w i * (min (ρ i) 1) ^ d) =
      w i * ((2 : ℝ) ^ d * (min (ρ i) 1) ^ d) by ring]
  have h1 := radialCone_weighted_cap_bound ha hρ0 hw hP hply
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d)
  have hpow32 : (2 : ℝ) ^ d * (16 : ℝ) ^ d = (32 : ℝ) ^ d := by
    rw [← mul_pow]; norm_num
  have heq : (2 : ℝ) ^ d * (32 * (16 : ℝ) ^ d * P) = 32 * (32 : ℝ) ^ d * P := by
    rw [← hpow32]; ring
  linarith

end RadialConePacking

end Formalgo.Algorithms.DirectedSpectralCuts.Math
