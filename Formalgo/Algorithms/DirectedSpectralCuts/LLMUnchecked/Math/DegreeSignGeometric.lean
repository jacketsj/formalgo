import Mathlib
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.QOLReduction
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MixedSphereGraphs
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinorSeparators
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.DegreeSignRoundRisk

set_option linter.all false

/-!
# Jensen-Concavity Elimination of `√(log m)` for `d ≥ 3` Ball & 3D Mixed Ball–Sphere Graphs

This module combines the degree-sensitive larger-`ℓ` random-sign projection rounding bound
(`DegreeSignRoundRisk.lean`: `degreeSepPotential`, `DegreeSignRoundInput.accepts`,
`tDegreeSignRound`) with a sharp concavity/Jensen inequality for `g(x) = x^p · log(8 x)` on
`[1, ∞)` (`0 < p ≤ 2 / 3`):

1. **Concavity & Jensen (`concaveOn_rpow_mul_log`, `sum_rpow_mul_log_le`):**
   For every `p ∈ (0, 2 / 3]` (in particular `p = 2 / 3` and `p = 2 / d` for all `d ≥ 3`),
   `g(x) = x ^ p * Real.log (8 * x)` has second derivative
   `g''(x) = x ^ (p - 2) * (p * (p - 1) * Real.log (8 * x) + 2 * p - 1) ≤ x ^ (p - 2) * (2 p² - 1) < 0`
   on `[1, ∞)` (since `Real.log 8 = 3 Real.log 2 > 2` and `2 (2/3)² - 1 = -1/9 < 0`).
   Hence by Jensen's inequality, for any `x : Fin n → ℝ` with `∀ v, 1 ≤ x v` and `S = ∑ v, x v`
   (`1 ≤ n`):
   `∑ v, (x v) ^ p * Real.log (8 * x v) ≤ S ^ p * (n : ℝ) ^ (1 - p) * Real.log (8 * S / n)`.

2. **Cauchy–Schwarz on `degreeSepPotential` (`degreeSepPotential_le_degWeighted_jensen`):**
   For any `Γ : SimpleGraph (Fin n)` (`1 ≤ n`), `ℓ ≥ 0`, and `p ∈ (0, 2 / 3]`, with
   `D = ∑ u, ((deg Γ u : ℝ) + 1)` (= `2 m_undir + n`):
   `degreeSepPotential Γ ℓ ≤ √(∑ u, (deg u + 1)^(-p) ℓ(u)²) · D^(p/2) · n^((1 - p)/2) · √(log(8 D / n))`.

3. **Zero-`√(log m)` Geometric Corollaries (Word-RAM `tDegreeSignRound` & Unconditional Pure-Graph
   Existence):**
   - **All `d ≥ 3` ball graphs (`p = 2 / d`)**: separator size
     `O((2m + n)^{1/d} · n^{1 - 2/d} · √(log(8 (2m + n) / n)))` — ZERO `√(log m)` and ZERO
     `d`-dependence!
   - **Specifically `d = 3` ball graphs (`p = 2 / 3`)**: separator size
     `O((2m + n)^{1/3} · n^{1/3} · √(log(8 (2m + n) / n)))` — ZERO `√(log m)`!
   - **Unconditional `d = 3` mixed ball–sphere graphs (`IsMixedBallSphereGraph 3 Γ`, ZERO `L`,
     `p = 2 / 3`)**: separator size
     `O((2m + n)^{25/48} · n^{1/6} · √(log(8 (2m + n) / n)))` — ZERO `√(log m)` and ZERO `L`!
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Word
open BlockFlow.Word.DirectedSpectral

/-! ## 1. Concavity & Jensen Inequality for `x ↦ x^p * log(8 x)` on `[1, ∞)` -/

section JensenConcavity

/-- `Real.log 8 > 2` (since `log 8 = 3 log 2` and `log 2 > 0.6931471803`). -/
theorem two_lt_log_eight : (2 : ℝ) < Real.log 8 := by
  have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
  rw [h8, Real.log_pow]
  have hlog2 := Real.log_two_gt_d9
  norm_num at hlog2 ⊢
  linarith

/-- First derivative of `x ↦ x ^ p * Real.log (8 * x)` at `x > 0`. -/
theorem hasDerivAt_rpow_mul_log_eight (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t ^ p * Real.log (8 * t))
      (x ^ (p - 1) * (p * Real.log (8 * x) + 1)) x := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ p) (p * x ^ (p - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  have h2 : HasDerivAt (fun t : ℝ => Real.log (8 * t)) x⁻¹ x := by
    have hmul : HasDerivAt (fun t : ℝ => 8 * t) 8 x := by
      simpa using (hasDerivAt_id x).const_mul (8 : ℝ)
    have hlog := hmul.log (by positivity : (8 : ℝ) * x ≠ 0)
    refine hlog.congr_deriv ?_
    field_simp [ne_of_gt hx]
  have hprod := h1.mul h2
  refine hprod.congr_deriv ?_
  have hrpow : x ^ p * x⁻¹ = x ^ (p - 1) := by
    rw [← Real.rpow_neg_one x, ← Real.rpow_add hx, sub_eq_add_neg]
  linear_combination hrpow

/-- Second derivative of `x ↦ x ^ p * Real.log (8 * x)` at `x > 0`. -/
theorem hasDerivAt_deriv_rpow_mul_log_eight (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t ^ (p - 1) * (p * Real.log (8 * t) + 1))
      (x ^ (p - 2) * (p * (p - 1) * Real.log (8 * x) + 2 * p - 1)) x := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ (p - 1)) ((p - 1) * x ^ (p - 1 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  have h2 : HasDerivAt (fun t : ℝ => p * Real.log (8 * t) + 1) (p * x⁻¹) x := by
    have hmul : HasDerivAt (fun t : ℝ => 8 * t) 8 x := by
      simpa using (hasDerivAt_id x).const_mul (8 : ℝ)
    have hlog := hmul.log (by positivity : (8 : ℝ) * x ≠ 0)
    have hlog' : HasDerivAt (fun t : ℝ => Real.log (8 * t)) x⁻¹ x :=
      hlog.congr_deriv (by field_simp [ne_of_gt hx])
    simpa using (hlog'.const_mul p).add_const (1 : ℝ)
  have hprod := h1.mul h2
  refine hprod.congr_deriv ?_
  have hsub : p - 1 - 1 = p - 2 := by ring
  have hrpow : x ^ (p - 1) * x⁻¹ = x ^ (p - 2) := by
    rw [← Real.rpow_neg_one x, ← Real.rpow_add hx, show p - 1 + (-1 : ℝ) = p - 2 by ring]
  rw [hsub]
  linear_combination p * hrpow

/-- For every `p ∈ (0, 2 / 3]`, the function `x ↦ x ^ p * Real.log (8 * x)` is concave on
`[1, ∞)`. -/
theorem concaveOn_rpow_mul_log_eight {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 2 / 3) :
    ConcaveOn ℝ (Set.Ici (1 : ℝ)) (fun x : ℝ => x ^ p * Real.log (8 * x)) := by
  let g : ℝ → ℝ := fun x => x ^ p * Real.log (8 * x)
  let g' : ℝ → ℝ := fun x => x ^ (p - 1) * (p * Real.log (8 * x) + 1)
  have hg_cont : ContinuousOn g (Set.Ici (1 : ℝ)) := by
    refine ContinuousOn.mul ?_ ?_
    · exact ContinuousOn.rpow_const continuousOn_id fun x hx =>
        Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one hx))
    · refine ContinuousOn.log (continuousOn_const.mul continuousOn_id) fun x hx => ?_
      have hx1 : (1 : ℝ) ≤ x := hx
      positivity
  have hderiv_eq : Set.EqOn (deriv g) g' (Set.Ioi (1 : ℝ)) := fun x hx =>
    (hasDerivAt_rpow_mul_log_eight p (lt_trans zero_lt_one hx)).deriv
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Ici (1 : ℝ))) := by
    rw [interior_Ici]
    intro x hx
    exact (hasDerivAt_rpow_mul_log_eight p (lt_trans zero_lt_one hx)).differentiableAt.differentiableWithinAt
  have hg'_diff : DifferentiableOn ℝ (deriv g) (interior (Set.Ici (1 : ℝ))) := by
    rw [interior_Ici]
    have hdiff' : DifferentiableOn ℝ g' (Set.Ioi (1 : ℝ)) := fun x hx =>
      (hasDerivAt_deriv_rpow_mul_log_eight p (lt_trans zero_lt_one hx)).differentiableAt.differentiableWithinAt
    exact hdiff'.congr hderiv_eq
  refine concaveOn_of_deriv2_nonpos (convex_Ici (1 : ℝ)) hg_cont hg_diff hg'_diff ?_
  rw [interior_Ici]
  intro x hx
  have hx_pos : 0 < x := lt_trans zero_lt_one hx
  have hx_nhds : Set.Ioi (1 : ℝ) ∈ nhds x := isOpen_Ioi.mem_nhds hx
  have hev : deriv g =ᶠ[nhds x] g' := Filter.eventuallyEq_of_mem hx_nhds hderiv_eq
  have h2 : deriv (deriv g) x =
      x ^ (p - 2) * (p * (p - 1) * Real.log (8 * x) + 2 * p - 1) := by
    rw [hev.deriv_eq]
    exact (hasDerivAt_deriv_rpow_mul_log_eight p hx_pos).deriv
  change deriv (deriv g) x ≤ 0
  rw [h2]
  have hlog_ge : (2 : ℝ) ≤ Real.log (8 * x) := by
    have h8le : (8 : ℝ) ≤ 8 * x := by linarith [show (1 : ℝ) < x from hx]
    exact le_of_lt (lt_of_lt_of_le two_lt_log_eight (Real.log_le_log (by norm_num) h8le))
  have hcoeff_neg : p * (p - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hp0) (by linarith)
  have hterm : p * (p - 1) * Real.log (8 * x) ≤ p * (p - 1) * 2 :=
    mul_le_mul_of_nonpos_left hlog_ge hcoeff_neg
  have hquad : p * (p - 1) * 2 + 2 * p - 1 ≤ 0 := by nlinarith
  exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (le_of_lt hx_pos) _) (by linarith)

/-- **Jensen Concavity Bound (`sum_rpow_mul_log_le`)**:
for every `p ∈ (0, 2 / 3]`, `1 ≤ n`, and `x : Fin n → ℝ` with `∀ v, 1 ≤ x v` and `S = ∑ v, x v`:
`∑ v, (x v) ^ p * Real.log (8 * x v) ≤ S ^ p * (n : ℝ) ^ (1 - p) * Real.log (8 * S / n)`. -/
theorem sum_rpow_mul_log_le {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 2 / 3)
    (x : Fin n → ℝ) (hx : ∀ v : Fin n, 1 ≤ x v) :
    let S : ℝ := ∑ v : Fin n, x v
    ∑ v : Fin n, (x v) ^ p * Real.log (8 * x v) ≤
      S ^ p * (n : ℝ) ^ (1 - p) * Real.log (8 * S / (n : ℝ)) := by
  intro S
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hS_ge_n : (n : ℝ) ≤ S := by
    calc (n : ℝ) = ∑ _v : Fin n, (1 : ℝ) := by simp
      _ ≤ ∑ v : Fin n, x v := Finset.sum_le_sum fun v _ => hx v
  have hS_pos : 0 < S := lt_of_lt_of_le hn_pos hS_ge_n
  have hconc := concaveOn_rpow_mul_log_eight hp0 hp
  have hjensen := hconc.le_map_sum (t := Finset.univ)
    (w := fun _ : Fin n => (1 : ℝ) / (n : ℝ)) (p := x)
    (fun _ _ => div_nonneg zero_le_one (le_of_lt hn_pos))
    (by simp [ne_of_gt hn_pos])
    (fun v _ => hx v)
  simp only [smul_eq_mul] at hjensen
  have havg : ∑ v : Fin n, (1 : ℝ) / (n : ℝ) * x v = S / (n : ℝ) := by
    rw [← Finset.mul_sum, one_div_mul_eq_div]
  have hlhs : ∑ v : Fin n, (1 : ℝ) / (n : ℝ) * ((x v) ^ p * Real.log (8 * x v)) =
      (∑ v : Fin n, (x v) ^ p * Real.log (8 * x v)) / (n : ℝ) := by
    rw [← Finset.mul_sum, one_div_mul_eq_div]
  rw [havg, hlhs] at hjensen
  have hmul : ∑ v : Fin n, (x v) ^ p * Real.log (8 * x v) ≤
      (n : ℝ) * ((S / (n : ℝ)) ^ p * Real.log (8 * (S / (n : ℝ)))) :=
    (div_le_iff₀ hn_pos).mp hjensen |>.trans_eq (mul_comm _ _)
  have hrew : (n : ℝ) * ((S / (n : ℝ)) ^ p * Real.log (8 * (S / (n : ℝ)))) =
      S ^ p * (n : ℝ) ^ (1 - p) * Real.log (8 * S / (n : ℝ)) := by
    rw [Real.div_rpow (le_of_lt hS_pos) (le_of_lt hn_pos), ← mul_div_assoc]
    have hnp : (n : ℝ) * (S ^ p / (n : ℝ) ^ p) = S ^ p * (n : ℝ) ^ (1 - p) := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one]
      have hne : (n : ℝ) ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn_pos p)
      field_simp [hne]
    calc (n : ℝ) * (S ^ p / (n : ℝ) ^ p * Real.log (8 * S / (n : ℝ)))
        = ((n : ℝ) * (S ^ p / (n : ℝ) ^ p)) * Real.log (8 * S / (n : ℝ)) := by ring
      _ = S ^ p * (n : ℝ) ^ (1 - p) * Real.log (8 * S / (n : ℝ)) := by rw [hnp]
  exact hmul.trans_eq hrew

end JensenConcavity

/-! ## 2. Cauchy–Schwarz + Jensen Bound on `degreeSepPotential` and `∑ ℓ √(log(2 + deg))` -/

section PotentialBounds

/-- **Cauchy–Schwarz + Jensen Bound on Weighted `∑ u, ℓ(u) √(log(8 (deg(u) + 1)))`**:
for any `Γ : SimpleGraph (Fin n)` (`1 ≤ n`), `ℓ ≥ 0`, and `p ∈ (0, 2 / 3]`, with
`D = ∑ u, ((deg Γ u : ℝ) + 1)` and `E = ∑ u, ((deg Γ u : ℝ) + 1) ^ (-p) * (ℓ u) ^ 2`:
`∑ u, ℓ u * √(log(8 (deg u + 1))) ≤ √E · D^(p/2) · n^((1 - p)/2) · √(log(8 D / n))`. -/
theorem sum_ell_sqrt_log_eight_le {n : ℕ} (hn : 1 ≤ n) (Γ : SimpleGraph (Fin n))
    {ℓ : Fin n → ℝ} (hℓ : ∀ u : Fin n, 0 ≤ ℓ u)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 2 / 3) :
    let D : ℝ := ∑ u : Fin n, ((deg Γ u : ℝ) + 1)
    let E : ℝ := ∑ u : Fin n, ((deg Γ u : ℝ) + 1) ^ (-p) * (ℓ u) ^ 2
    ∑ u : Fin n, ℓ u * Real.sqrt (Real.log (8 * ((deg Γ u : ℝ) + 1))) ≤
      Real.sqrt E * D ^ (p / 2) * (n : ℝ) ^ ((1 - p) / 2) *
        Real.sqrt (Real.log (8 * D / (n : ℝ))) := by
  intro D E
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx1 : ∀ u : Fin n, (1 : ℝ) ≤ (deg Γ u : ℝ) + 1 := fun u => by
    linarith [Nat.cast_nonneg (α := ℝ) (deg Γ u)]
  have hD_ge_n : (n : ℝ) ≤ D := by
    calc (n : ℝ) = ∑ _u : Fin n, (1 : ℝ) := by simp
      _ ≤ ∑ u : Fin n, ((deg Γ u : ℝ) + 1) := Finset.sum_le_sum fun u _ => hx1 u
  have hD_pos : 0 < D := lt_of_lt_of_le hn_pos hD_ge_n
  have hlog_D_nn : 0 ≤ Real.log (8 * D / (n : ℝ)) :=
    Real.log_nonneg (by
      rw [le_div_iff₀ hn_pos]
      linarith)
  -- Factor each summand as `a u * b u` and apply Cauchy–Schwarz.
  let a : Fin n → ℝ := fun u => ((deg Γ u : ℝ) + 1) ^ (-p / 2) * ℓ u
  let b : Fin n → ℝ := fun u =>
    ((deg Γ u : ℝ) + 1) ^ (p / 2) * Real.sqrt (Real.log (8 * ((deg Γ u : ℝ) + 1)))
  have hfact : ∀ u : Fin n,
      ℓ u * Real.sqrt (Real.log (8 * ((deg Γ u : ℝ) + 1))) = a u * b u := by
    intro u
    have hpos : (0 : ℝ) < (deg Γ u : ℝ) + 1 := lt_of_lt_of_le zero_lt_one (hx1 u)
    have hcancel : ((deg Γ u : ℝ) + 1) ^ (-p / 2) * ((deg Γ u : ℝ) + 1) ^ (p / 2) = 1 := by
      rw [← Real.rpow_add hpos, show -p / 2 + p / 2 = 0 by ring, Real.rpow_zero]
    dsimp only [a, b]
    calc ℓ u * Real.sqrt (Real.log (8 * ((deg Γ u : ℝ) + 1)))
        = 1 * (ℓ u * Real.sqrt (Real.log (8 * ((deg Γ u : ℝ) + 1)))) := (one_mul _).symm
      _ = (((deg Γ u : ℝ) + 1) ^ (-p / 2) * ((deg Γ u : ℝ) + 1) ^ (p / 2)) *
            (ℓ u * Real.sqrt (Real.log (8 * ((deg Γ u : ℝ) + 1)))) := by rw [hcancel]
      _ = (((deg Γ u : ℝ) + 1) ^ (-p / 2) * ℓ u) *
            (((deg Γ u : ℝ) + 1) ^ (p / 2) * Real.sqrt (Real.log (8 * ((deg Γ u : ℝ) + 1)))) := by
          ring
  have ha_sq : ∀ u : Fin n, (a u) ^ 2 = ((deg Γ u : ℝ) + 1) ^ (-p) * (ℓ u) ^ 2 := fun u => by
    have hnn : (0 : ℝ) ≤ (deg Γ u : ℝ) + 1 := by linarith [hx1 u]
    dsimp only [a]
    rw [mul_pow, ← Real.rpow_natCast (((deg Γ u : ℝ) + 1) ^ (-p / 2)) 2, ← Real.rpow_mul hnn]
    congr 2; push_cast; ring
  have hb_sq : ∀ u : Fin n,
      (b u) ^ 2 = ((deg Γ u : ℝ) + 1) ^ p * Real.log (8 * ((deg Γ u : ℝ) + 1)) := fun u => by
    have hnn : (0 : ℝ) ≤ (deg Γ u : ℝ) + 1 := by linarith [hx1 u]
    have hlog_nn : 0 ≤ Real.log (8 * ((deg Γ u : ℝ) + 1)) :=
      Real.log_nonneg (by linarith [hx1 u])
    dsimp only [b]
    rw [mul_pow, Real.sq_sqrt hlog_nn,
      ← Real.rpow_natCast (((deg Γ u : ℝ) + 1) ^ (p / 2)) 2, ← Real.rpow_mul hnn]
    congr 2; push_cast; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) a b
  have hsum_a : ∑ u : Fin n, (a u) ^ 2 = E := Finset.sum_congr rfl fun u _ => ha_sq u
  have hsum_b : ∑ u : Fin n, (b u) ^ 2 =
      ∑ u : Fin n, ((deg Γ u : ℝ) + 1) ^ p * Real.log (8 * ((deg Γ u : ℝ) + 1)) :=
    Finset.sum_congr rfl fun u _ => hb_sq u
  have hjensen := sum_rpow_mul_log_le hn hp0 hp (fun u => (deg Γ u : ℝ) + 1) hx1
  have hE_nn : 0 ≤ E :=
    Finset.sum_nonneg fun u _ =>
      mul_nonneg (Real.rpow_nonneg (by linarith [hx1 u]) _) (sq_nonneg _)
  have hlhs_nn : 0 ≤ ∑ u : Fin n, a u * b u :=
    Finset.sum_nonneg fun u _ => by
      rw [← hfact u]
      exact mul_nonneg (hℓ u) (Real.sqrt_nonneg _)
  have hsq_le : (∑ u : Fin n, a u * b u) ^ 2 ≤
      E * (D ^ p * (n : ℝ) ^ (1 - p) * Real.log (8 * D / (n : ℝ))) := by
    rw [hsum_a, hsum_b] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left hjensen hE_nn)
  have hsqrt_le : ∑ u : Fin n, a u * b u ≤
      Real.sqrt (E * (D ^ p * (n : ℝ) ^ (1 - p) * Real.log (8 * D / (n : ℝ)))) := by
    rw [← Real.sqrt_sq hlhs_nn]
    exact Real.sqrt_le_sqrt hsq_le
  have hsqrt_eq :
      Real.sqrt (E * (D ^ p * (n : ℝ) ^ (1 - p) * Real.log (8 * D / (n : ℝ)))) =
        Real.sqrt E * D ^ (p / 2) * (n : ℝ) ^ ((1 - p) / 2) *
          Real.sqrt (Real.log (8 * D / (n : ℝ))) := by
    rw [Real.sqrt_mul hE_nn,
      Real.sqrt_mul (mul_nonneg (Real.rpow_nonneg (le_of_lt hD_pos) _)
        (Real.rpow_nonneg (le_of_lt hn_pos) _)),
      Real.sqrt_mul (Real.rpow_nonneg (le_of_lt hD_pos) _)]
    have hD_sqrt : Real.sqrt (D ^ p) = D ^ (p / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hD_pos)]; congr 1; ring
    have hn_sqrt : Real.sqrt ((n : ℝ) ^ (1 - p)) = (n : ℝ) ^ ((1 - p) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hn_pos)]; congr 1; ring
    rw [hD_sqrt, hn_sqrt]
    ring
  calc ∑ u : Fin n, ℓ u * Real.sqrt (Real.log (8 * ((deg Γ u : ℝ) + 1)))
      = ∑ u : Fin n, a u * b u := Finset.sum_congr rfl fun u _ => hfact u
    _ ≤ Real.sqrt (E * (D ^ p * (n : ℝ) ^ (1 - p) * Real.log (8 * D / (n : ℝ)))) := hsqrt_le
    _ = Real.sqrt E * D ^ (p / 2) * (n : ℝ) ^ ((1 - p) / 2) *
          Real.sqrt (Real.log (8 * D / (n : ℝ))) := hsqrt_eq

/-- **Cauchy–Schwarz + Jensen Bound on `degreeSepPotential`**:
`degreeSepPotential Γ ℓ ≤ √(∑ (deg+1)^(-p) ℓ²) · D^(p/2) · n^((1 - p)/2) · √(log(8 D / n))`
for every `p ∈ (0, 2 / 3]` and `1 ≤ n`. -/
theorem degreeSepPotential_le_degWeighted_jensen {n : ℕ} (hn : 1 ≤ n)
    (Γ : SimpleGraph (Fin n)) {ℓ : Fin n → ℝ} (hℓ : ∀ u : Fin n, 0 ≤ ℓ u)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 2 / 3) :
    let D : ℝ := ∑ u : Fin n, ((deg Γ u : ℝ) + 1)
    let E : ℝ := ∑ u : Fin n, ((deg Γ u : ℝ) + 1) ^ (-p) * (ℓ u) ^ 2
    degreeSepPotential Γ ℓ ≤
      Real.sqrt E * D ^ (p / 2) * (n : ℝ) ^ ((1 - p) / 2) *
        Real.sqrt (Real.log (8 * D / (n : ℝ))) := by
  intro D E
  have hpw : degreeSepPotential Γ ℓ ≤
      ∑ u : Fin n, ℓ u * Real.sqrt (Real.log (8 * ((deg Γ u : ℝ) + 1))) := by
    unfold degreeSepPotential
    refine Finset.sum_le_sum fun u _ => ?_
    refine (min_le_right _ _).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hℓ u)
    apply Real.sqrt_le_sqrt
    have hdeg : (degLe Γ ℓ u : ℝ) ≤ (deg Γ u : ℝ) := by
      exact_mod_cast degLe_le_deg Γ ℓ u
    have hpos : (0 : ℝ) < 2 * (degLe Γ ℓ u : ℝ) + 2 := by positivity
    have hle : 2 * (degLe Γ ℓ u : ℝ) + 2 ≤ 8 * ((deg Γ u : ℝ) + 1) := by linarith
    exact Real.log_le_log hpos hle
  exact hpw.trans (sum_ell_sqrt_log_eight_le hn Γ hℓ hp0 hp)

end PotentialBounds

/-! ## 3. Zero-`√(log m)` Corollaries for `DegreeSignRoundInput.accepts` & `tDegreeSignRound` -/

section WordRAMCorollaries

/-- Generic `DegreeSignRoundInput.accepts` separator bound under a degree-weighted length energy
bound `∑ u, (deg u + 1)^(-p) ℓ(u)² ≤ E` (`0 < p ≤ 2 / 3`): eliminates `√(log m)` in favor of
`√(log(8 D / n))` where `D = ∑ u, (deg u + 1) = 2 m_undir + n`. -/
theorem accepts_degreeSign_degWeighted_le (x : DegreeSignRoundInput) (y : Output)
    (hacc : DegreeSignRoundInput.accepts x y)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDirectedCutData.toDigraph Γ)
    {p E : ℝ} (hp0 : 0 < p) (hp : p ≤ 2 / 3)
    (hE : ∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1) ^ (-p) * (x.1.ellReal u) ^ 2 ≤ E) :
    let J := x.1.toDegreeRoundData
    let S := J.sepSet y.2.2.1
    let D : ℝ := ∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1)
    (S.card : ℝ) ≤
      1536 * Real.sqrt E * D ^ (p / 2) * (x.1.n : ℝ) ^ ((1 - p) / 2) *
        Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by
  dsimp only
  set J := x.1.toDegreeRoundData
  set S := J.sepSet y.2.2.1
  set D : ℝ := ∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1)
  have hJ : J.Valid Γ := x.2.toDegreeRoundData_valid hbi
  have hn1 : 1 ≤ x.1.n := by
    have := x.2.sr_valid.base.n_ge_two; omega
  have hℓ_nn : ∀ u : Fin x.1.n, 0 ≤ J.ellReal u := J.ellReal_nonneg
  have haccΓ := hacc hbi
  have hcard : (S.card : ℝ) ≤ 1536 * degreeSepPotential Γ J.ellReal := haccΓ.2.2.2.2.2
  have hpot := degreeSepPotential_le_degWeighted_jensen hn1 Γ hℓ_nn hp0 hp
  have hEll_eq : J.ellReal = x.1.ellReal := rfl
  have hsqrtE :
      Real.sqrt (∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1) ^ (-p) * (J.ellReal u) ^ 2) ≤
        Real.sqrt E :=
    Real.sqrt_le_sqrt (by simpa only [hEll_eq] using hE)
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun u _ => by positivity
  have hn_nn : (0 : ℝ) ≤ (x.1.n : ℝ) := Nat.cast_nonneg _
  have hfac_nn : 0 ≤ D ^ (p / 2) * (x.1.n : ℝ) ^ ((1 - p) / 2) *
      Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hD_nn _) (Real.rpow_nonneg hn_nn _))
      (Real.sqrt_nonneg _)
  have hmul :
      Real.sqrt (∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1) ^ (-p) * (J.ellReal u) ^ 2) *
          D ^ (p / 2) * (x.1.n : ℝ) ^ ((1 - p) / 2) *
          Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) ≤
        Real.sqrt E * D ^ (p / 2) * (x.1.n : ℝ) ^ ((1 - p) / 2) *
          Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by
    have h1 := mul_le_mul_of_nonneg_right hsqrtE hfac_nn
    linarith [show Real.sqrt (∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1) ^ (-p) * (J.ellReal u) ^ 2) *
          (D ^ (p / 2) * (x.1.n : ℝ) ^ ((1 - p) / 2) * Real.sqrt (Real.log (8 * D / (x.1.n : ℝ)))) =
        Real.sqrt (∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1) ^ (-p) * (J.ellReal u) ^ 2) *
          D ^ (p / 2) * (x.1.n : ℝ) ^ ((1 - p) / 2) *
          Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) by ring,
      show Real.sqrt E *
          (D ^ (p / 2) * (x.1.n : ℝ) ^ ((1 - p) / 2) * Real.sqrt (Real.log (8 * D / (x.1.n : ℝ)))) =
        Real.sqrt E * D ^ (p / 2) * (x.1.n : ℝ) ^ ((1 - p) / 2) *
          Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) by ring]
  have hstep := hcard.trans (mul_le_mul_of_nonneg_left (hpot.trans hmul) (by norm_num))
  linarith

/-- **Zero-`√(log m)` `d ≥ 3` Ball-Graph Separator Bound for `DegreeSignRoundInput.accepts`**
(`p = 2 / d`, ZERO `d`-dependence!): given dual vertex lengths with
`∑ u, (deg u + 1)^(-2/d) ℓ(u)² ≤ C_e · n^{1 - 2/d}` (matching `ballGraph_gamma_balanced_degWeighted_le`),
`tDegreeSignRound` returns a balanced vertex separator of size
`≤ 1536 √C_e · D^{1/d} · n^{1 - 2/d} · √(log(8 D / n))`. -/
theorem accepts_degreeSign_ballGraph_le (x : DegreeSignRoundInput) (y : Output)
    (hacc : DegreeSignRoundInput.accepts x y)
    {d : ℕ} (hd3 : 3 ≤ d)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDirectedCutData.toDigraph Γ)
    {C_e : ℝ} (hCe : 0 ≤ C_e)
    (hE : ∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1) ^ (-(2 : ℝ) / d) * (x.1.ellReal u) ^ 2 ≤
      C_e * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d)) :
    let J := x.1.toDegreeRoundData
    let S := J.sepSet y.2.2.1
    let D : ℝ := ∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1)
    (S.card : ℝ) ≤
      1536 * Real.sqrt C_e * D ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) *
        Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd3_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hp0 : (0 : ℝ) < (2 : ℝ) / (d : ℝ) := div_pos (by norm_num) hd_pos
  have hp : (2 : ℝ) / (d : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd3_r
  have hE' : ∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1) ^ (-((2 : ℝ) / (d : ℝ))) * (x.1.ellReal u) ^ 2 ≤
      C_e * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) := by
    convert hE using 2 with u; congr 2; ring
  have h := accepts_degreeSign_degWeighted_le x y hacc hbi hp0 hp hE'
  dsimp only at h ⊢
  set D : ℝ := ∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1)
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by
    have := x.2.sr_valid.base.n_ge_two; exact_mod_cast (by omega : 0 < x.1.n)
  have hsqrt_prod :
      Real.sqrt (C_e * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))) =
        Real.sqrt C_e * (x.1.n : ℝ) ^ ((1 - (2 : ℝ) / (d : ℝ)) / 2) := by
    rw [Real.sqrt_mul hCe]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hn_pos)]
    congr 1; ring
  have hpow_n :
      (x.1.n : ℝ) ^ ((1 - (2 : ℝ) / (d : ℝ)) / 2) *
          (x.1.n : ℝ) ^ ((1 - (2 : ℝ) / (d : ℝ)) / 2) =
        (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hpow_D : ((2 : ℝ) / (d : ℝ)) / 2 = (1 : ℝ) / (d : ℝ) := by ring
  rw [hsqrt_prod, hpow_D] at h
  refine h.trans_eq ?_
  calc 1536 * (Real.sqrt C_e * (x.1.n : ℝ) ^ ((1 - (2 : ℝ) / (d : ℝ)) / 2)) *
          D ^ ((1 : ℝ) / (d : ℝ)) * (x.1.n : ℝ) ^ ((1 - (2 : ℝ) / (d : ℝ)) / 2) *
          Real.sqrt (Real.log (8 * D / (x.1.n : ℝ)))
      = 1536 * Real.sqrt C_e * D ^ ((1 : ℝ) / (d : ℝ)) *
          ((x.1.n : ℝ) ^ ((1 - (2 : ℝ) / (d : ℝ)) / 2) *
            (x.1.n : ℝ) ^ ((1 - (2 : ℝ) / (d : ℝ)) / 2)) *
          Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by ring
    _ = 1536 * Real.sqrt C_e * D ^ ((1 : ℝ) / (d : ℝ)) *
          (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) *
          Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by rw [hpow_n]

/-- **Zero-`√(log m)` `d = 3` Ball-Graph Separator Bound for `DegreeSignRoundInput.accepts`**:
specialization of `accepts_degreeSign_ballGraph_le` at `d = 3`, giving
`|S| ≤ 1536 √C_e · D^{1/3} · n^{1/3} · √(log(8 D / n))` (ZERO `√(log m)`!). -/
theorem accepts_degreeSign_ballGraph3_le (x : DegreeSignRoundInput) (y : Output)
    (hacc : DegreeSignRoundInput.accepts x y)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDirectedCutData.toDigraph Γ)
    {C_e : ℝ} (hCe : 0 ≤ C_e)
    (hE : ∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1) ^ (-(2 : ℝ) / 3) * (x.1.ellReal u) ^ 2 ≤
      C_e * (x.1.n : ℝ) ^ ((1 : ℝ) / 3)) :
    let J := x.1.toDegreeRoundData
    let S := J.sepSet y.2.2.1
    let D : ℝ := ∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1)
    (S.card : ℝ) ≤
      1536 * Real.sqrt C_e * D ^ ((1 : ℝ) / 3) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) *
        Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by
  have h := accepts_degreeSign_ballGraph_le x y hacc (d := 3) le_rfl hbi hCe
    (by simpa only [Nat.cast_ofNat, show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num] using hE)
  simpa only [Nat.cast_ofNat, show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num] using h

/-- **Zero-`√(log m)`, Zero-`L` `d = 3` Mixed Ball–Sphere Separator Bound for
`DegreeSignRoundInput.accepts`**: given dual vertex lengths with
`∑ u, (deg u + 1)^(-2/3) ℓ(u)² ≤ C_e · D^{3/8}` (matching
`mixedBallSphere_unconditional_gamma3_twoThirds_le`), `tDegreeSignRound` returns a balanced vertex
separator of size `≤ 1536 √C_e · D^{25/48} · n^{1/6} · √(log(8 D / n))`. -/
theorem accepts_degreeSign_mixedBallSphere3_le (x : DegreeSignRoundInput) (y : Output)
    (hacc : DegreeSignRoundInput.accepts x y)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDirectedCutData.toDigraph Γ)
    {C_e : ℝ} (hCe : 0 ≤ C_e)
    (hE : ∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1) ^ (-(2 : ℝ) / 3) * (x.1.ellReal u) ^ 2 ≤
      C_e * (∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1)) ^ ((3 : ℝ) / 8)) :
    let J := x.1.toDegreeRoundData
    let S := J.sepSet y.2.2.1
    let D : ℝ := ∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1)
    (S.card : ℝ) ≤
      1536 * Real.sqrt C_e * D ^ ((25 : ℝ) / 48) * (x.1.n : ℝ) ^ ((1 : ℝ) / 6) *
        Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by
  have hE' : ∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1) ^ (-((2 : ℝ) / 3)) * (x.1.ellReal u) ^ 2 ≤
      C_e * (∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1)) ^ ((3 : ℝ) / 8) := by
    convert hE using 2 with u; congr 2; ring
  have h := accepts_degreeSign_degWeighted_le x y hacc hbi
    (p := 2 / 3) (by norm_num) le_rfl hE'
  dsimp only at h ⊢
  set D : ℝ := ∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1)
  have hD_pos : 0 < D := by
    have hn1 : 1 ≤ x.1.n := by have := x.2.sr_valid.base.n_ge_two; omega
    have h1 : (x.1.n : ℝ) ≤ D := by
      calc (x.1.n : ℝ) = ∑ _u : Fin x.1.n, (1 : ℝ) := by simp
        _ ≤ D := Finset.sum_le_sum fun u _ => by linarith [Nat.cast_nonneg (α := ℝ) (deg Γ u)]
    have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by exact_mod_cast (by omega : 0 < x.1.n)
    exact lt_of_lt_of_le hn_pos h1
  have hsqrt_prod :
      Real.sqrt (C_e * D ^ ((3 : ℝ) / 8)) = Real.sqrt C_e * D ^ ((3 : ℝ) / 16) := by
    rw [Real.sqrt_mul hCe]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hD_pos)]
    congr 1; norm_num
  have hpow_D : D ^ ((3 : ℝ) / 16) * D ^ (((2 : ℝ) / 3) / 2) = D ^ ((25 : ℝ) / 48) := by
    rw [← Real.rpow_add hD_pos]; congr 1; norm_num
  have hpow_n : ((1 : ℝ) - 2 / 3) / 2 = (1 : ℝ) / 6 := by norm_num
  rw [hsqrt_prod, hpow_n] at h
  refine h.trans_eq ?_
  calc 1536 * (Real.sqrt C_e * D ^ ((3 : ℝ) / 16)) * D ^ (((2 : ℝ) / 3) / 2) *
          (x.1.n : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt (Real.log (8 * D / (x.1.n : ℝ)))
      = 1536 * Real.sqrt C_e * (D ^ ((3 : ℝ) / 16) * D ^ (((2 : ℝ) / 3) / 2)) *
          (x.1.n : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by ring
    _ = 1536 * Real.sqrt C_e * D ^ ((25 : ℝ) / 48) * (x.1.n : ℝ) ^ ((1 : ℝ) / 6) *
          Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by rw [hpow_D]

/-- **Compiled Word-RAM `tDegreeSignRound` Corollary for ALL `d ≥ 3` Ball Graphs & Unconditional
`d = 3` Mixed Ball–Sphere Graphs (ZERO `√(log m)`!)**:
one compiled `Õ((n + m) · k)` Word-RAM algorithm simultaneously achieves:
1. For every `p ∈ (0, 2 / 3]` and degree-weighted energy `∑ (deg+1)^(-p) ℓ² ≤ E`:
   `|S| ≤ 1536 √E · D^{p/2} · n^{(1 - p)/2} · √(log(8 D / n))`;
2. For all `d ≥ 3` ball-graph degree-power lengths (`∑ (deg+1)^{-2/d} ℓ² ≤ C_e n^{1 - 2/d}`):
   `|S| ≤ 1536 √C_e · D^{1/d} · n^{1 - 2/d} · √(log(8 D / n))` (ZERO `√(log m)`, ZERO `d`-dep!);
3. For `d = 3` ball-graph lengths: `|S| ≤ 1536 √C_e · D^{1/3} · n^{1/3} · √(log(8 D / n))`;
4. For unconditional `d = 3` mixed ball–sphere lengths (`∑ (deg+1)^{-2/3} ℓ² ≤ C_e D^{3/8}`,
   ZERO `L`!): `|S| ≤ 1536 √C_e · D^{25/48} · n^{1/6} · √(log(8 D / n))`. -/
theorem tDegreeSignRound_geometric_zeroLogM (a : ℕ) :
    SolvesNearLinearMC DegreeSignRoundInput (fun x y =>
      DegreeSignRoundInput.accepts x y ∧
      ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDirectedCutData.toDigraph Γ →
        let J := x.1.toDegreeRoundData
        let S := J.sepSet y.2.2.1
        let D : ℝ := ∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1)
        (∀ {p E : ℝ}, 0 < p → p ≤ 2 / 3 →
          (∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1) ^ (-p) * (x.1.ellReal u) ^ 2 ≤ E) →
          (S.card : ℝ) ≤
            1536 * Real.sqrt E * D ^ (p / 2) * (x.1.n : ℝ) ^ ((1 - p) / 2) *
              Real.sqrt (Real.log (8 * D / (x.1.n : ℝ)))) ∧
        (∀ {d : ℕ}, 3 ≤ d → ∀ {C_e : ℝ}, 0 ≤ C_e →
          (∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1) ^ (-(2 : ℝ) / d) * (x.1.ellReal u) ^ 2 ≤
            C_e * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d)) →
          (S.card : ℝ) ≤
            1536 * Real.sqrt C_e * D ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) *
              Real.sqrt (Real.log (8 * D / (x.1.n : ℝ)))) ∧
        (∀ {C_e : ℝ}, 0 ≤ C_e →
          (∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1) ^ (-(2 : ℝ) / 3) * (x.1.ellReal u) ^ 2 ≤
            C_e * (x.1.n : ℝ) ^ ((1 : ℝ) / 3)) →
          (S.card : ℝ) ≤
            1536 * Real.sqrt C_e * D ^ ((1 : ℝ) / 3) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) *
              Real.sqrt (Real.log (8 * D / (x.1.n : ℝ)))) ∧
        (∀ {C_e : ℝ}, 0 ≤ C_e →
          (∑ u : Fin x.1.n, ((deg Γ u : ℝ) + 1) ^ (-(2 : ℝ) / 3) * (x.1.ellReal u) ^ 2 ≤
            C_e * D ^ ((3 : ℝ) / 8)) →
          (S.card : ℝ) ≤
            1536 * Real.sqrt C_e * D ^ ((25 : ℝ) / 48) * (x.1.n : ℝ) ^ ((1 : ℝ) / 6) *
              Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))))) a :=
  (tDegreeSignRound a).mono fun x y hacc =>
    ⟨hacc, fun hbi =>
      ⟨fun {_p} {_E} hp0 hp hE => accepts_degreeSign_degWeighted_le x y hacc hbi hp0 hp hE,
       fun {_d} hd3 {_Ce} hCe hE => accepts_degreeSign_ballGraph_le x y hacc hd3 hbi hCe hE,
       fun {_Ce} hCe hE => accepts_degreeSign_ballGraph3_le x y hacc hbi hCe hE,
       fun {_Ce} hCe hE => accepts_degreeSign_mixedBallSphere3_le x y hacc hbi hCe hE⟩⟩

end WordRAMCorollaries

/-! ## 4. Unconditional Pure-Graph Existence Corollaries (Zero `√(log m)`, Zero `ℓ` Hypothesis!) -/

section PureGraphExistence

open Classical in
/-- Helper: from `gammaKappa G π (vertexCostCapacities G w hw) (5/3) ≤ B` (for uniform `π`,
`4 ≤ n`, `w(u) = (deg u + 1)^(-p)` with `0 < p ≤ 2/3`, `0 < B`), there exists a balanced vertex
cut `S` with `3 / (5 * 33554432) ≤ min (π S) (π Sᶜ)` and boundary size
`≤ 1179648 * √B * D^(p/2) * n^((1 - p)/2) * √(log(8 D / n))` (ZERO `√(log m)`!). -/
theorem degWeighted_jensen_separator_exists_of_gamma_le {n m : ℕ} (hn : 4 ≤ n)
    {G : Digraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ))
    {p B : ℝ} (hp0 : 0 < p) (hp : p ≤ 2 / 3) (hB_pos : 0 < B)
    (hgam : gammaKappa G π
      (vertexCostCapacities G (fun v => ((deg Γ v : ℝ) + 1) ^ (-p))
        (fun v => Real.rpow_pos_of_pos (by positivity) _)) (5 / 3) ≤ B) :
    let D : ℝ := ∑ u : Fin n, ((deg Γ u : ℝ) + 1)
    ∃ S : Finset (Fin n),
      3 / (5 * 33554432 : ℝ) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      ((Finset.univ.filter (fun v : Fin n => v ∈ Sᶜ ∧ ∃ u ∈ S, Γ.Adj u v)).card : ℝ) ≤
        1179648 * Real.sqrt B * D ^ (p / 2) * (n : ℝ) ^ ((1 - p) / 2) *
          Real.sqrt (Real.log (8 * D / (n : ℝ))) := by
  intro D
  let w : Fin n → ℝ := fun v => ((deg Γ v : ℝ) + 1) ^ (-p)
  have hw : ∀ v : Fin n, 0 < w v := fun v => Real.rpow_pos_of_pos (by positivity) _
  let cap := vertexCostCapacities G w hw
  have hne_bal : ∃ f₀ : Fin n → Fin n → ℝ, IsBalanced π (5 / 3) f₀ := by
    refine (exists_isBalanced_iff π (by norm_num : (1 : ℝ) ≤ 5 / 3)).mpr ⟨by omega, fun v => ?_⟩
    rw [hπ v]
    have h1 : (1 : ℝ) / (n : ℝ) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
    linarith
  obtain ⟨f₀, hf₀⟩ := hne_bal
  have hSet_ne : { r : ℝ | ∃ f : Fin n → Fin n → ℝ,
      IsBalanced π (5 / 3) f ∧ r = embedCost G cap f }.Nonempty :=
    ⟨embedCost G cap f₀, f₀, hf₀, rfl⟩
  have hlt : gammaKappa G π cap (5 / 3) < (3 / 2 : ℝ) * B := by linarith
  obtain ⟨r, ⟨f, hf_bal, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hSet_ne hlt
  obtain ⟨ℓ, hℓ_nn, hℓ_lip, hℓ_energy, _⟩ :=
    dualVertexLengths_of_embedCost hbi hw f (le_of_lt hr_lt) (show (0 : ℝ) < B / 2 by linarith)
  have hE_le : ∑ u : Fin n, ((deg Γ u : ℝ) + 1) ^ (-p) * (ℓ u) ^ 2 ≤ 4 * B := by
    have h1 : 2 * ((3 / 2 : ℝ) * B + B / 2) = 4 * B := by ring
    linarith
  obtain ⟨S, hS_bal, hS_card, _⟩ :=
    vertexLength_rademacher_rounding_exists hbi π (by norm_num : (1 : ℝ) ≤ 5 / 3)
      hf_bal hℓ_nn hℓ_lip
  have hbal_eq : 1 / (33554432 * ((5 : ℝ) / 3)) = 3 / (5 * 33554432 : ℝ) := by norm_num
  rw [hbal_eq] at hS_bal
  refine ⟨S, hS_bal, ?_⟩
  -- Bound `L = ∑ ℓ √(log(2 + deg)) + √(5/3) ∑ ℓ ≤ 3 ∑ ℓ √(log(8(deg + 1)))`.
  have hsqrt53 : Real.sqrt (5 / 3 : ℝ) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hL_le :
      (∑ u : Fin n, ℓ u * Real.sqrt (Real.log (2 + (deg Γ u : ℝ)))) +
          Real.sqrt (5 / 3 : ℝ) * ∑ u : Fin n, ℓ u ≤
        3 * ∑ u : Fin n, ℓ u * Real.sqrt (Real.log (8 * ((deg Γ u : ℝ) + 1))) := by
    have h1 : ∑ u : Fin n, ℓ u * Real.sqrt (Real.log (2 + (deg Γ u : ℝ))) ≤
        ∑ u : Fin n, ℓ u * Real.sqrt (Real.log (8 * ((deg Γ u : ℝ) + 1))) := by
      refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (hℓ_nn u)
      apply Real.sqrt_le_sqrt
      exact Real.log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) (deg Γ u)])
    have h2 : ∑ u : Fin n, ℓ u ≤
        ∑ u : Fin n, ℓ u * Real.sqrt (Real.log (8 * ((deg Γ u : ℝ) + 1))) := by
      refine Finset.sum_le_sum fun u _ => ?_
      have hlog1 : (1 : ℝ) ≤ Real.log (8 * ((deg Γ u : ℝ) + 1)) := by
        have h8 : (8 : ℝ) ≤ 8 * ((deg Γ u : ℝ) + 1) := by
          linarith [Nat.cast_nonneg (α := ℝ) (deg Γ u)]
        linarith [two_lt_log_eight, Real.log_le_log (by norm_num) h8]
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (Real.log (8 * ((deg Γ u : ℝ) + 1))) := by
        calc (1 : ℝ) = Real.sqrt 1 := by simp
          _ ≤ Real.sqrt (Real.log (8 * ((deg Γ u : ℝ) + 1))) := Real.sqrt_le_sqrt hlog1
      calc ℓ u = ℓ u * 1 := (mul_one _).symm
        _ ≤ ℓ u * Real.sqrt (Real.log (8 * ((deg Γ u : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hsqrt1 (hℓ_nn u)
    have hsum_nn : 0 ≤ ∑ u : Fin n, ℓ u := Finset.sum_nonneg fun u _ => hℓ_nn u
    have hmul2 : Real.sqrt (5 / 3 : ℝ) * ∑ u : Fin n, ℓ u ≤ 2 * ∑ u : Fin n, ℓ u :=
      mul_le_mul_of_nonneg_right hsqrt53 hsum_nn
    linarith
  have hjensen := sum_ell_sqrt_log_eight_le (by omega : 1 ≤ n) Γ hℓ_nn hp0 hp
  have hsqrt4B : Real.sqrt (∑ u : Fin n, ((deg Γ u : ℝ) + 1) ^ (-p) * (ℓ u) ^ 2) ≤
      2 * Real.sqrt B := by
    calc Real.sqrt (∑ u : Fin n, ((deg Γ u : ℝ) + 1) ^ (-p) * (ℓ u) ^ 2)
        ≤ Real.sqrt (4 * B) := Real.sqrt_le_sqrt hE_le
      _ = 2 * Real.sqrt B := by
          rw [Real.sqrt_mul (by norm_num),
            show Real.sqrt (4 : ℝ) = 2 by
              rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun u _ => by positivity
  have hfac_nn : 0 ≤ D ^ (p / 2) * (n : ℝ) ^ ((1 - p) / 2) *
      Real.sqrt (Real.log (8 * D / (n : ℝ))) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hD_nn _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Real.sqrt_nonneg _)
  have hsum_bound :
      ∑ u : Fin n, ℓ u * Real.sqrt (Real.log (8 * ((deg Γ u : ℝ) + 1))) ≤
        2 * Real.sqrt B * D ^ (p / 2) * (n : ℝ) ^ ((1 - p) / 2) *
          Real.sqrt (Real.log (8 * D / (n : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_right hsqrt4B hfac_nn
    have h1 : Real.sqrt (∑ u : Fin n, ((deg Γ u : ℝ) + 1) ^ (-p) * (ℓ u) ^ 2) *
          (D ^ (p / 2) * (n : ℝ) ^ ((1 - p) / 2) * Real.sqrt (Real.log (8 * D / (n : ℝ)))) =
        Real.sqrt (∑ u : Fin n, ((deg Γ u : ℝ) + 1) ^ (-p) * (ℓ u) ^ 2) *
          D ^ (p / 2) * (n : ℝ) ^ ((1 - p) / 2) * Real.sqrt (Real.log (8 * D / (n : ℝ))) := by ring
    have h2 : (2 * Real.sqrt B) *
          (D ^ (p / 2) * (n : ℝ) ^ ((1 - p) / 2) * Real.sqrt (Real.log (8 * D / (n : ℝ)))) =
        2 * Real.sqrt B * D ^ (p / 2) * (n : ℝ) ^ ((1 - p) / 2) *
          Real.sqrt (Real.log (8 * D / (n : ℝ))) := by ring
    linarith
  have hconst : (196608 : ℝ) * (3 * (2 * Real.sqrt B * D ^ (p / 2) * (n : ℝ) ^ ((1 - p) / 2) *
        Real.sqrt (Real.log (8 * D / (n : ℝ))))) =
      1179648 * Real.sqrt B * D ^ (p / 2) * (n : ℝ) ^ ((1 - p) / 2) *
        Real.sqrt (Real.log (8 * D / (n : ℝ))) := by ring
  have hfinal := hS_card.trans (mul_le_mul_of_nonneg_left (hL_le.trans
    (mul_le_mul_of_nonneg_left hsum_bound (by norm_num))) (by norm_num))
  exact hfinal.trans_eq hconst

open Classical in
/-- **Unconditional Zero-`√(log m)`, Zero-`d`-Dependence Separator Existence for ALL `d ≥ 3`
Ball Graphs**: from `IsBallGraph d Γ` (`3 ≤ d`, `4 ≤ n`, NO ply bound!) ALONE, there exists a
constant-fraction balanced vertex cut `S` of boundary size
`≤ 1207959552 · D^{1/d} · n^{1 - 2/d} · √(log(8 D / n))` where `D = ∑ u, (deg u + 1) = 2m + n`. -/
theorem ballGraph_degreeSign_separator_exists {n m d : ℕ} (hn : 4 ≤ n) (hd3 : 3 ≤ d)
    {G : Digraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (hball : IsBallGraph d Γ) {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) :
    let D : ℝ := ∑ u : Fin n, ((deg Γ u : ℝ) + 1)
    ∃ S : Finset (Fin n),
      3 / (5 * 33554432 : ℝ) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      ((Finset.univ.filter (fun v : Fin n => v ∈ Sᶜ ∧ ∃ u ∈ S, Γ.Adj u v)).card : ℝ) ≤
        1207959552 * D ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) *
          Real.sqrt (Real.log (8 * D / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd3_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hp0 : (0 : ℝ) < (2 : ℝ) / (d : ℝ) := div_pos (by norm_num) hd_pos
  have hp : (2 : ℝ) / (d : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd3_r
  have hgam0 := ballGraph_gamma_balanced_degWeighted_le hn (by omega : 2 ≤ d) hbi hball hπ
  dsimp only at hgam0
  have hcap_eq :
      vertexCostCapacities G (fun v => ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / (d : ℝ))))
        (fun v => Real.rpow_pos_of_pos (by positivity) _) =
      vertexCostCapacities G (fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / (d : ℝ)))
        (fun v => Real.rpow_pos_of_pos (by positivity) _) := by
    simp only [vertexCostCapacities]; congr 1; funext v; congr 2; ring
  rw [← hcap_eq] at hgam0
  have hB_pos : 0 < 1048576 * (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hn_pos _)
  obtain ⟨S, hS_bal, hS_card⟩ :=
    degWeighted_jensen_separator_exists_of_gamma_le hn hbi hπ hp0 hp hB_pos hgam0
  refine ⟨S, hS_bal, hS_card.trans_eq ?_⟩
  set D : ℝ := ∑ u : Fin n, ((deg Γ u : ℝ) + 1)
  have hsqrtB :
      Real.sqrt (1048576 * (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))) =
        1024 * (n : ℝ) ^ ((1 - (2 : ℝ) / (d : ℝ)) / 2) := by
    rw [Real.sqrt_mul (by norm_num),
      show Real.sqrt (1048576 : ℝ) = 1024 by
        rw [show (1048576 : ℝ) = (1024 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hn_pos)]
    congr 2; ring
  have hpow_n :
      (n : ℝ) ^ ((1 - (2 : ℝ) / (d : ℝ)) / 2) * (n : ℝ) ^ ((1 - (2 : ℝ) / (d : ℝ)) / 2) =
        (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hpow_D : ((2 : ℝ) / (d : ℝ)) / 2 = (1 : ℝ) / (d : ℝ) := by ring
  rw [hsqrtB, hpow_D]
  calc 1179648 * (1024 * (n : ℝ) ^ ((1 - (2 : ℝ) / (d : ℝ)) / 2)) *
          D ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ ((1 - (2 : ℝ) / (d : ℝ)) / 2) *
          Real.sqrt (Real.log (8 * D / (n : ℝ)))
      = 1207959552 * D ^ ((1 : ℝ) / (d : ℝ)) *
          ((n : ℝ) ^ ((1 - (2 : ℝ) / (d : ℝ)) / 2) * (n : ℝ) ^ ((1 - (2 : ℝ) / (d : ℝ)) / 2)) *
          Real.sqrt (Real.log (8 * D / (n : ℝ))) := by ring
    _ = 1207959552 * D ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)) *
          Real.sqrt (Real.log (8 * D / (n : ℝ))) := by rw [hpow_n]

open Classical in
/-- **Unconditional Zero-`√(log m)` `d = 3` Ball-Graph Separator Existence**:
specialization of `ballGraph_degreeSign_separator_exists` at `d = 3`, giving
`|∂⁺ S| ≤ 1207959552 · D^{1/3} · n^{1/3} · √(log(8 D / n))`. -/
theorem ballGraph3_degreeSign_separator_exists {n m : ℕ} (hn : 4 ≤ n)
    {G : Digraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (hball : IsBallGraph 3 Γ) {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) :
    let D : ℝ := ∑ u : Fin n, ((deg Γ u : ℝ) + 1)
    ∃ S : Finset (Fin n),
      3 / (5 * 33554432 : ℝ) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      ((Finset.univ.filter (fun v : Fin n => v ∈ Sᶜ ∧ ∃ u ∈ S, Γ.Adj u v)).card : ℝ) ≤
        1207959552 * D ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) *
          Real.sqrt (Real.log (8 * D / (n : ℝ))) := by
  have h := ballGraph_degreeSign_separator_exists hn (d := 3) le_rfl hbi hball hπ
  simpa only [Nat.cast_ofNat, show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num] using h

open Classical in
/-- **Unconditional Zero-`√(log m)`, Zero-`L` `d = 3` Mixed Ball–Sphere Separator Existence**:
from `IsMixedBallSphereGraph 3 Γ` (`4 ≤ n`, NO nesting bound `L`, NO ply bound!) ALONE, there
exists a constant-fraction balanced vertex cut `S` of boundary size
`≤ 1179648 √33554432 · D^{25/48} · n^{1/6} · √(log(8 D / n))`
(with `1179648 √33554432 ≤ 6833700864`). -/
theorem mixedBallSphere3_unconditional_degreeSign_separator_exists {n m : ℕ} (hn : 4 ≤ n)
    {G : Digraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (hmix : IsMixedBallSphereGraph 3 Γ) {π : ProbMeasure n}
    (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) :
    let D : ℝ := ∑ u : Fin n, ((deg Γ u : ℝ) + 1)
    ∃ S : Finset (Fin n),
      3 / (5 * 33554432 : ℝ) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      ((Finset.univ.filter (fun v : Fin n => v ∈ Sᶜ ∧ ∃ u ∈ S, Γ.Adj u v)).card : ℝ) ≤
        6833700864 * D ^ ((25 : ℝ) / 48) * (n : ℝ) ^ ((1 : ℝ) / 6) *
          Real.sqrt (Real.log (8 * D / (n : ℝ))) := by
  set D : ℝ := ∑ u : Fin n, ((deg Γ u : ℝ) + 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hD_pos : 0 < D := by
    have h1 : (n : ℝ) ≤ D := by
      calc (n : ℝ) = ∑ _u : Fin n, (1 : ℝ) := by simp
        _ ≤ D := Finset.sum_le_sum fun u _ => by linarith [Nat.cast_nonneg (α := ℝ) (deg Γ u)]
    exact lt_of_lt_of_le hn_pos h1
  have hgam0 := mixedBallSphere_unconditional_gamma3_twoThirds_le hn hbi hmix hπ
  dsimp only at hgam0
  have hcap_eq :
      vertexCostCapacities G (fun v => ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)))
        (fun v => Real.rpow_pos_of_pos (by positivity) _) =
      vertexCostCapacities G (fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / 3))
        (fun v => Real.rpow_pos_of_pos (by positivity) _) := by
    simp only [vertexCostCapacities]; congr 1; funext v; congr 2; ring
  rw [← hcap_eq] at hgam0
  have hB_pos : 0 < 33554432 * D ^ ((3 : ℝ) / 8) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hD_pos _)
  obtain ⟨S, hS_bal, hS_card⟩ :=
    degWeighted_jensen_separator_exists_of_gamma_le hn hbi hπ
      (p := 2 / 3) (by norm_num) le_rfl hB_pos hgam0
  refine ⟨S, hS_bal, hS_card.trans ?_⟩
  have hsqrtB :
      Real.sqrt (33554432 * D ^ ((3 : ℝ) / 8)) =
        Real.sqrt 33554432 * D ^ ((3 : ℝ) / 16) := by
    rw [Real.sqrt_mul (by norm_num)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hD_pos)]
    congr 1; norm_num
  have hpow_D : D ^ ((3 : ℝ) / 16) * D ^ (((2 : ℝ) / 3) / 2) = D ^ ((25 : ℝ) / 48) := by
    rw [← Real.rpow_add hD_pos]; congr 1; norm_num
  have hpow_n : ((1 : ℝ) - 2 / 3) / 2 = (1 : ℝ) / 6 := by norm_num
  have hconst_le : (1179648 : ℝ) * Real.sqrt 33554432 ≤ 6833700864 := by
    have hsq : Real.sqrt 33554432 ≤ 5793 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hfac_nn : 0 ≤ D ^ ((25 : ℝ) / 48) * (n : ℝ) ^ ((1 : ℝ) / 6) *
      Real.sqrt (Real.log (8 * D / (n : ℝ))) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hD_pos) _)
      (Real.rpow_nonneg (le_of_lt hn_pos) _)) (Real.sqrt_nonneg _)
  rw [hsqrtB, hpow_n]
  calc 1179648 * (Real.sqrt 33554432 * D ^ ((3 : ℝ) / 16)) * D ^ (((2 : ℝ) / 3) / 2) *
          (n : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt (Real.log (8 * D / (n : ℝ)))
      = (1179648 * Real.sqrt 33554432) *
          ((D ^ ((3 : ℝ) / 16) * D ^ (((2 : ℝ) / 3) / 2)) *
            (n : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt (Real.log (8 * D / (n : ℝ)))) := by ring
    _ = (1179648 * Real.sqrt 33554432) *
          (D ^ ((25 : ℝ) / 48) * (n : ℝ) ^ ((1 : ℝ) / 6) *
            Real.sqrt (Real.log (8 * D / (n : ℝ)))) := by rw [hpow_D]
    _ ≤ 6833700864 * (D ^ ((25 : ℝ) / 48) * (n : ℝ) ^ ((1 : ℝ) / 6) *
          Real.sqrt (Real.log (8 * D / (n : ℝ)))) :=
        mul_le_mul_of_nonneg_right hconst_le hfac_nn
    _ = 6833700864 * D ^ ((25 : ℝ) / 48) * (n : ℝ) ^ ((1 : ℝ) / 6) *
          Real.sqrt (Real.log (8 * D / (n : ℝ))) := by ring

end PureGraphExistence

end Formalgo.Algorithms.DirectedSpectralCuts.Math
