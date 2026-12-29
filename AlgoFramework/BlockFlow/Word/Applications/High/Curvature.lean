import BlockFlow.Applications.Circuit.Curvature
import BlockFlow.Applications.Scaling.SmoothClip.Curvature
import BlockFlow.Applications.Scaling.SmoothClip.StartBound
import BlockFlow.Applications.Scaling.SmoothClip.SearchContract
import BlockFlow.Applications.Scaling.Search.Optimum
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.WordSpec

/-!
# Curvature, scaling, interiorization, and approximate-evaluation bisection for `THigh`

Pure mathematical lemmas supporting `THigh` (`BlockFlow/Word/Applications/High/`):
1. `circuit_pow_curvature` and `circuit_smoothClip_curvature`: for any safe convex circuit `c`
   of formal degree `≤ deg`, `c.cost ^ p` and `SmoothClip.cost c.cost p r` satisfy
   `CurvatureBound (2 * p * deg)`.
2. `highSubU`, `highSubEps`, `highSubDelta`: exact integer rescaling of a `HighData` network
   preserving every real datum, setting `ε_sub = ε / 2`, `δ_sub = ε / 64`, `U_sub / eps_sub = 2 * U / eps`,
   and bounding `SmoothClip.total p r (values startFlow) ≤ U_sub` for all `r ≥ lo / (2 * U)`.
3. `interiorize_good`: convex combination `(1 - t) * y + t * startFlow` with
   `t = 1 / (64 * U_sub * U)` preserves feasibility, enforces strictly positive group loads
   (`∈ posOrthant`), and increases `SmoothClip.total` by at most `ε / 64`.
4. `approx_bisect_sound` and `approx_bisect_initial`: unconditional relative `(1 + ε)OPT`
   soundness and initial-bracket completeness using approximate `1/16`-relative evaluations
   of `SmoothClip.total` on a fixed integer bisection grid `r_den = 2 * U * 2 ^ S`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.High

open BlockFlow BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Scaling BlockFlow.Applications.Scaling.SmoothClip
open BlockFlow.Applications.Scaling.Search BlockFlow.Gen.Curvature
open Formalgo.Algorithms.BlockConvexFlow.Word

/-! ## 1. Curvature of `c.cost ^ p` and `SmoothClip.cost c.cost p r` -/

/-- For a safe convex circuit `c` of formal degree `≤ deg`, `c.cost ^ p` has curvature bound
`L = 2 * p * deg`. -/
theorem circuit_pow_curvature {J p deg : ℕ} (c : Circuit J) (hs : c.SafeAtZero)
    (hc : ConvexOn ℝ (Nonneg J) c.cost) (hp : 1 ≤ p)
    (hdeg : c.formalDegree ≤ deg) (hdeg1 : 1 ≤ deg) :
    CurvatureBound (2 * ((p * deg : ℕ) : ℝ)) (fun x => c.cost x ^ p) := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hdR : (1 : ℝ) ≤ deg := by exact_mod_cast hdeg1
  have hL : (1 : ℝ) ≤ 2 * ((p * deg : ℕ) : ℝ) := by
    push_cast
    nlinarith
  apply CurvatureBound.of_smooth
  refine ⟨hL, ((c.contDiffOn_cost hs).mono posOrthant_subset_nonneg).pow p,
    fun x hx => pow_nonneg (c.nonneg hs (posOrthant_subset_nonneg hx)) p, ?_, ?_⟩
  · -- Convexity of `c.cost ^ p` on `posOrthant`
    have hpow_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ p) :=
      convexOn_pow p
    have hmono : MonotoneOn (fun t : ℝ => t ^ p) (Set.Ici (0 : ℝ)) := by
      intro a ha b hb hab
      exact pow_le_pow_left₀ ha hab p
    have hc_pos : ConvexOn ℝ posOrthant c.cost :=
      hc.subset posOrthant_subset_nonneg posOrthant_convex
    refine ⟨posOrthant_convex, fun x hx y hy a b ha hb hab => ?_⟩
    have hfx : 0 ≤ c.cost x := c.nonneg hs (posOrthant_subset_nonneg hx)
    have hfy : 0 ≤ c.cost y := c.nonneg hs (posOrthant_subset_nonneg hy)
    have hconv_step : c.cost (a • x + b • y) ≤ a * c.cost x + b * c.cost y :=
      hc_pos.2 hx hy ha hb hab
    have h1 := hmono (c.nonneg hs (posOrthant_subset_nonneg (posOrthant_convex hx hy ha hb hab)))
      (add_nonneg (mul_nonneg ha hfx) (mul_nonneg hb hfy)) hconv_step
    exact h1.trans (hpow_conv.2 hfx hfy ha hb hab)
  · intro x hx h hh
    let u : ℝ → ℝ := fun s => c.cost (x + s • h)
    have hzero : x + (0 : ℝ) • h ∈ posOrthant := by simpa using hx
    have hu : ContDiffAt ℝ 2 u 0 :=
      contDiffAt_line c.cost x h 0
        (((c.contDiffOn_cost hs).mono posOrthant_subset_nonneg).contDiffAt
          (posOrthant_isOpen.mem_nhds hzero))
    have hjet := c.dag.jet_bounds x h hs hx hh c.out
    have hu0 : u 0 = c.cost x := by simp [u]
    have hu0_nn : 0 ≤ u 0 := by rw [hu0]; exact c.nonneg hs (posOrthant_subset_nonneg hx)
    have hfirst : |deriv u 0| ≤ (c.formalDegree : ℝ) * u 0 := by
      have h1 := hjet.first_le
      change |deriv u 0| ≤ (c.formalDegree : ℝ) * c.cost (x + (0 : ℝ) • h) at h1
      simpa only [zero_smul, add_zero, hu0] using h1
    have hsecond : |iteratedDeriv 2 u 0| ≤ 2 * (c.formalDegree : ℝ) ^ 2 * u 0 := by
      have h2 := hjet.second_le
      change |iteratedDeriv 2 u 0| ≤ 2 * (c.formalDegree : ℝ) ^ 2 * c.cost (x + (0 : ℝ) • h) at h2
      simpa only [zero_smul, add_zero, hu0] using h2
    have hfirst_le : (deriv u 0) ^ 2 ≤ ((c.formalDegree : ℝ) * u 0) ^ 2 := by
      have habs : |deriv u 0| ^ 2 ≤ ((c.formalDegree : ℝ) * u 0) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hfirst 2
      simpa [sq_abs] using habs
    have hsec_le : iteratedDeriv 2 u 0 ≤ 2 * (c.formalDegree : ℝ) ^ 2 * u 0 :=
      (abs_le.mp hsecond).2
    have hform := SmoothClip.power_second_formula u hu p
    change iteratedDeriv 2 (fun s => u s ^ p) 0 ≤ (2 * ((p * deg : ℕ) : ℝ)) ^ 2 * (c.cost x ^ p)
    rw [hform, ← hu0]
    have ht1 : (p : ℝ) * u 0 ^ (p - 1) * iteratedDeriv 2 u 0 ≤
        2 * (p : ℝ) * (c.formalDegree : ℝ) ^ 2 * u 0 ^ p := by
      have hmul := mul_le_mul_of_nonneg_left hsec_le
        (mul_nonneg (Nat.cast_nonneg p) (pow_nonneg hu0_nn (p - 1)))
      have hpow : u 0 ^ (p - 1) * u 0 = u 0 ^ p := by
        cases p with
        | zero => omega
        | succ k => simp [pow_succ]
      calc (p : ℝ) * u 0 ^ (p - 1) * iteratedDeriv 2 u 0
          ≤ (p : ℝ) * u 0 ^ (p - 1) * (2 * (c.formalDegree : ℝ) ^ 2 * u 0) := hmul
        _ = 2 * (p : ℝ) * (c.formalDegree : ℝ) ^ 2 * (u 0 ^ (p - 1) * u 0) := by ring
        _ = 2 * (p : ℝ) * (c.formalDegree : ℝ) ^ 2 * u 0 ^ p := by rw [hpow]
    have ht2 : coef p * u 0 ^ (p - 2) * (deriv u 0) ^ 2 ≤
        coef p * (c.formalDegree : ℝ) ^ 2 * u 0 ^ p := by
      rcases Nat.eq_or_lt_of_le hp with rfl | hp2
      · simp [coef]
      · have hmul := mul_le_mul_of_nonneg_left hfirst_le
          (mul_nonneg (coef_nonneg p) (pow_nonneg hu0_nn (p - 2)))
        have hpow : u 0 ^ (p - 2) * u 0 ^ 2 = u 0 ^ p := by
          rw [← pow_add, show p - 2 + 2 = p by omega]
        calc coef p * u 0 ^ (p - 2) * (deriv u 0) ^ 2
            ≤ coef p * u 0 ^ (p - 2) * ((c.formalDegree : ℝ) * u 0) ^ 2 := hmul
          _ = coef p * (c.formalDegree : ℝ) ^ 2 * (u 0 ^ (p - 2) * u 0 ^ 2) := by ring
          _ = coef p * (c.formalDegree : ℝ) ^ 2 * u 0 ^ p := by rw [hpow]
    have hdeg_le : (c.formalDegree : ℝ) ≤ deg := by exact_mod_cast hdeg
    have hdeg_sq : (c.formalDegree : ℝ) ^ 2 ≤ (deg : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hdeg_le 2
    have hcoef_le : 2 * (p : ℝ) + coef p ≤ 4 * (p : ℝ) ^ 2 := by
      rw [coef_eq]
      nlinarith
    have hcomb : (2 * (p : ℝ) + coef p) * (c.formalDegree : ℝ) ^ 2 ≤
        (2 * ((p * deg : ℕ) : ℝ)) ^ 2 := by
      push_cast
      have h1 : (2 * (p : ℝ) + coef p) * (c.formalDegree : ℝ) ^ 2 ≤
          (4 * (p : ℝ) ^ 2) * (deg : ℝ) ^ 2 :=
        mul_le_mul hcoef_le hdeg_sq (sq_nonneg _) (by positivity)
      linarith
    have hfinal := mul_le_mul_of_nonneg_right hcomb (pow_nonneg hu0_nn p)
    linarith

/-- Quadratic-clipped circuit block cost satisfies `CurvatureBound (2 * p * deg)`. -/
theorem circuit_smoothClip_curvature {J p deg : ℕ} {r : ℝ} (c : Circuit J) (hs : c.SafeAtZero)
    (hc : ConvexOn ℝ (Nonneg J) c.cost) (hp : 1 ≤ p) (hr : 0 < r)
    (hdeg : c.formalDegree ≤ deg) (hdeg1 : 1 ≤ deg) :
    CurvatureBound (2 * ((p * deg : ℕ) : ℝ)) (SmoothClip.cost c.cost p r) :=
  SmoothClip.cost_curvature hp hr (fun _ hx => c.nonneg hs hx) hc (c.contDiffOn_cost hs)
    (circuit_pow_curvature c hs hc hp hdeg hdeg1)

/-! ## 2. Subproblem scaling and starting-cost bound -/

/-- Polynomial multiplier bounding `SmoothClip.total` at `startFlow` for all `r ≥ lo / (2 * U)`. -/
def highScaleMult (d : HighData) : ℕ :=
  d.K * (1 + d.p * (2 * d.U ^ 2) + d.p ^ 2 * (2 * d.U ^ 2) ^ 2) + 1

def highSubU (d : HighData) : ℕ := 64 * highScaleMult d * d.U
def highSubEps (d : HighData) : ℕ := 32 * highScaleMult d * d.eps
def highSubDelta (d : HighData) : ℕ := highScaleMult d * d.eps

theorem highScaleMult_pos (d : HighData) : 1 ≤ highScaleMult d := by
  unfold highScaleMult; omega

theorem highSubU_eq (d : HighData) : highSubU d = 64 * highScaleMult d * d.U := rfl

theorem highSubEps_div (d : HighData) (hU : 0 < d.U) :
    (highSubEps d : ℝ) / (highSubU d : ℝ) = d.ε / 2 := by
  unfold highSubEps highSubU NetData.ε
  have hU' : (d.U : ℝ) ≠ 0 := by positivity
  have hM' : (highScaleMult d : ℝ) ≠ 0 := by
    have := highScaleMult_pos d; positivity
  push_cast
  field_simp [hU', hM']
  ring

theorem highSubDelta_div (d : HighData) (hU : 0 < d.U) :
    (highSubDelta d : ℝ) / (highSubU d : ℝ) = d.ε / 64 := by
  unfold highSubDelta highSubU NetData.ε
  have hU' : (d.U : ℝ) ≠ 0 := by positivity
  have hM' : (highScaleMult d : ℝ) ≠ 0 := by
    have := highScaleMult_pos d; positivity
  push_cast
  field_simp [hU', hM']

theorem highSubU_div_eps (d : HighData) :
    highSubU d / highSubEps d = 2 * d.U / d.eps := by
  unfold highSubU highSubEps
  have hM : 0 < 32 * highScaleMult d := by
    have := highScaleMult_pos d; omega
  have hnum : 64 * highScaleMult d * d.U = (32 * highScaleMult d) * (2 * d.U) := by ring
  have hden : 32 * highScaleMult d * d.eps = (32 * highScaleMult d) * d.eps := by ring
  rw [hnum, hden, Nat.mul_div_mul_left _ _ hM]

/-- For every feasible flow `f`, block values `d.values f B` are nonnegative. -/
theorem high_values_nonneg (x : HighInput) {f : Fin x.1.m → ℝ} (hf : x.1.toNetData.Feasible f)
    (B : Fin x.1.K) : 0 ≤ x.1.values f B := by
  apply (x.1.cost B).nonneg
  intro j
  apply Finset.sum_nonneg
  intro e _
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) x.2.shape.net.U_pos.le)
    (sub_nonneg.mpr (hf.1 e).1)

/-- The starting flow of `x : HighInput` is feasible. -/
theorem high_start_feasible (x : HighInput) : x.1.toNetData.Feasible x.1.startFlow := by
  refine ⟨fun e => ?_, fun v => ?_⟩
  · have hi := x.2.shape.net.interior e
    have hU := x.2.shape.net.U_pos
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hi.1.le) hU.le,
      div_le_div_of_nonneg_right (by exact_mod_cast hi.2.le) hU.le⟩
  · change x.1.toNetData.graph.inflow (fun e => (x.1.start e : ℝ) / x.1.U) v =
      (x.1.demand v : ℝ) / x.1.U
    have hbal := x.2.shape.net.balance v
    unfold Digraph.inflow at hbal ⊢
    have hcast : (((∑ e, ((if x.1.toNetData.graph.head e = v then x.1.start e else 0) -
        (if x.1.toNetData.graph.tail e = v then x.1.start e else 0))) : ℤ) : ℝ) =
        (x.1.demand v : ℝ) := by exact_mod_cast hbal
    rw [← hcast, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp <;> ring

/-- At any scale `r ≥ lo / (2 * U)`, the quadratic-clipped total at `startFlow` is at most
`highSubU x.1`. -/
theorem high_start_total_le (x : HighInput) {r : ℝ}
    (hr : (x.1.lo : ℝ) / (2 * (x.1.U : ℝ)) ≤ r) :
    SmoothClip.total x.1.p r (x.1.values x.1.startFlow) ≤ (highSubU x.1 : ℝ) := by
  have hU : (0 : ℝ) < x.1.U := x.2.shape.net.U_pos
  have hlo : (1 : ℝ) ≤ x.1.lo := by exact_mod_cast x.2.lo_pos
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hr_lb : 1 / (2 * (x.1.U : ℝ)) ≤ r :=
    (div_le_div_of_nonneg_right hlo (by positivity)).trans hr
  have hbound : ∀ B : Fin x.1.K, x.1.values x.1.startFlow B / r ≤ 2 * (x.1.U : ℝ) ^ 2 := by
    intro B
    rw [div_le_iff₀ hr_pos]
    have hsv := x.2.start_value B
    have h1 : (x.1.U : ℝ) = (2 * (x.1.U : ℝ) ^ 2) * (1 / (2 * (x.1.U : ℝ))) := by
      field_simp [hU.ne']
    calc x.1.values x.1.startFlow B
        ≤ (x.1.U : ℝ) := hsv
      _ = (2 * (x.1.U : ℝ) ^ 2) * (1 / (2 * (x.1.U : ℝ))) := h1
      _ ≤ (2 * (x.1.U : ℝ) ^ 2) * r := mul_le_mul_of_nonneg_left hr_lb (by positivity)
  have hgrow := SmoothClip.total_growth x.1.p hr_pos (by positivity : (0 : ℝ) ≤ 2 * (x.1.U : ℝ) ^ 2)
    (fun B => high_values_nonneg x (high_start_feasible x) B) hbound
  have hcoef : coef x.1.p / 2 ≤ (x.1.p : ℝ) ^ 2 := by
    rw [coef_eq]
    have hp0 : (0 : ℝ) ≤ x.1.p := Nat.cast_nonneg _
    nlinarith
  have hM_le : (Fintype.card (Fin x.1.K) : ℝ) *
      (1 + (x.1.p : ℝ) * (2 * (x.1.U : ℝ) ^ 2) + coef x.1.p / 2 * (2 * (x.1.U : ℝ) ^ 2) ^ 2) ≤
      (highScaleMult x.1 : ℝ) := by
    simp only [Fintype.card_fin, highScaleMult]
    push_cast
    have h1 : coef x.1.p / 2 * (2 * (x.1.U : ℝ) ^ 2) ^ 2 ≤
        (x.1.p : ℝ) ^ 2 * (2 * (x.1.U : ℝ) ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    have hK0 : (0 : ℝ) ≤ x.1.K := Nat.cast_nonneg _
    nlinarith
  have hMU : (highScaleMult x.1 : ℝ) ≤ (highSubU x.1 : ℝ) := by
    unfold highSubU
    have hU1 : (1 : ℝ) ≤ x.1.U := by exact_mod_cast (le_trans x.2.shape.net.eps_pos x.2.shape.net.eps_le)
    push_cast
    nlinarith
  exact hgrow.trans (hM_le.trans hMU)

/-! ## 3. Scale bounds from `HighData.Valid.bracket` -/

/-- `HighData.Valid.bracket` yields `Scaling.Search.ScaleBounds` for `[lo / U, hi / U]`. -/
theorem scaleBounds_of_high (x : HighInput) :
    ScaleBounds x.1.toNetData.Feasible x.1.values x.1.p
      ((x.1.lo : ℝ) / x.1.U) ((x.1.hi : ℝ) / x.1.U) := by
  have hU : (0 : ℝ) < x.1.U := x.2.shape.net.U_pos
  have hlo_pos : 0 < (x.1.lo : ℝ) / x.1.U :=
    div_pos (by exact_mod_cast x.2.lo_pos) hU
  have hbr := x.2.bracket
  have hlu : (x.1.lo : ℝ) / x.1.U ≤ (x.1.hi : ℝ) / x.1.U := hbr.1.trans hbr.2
  have hp_pos : (0 : ℝ) < x.1.p := by exact_mod_cast (show 0 < x.1.p by have := x.2.exponent; omega)
  have hS_nn : 0 ≤ sInf (costSet x.1.toNetData.Feasible x.1.values x.1.p) := by
    apply Real.sInf_nonneg
    rintro c ⟨z, hz, rfl⟩
    exact Finset.sum_nonneg fun B _ => pow_nonneg (high_values_nonneg x hz B) _
  have hrpow : (sInf (costSet x.1.toNetData.Feasible x.1.values x.1.p) ^ (1 / (x.1.p : ℝ))) ^ x.1.p =
      sInf (costSet x.1.toNetData.Feasible x.1.values x.1.p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  refine ScaleBounds.of_inf hlo_pos hlu (fun z hz B => high_values_nonneg x hz B)
    ⟨x.1.startFlow, high_start_feasible x⟩ ?_ ?_
  · rw [← hrpow]
    exact pow_le_pow_left₀ hlo_pos.le hbr.1 x.1.p
  · rw [← hrpow]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hS_nn _) hbr.2 x.1.p

/-! ## 4. Interiorization `(1 - t) * y + t * startFlow` -/

/-- Exact integer denominator for interiorization: `T_int = 64 * highSubU d * d.U`. -/
def interiorDenom (d : HighData) : ℕ := 64 * highSubU d * d.U

theorem interiorDenom_pos (x : HighInput) : 0 < interiorDenom x.1 := by
  unfold interiorDenom highSubU
  have := highScaleMult_pos x.1
  have := le_trans x.2.shape.net.eps_pos x.2.shape.net.eps_le
  positivity

/-- Convex combination `(1 - 1 / T_int) * y + (1 / T_int) * startFlow`. -/
noncomputable def interiorFlow (d : HighData) (y : Fin d.m → ℝ) : Fin d.m → ℝ :=
  let t : ℝ := 1 / (interiorDenom d : ℝ)
  fun e => (1 - t) * y e + t * d.startFlow e

/-- Interiorizing any feasible flow preserves feasibility, makes all group loads strictly
positive (`∈ posOrthant`), and increases `SmoothClip.total` by at most `ε / 64`. -/
theorem interiorize_good (x : HighInput) {r : ℝ}
    (hr : (x.1.lo : ℝ) / (2 * (x.1.U : ℝ)) ≤ r)
    {y : Fin x.1.m → ℝ} (hy : x.1.toNetData.Feasible y) :
    x.1.toNetData.Feasible (interiorFlow x.1 y) ∧
    (∀ j : Fin x.1.J, 0 < x.1.load (interiorFlow x.1 y) j) ∧
    SmoothClip.total x.1.p r (x.1.values (interiorFlow x.1 y)) ≤
      SmoothClip.total x.1.p r (x.1.values y) + x.1.ε / 64 := by
  have hT_pos : (0 : ℝ) < interiorDenom x.1 := by exact_mod_cast interiorDenom_pos x
  have hT_ge1 : (1 : ℝ) ≤ interiorDenom x.1 := by exact_mod_cast interiorDenom_pos x
  set t : ℝ := 1 / (interiorDenom x.1 : ℝ)
  have ht_pos : 0 < t := by positivity
  have ht_le1 : t ≤ 1 := by
    dsimp only [t]
    rw [div_le_one hT_pos]
    exact hT_ge1
  have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht_le1
  have hU : (0 : ℝ) < x.1.U := x.2.shape.net.U_pos
  have hlo : (1 : ℝ) ≤ x.1.lo := by exact_mod_cast x.2.lo_pos
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hst := high_start_feasible x
  have hfeas : x.1.toNetData.Feasible (interiorFlow x.1 y) := by
    refine ⟨fun e => ?_, fun v => ?_⟩
    · have hy_e := hy.1 e
      have hs_e := hst.1 e
      change x.1.val (x.1.lower e) ≤ (1 - t) * y e + t * x.1.startFlow e ∧
        (1 - t) * y e + t * x.1.startFlow e ≤ x.1.val (x.1.upper e)
      constructor <;> nlinarith
    · change x.1.toNetData.graph.inflow (fun e => (1 - t) * y e + t * x.1.startFlow e) v =
        x.1.val (x.1.demand v)
      have hlin : x.1.toNetData.graph.inflow (fun e => (1 - t) * y e + t * x.1.startFlow e) v =
          (1 - t) * x.1.toNetData.graph.inflow y v + t * x.1.toNetData.graph.inflow x.1.startFlow v := by
        unfold Digraph.inflow
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring
      rw [hlin, hy.2 v, hst.2 v]
      ring
  have hload_comb : x.1.load (interiorFlow x.1 y) =
      (1 - t) • x.1.load y + t • x.1.load x.1.startFlow := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, CircData.load, interiorFlow]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  have hpos_load : ∀ j : Fin x.1.J, 0 < x.1.load (interiorFlow x.1 y) j := by
    intro j
    obtain ⟨e0, he0⟩ := x.2.shape.onto j
    have hcoeff_pos : 0 < (x.1.coeff e0 : ℝ) / x.1.U :=
      div_pos (by exact_mod_cast x.2.shape.coeff_pos e0) hU
    have hst_gt : x.1.val (x.1.lower e0) < x.1.startFlow e0 :=
      div_lt_div_of_pos_right (by exact_mod_cast (x.2.shape.net.interior e0).1) hU
    have hterm_pos : 0 < (x.1.coeff e0 : ℝ) / x.1.U * (interiorFlow x.1 y e0 - x.1.val (x.1.lower e0)) := by
      have hdiff : 0 < interiorFlow x.1 y e0 - x.1.val (x.1.lower e0) := by
        have hy_lo := (hy.1 e0).1
        change 0 < (1 - t) * y e0 + t * x.1.startFlow e0 - x.1.val (x.1.lower e0)
        nlinarith
      exact mul_pos hcoeff_pos hdiff
    have hall_nn : ∀ e ∈ Finset.univ.filter (fun e => x.1.group e = j),
        0 ≤ (x.1.coeff e : ℝ) / x.1.U * (interiorFlow x.1 y e - x.1.val (x.1.lower e)) := by
      intro e _
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hU.le) (sub_nonneg.mpr (hfeas.1 e).1)
    have hmem : e0 ∈ Finset.univ.filter (fun e => x.1.group e = j) := by simp [he0]
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hall_nn hmem)
  have htot : SmoothClip.total x.1.p r (x.1.values (interiorFlow x.1 y)) ≤
      SmoothClip.total x.1.p r (x.1.values y) + x.1.ε / 64 := by
    have hload_y_nn : x.1.load y ∈ Nonneg x.1.J := fun j =>
      Finset.sum_nonneg fun e _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) hU.le)
        (sub_nonneg.mpr (hy.1 e).1)
    have hload_s_nn : x.1.load x.1.startFlow ∈ Nonneg x.1.J := fun j =>
      Finset.sum_nonneg fun e _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) hU.le)
        (sub_nonneg.mpr (hst.1 e).1)
    have hconv_sum : SmoothClip.total x.1.p r (x.1.values (interiorFlow x.1 y)) ≤
        (1 - t) * SmoothClip.total x.1.p r (x.1.values y) +
        t * SmoothClip.total x.1.p r (x.1.values x.1.startFlow) := by
      unfold SmoothClip.total
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun B _ => ?_
      have hconvB : ConvexOn ℝ (Nonneg x.1.J) (SmoothClip.cost (x.1.cost B).circuit.cost x.1.p r) :=
        SmoothClip.cost_convex x.1.p hr_pos (fun _ hx => (x.1.cost B).nonneg hx) (x.1.cost B).convex
      have hB := hconvB.2 hload_y_nn hload_s_nn h1mt ht_pos.le (by ring)
      simpa only [CircData.values, hload_comb, SmoothClip.cost, SmoothClip.normalized, smul_eq_mul] using hB
    have htot_y_nn : 0 ≤ SmoothClip.total x.1.p r (x.1.values y) :=
      Finset.sum_nonneg fun B _ => SmoothClip.nonneg x.1.p (div_nonneg (high_values_nonneg x hy B) hr_pos.le)
    have h1 : (1 - t) * SmoothClip.total x.1.p r (x.1.values y) ≤ SmoothClip.total x.1.p r (x.1.values y) := by
      nlinarith
    have hst_tot := high_start_total_le x hr
    have h2 : t * SmoothClip.total x.1.p r (x.1.values x.1.startFlow) ≤ x.1.ε / 64 := by
      have hmul := mul_le_mul_of_nonneg_left hst_tot ht_pos.le
      refine hmul.trans ?_
      dsimp only [t]
      unfold interiorDenom NetData.ε
      have hsubU_pos : (0 : ℝ) < highSubU x.1 := by
        unfold highSubU
        have hM : (1 : ℝ) ≤ highScaleMult x.1 := by exact_mod_cast highScaleMult_pos x.1
        push_cast
        positivity
      have heps1 : (1 : ℝ) ≤ x.1.eps := by exact_mod_cast x.2.shape.net.eps_pos
      push_cast
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hcancel : (x.1.eps : ℝ) / x.1.U * (64 * (highSubU x.1 : ℝ) * x.1.U) =
          (x.1.eps : ℝ) * (64 * (highSubU x.1 : ℝ)) := by
        field_simp [hU.ne']
      rw [hcancel]
      nlinarith
    linarith
  exact ⟨hfeas, hpos_load, htot⟩

/-! ## 5. Approximate-evaluation bisection soundness & completeness -/

/-- Quadratic-clipped optimality guarantee at `(ε / 2, ε / 32)` (as produced by Stage 2 +
interiorization). -/
def ApproxGood (x : HighInput) (r : ℝ) (y : Fin x.1.m → ℝ) : Prop :=
  x.1.toNetData.Feasible y ∧
    ∀ g, x.1.toNetData.Feasible g →
      SmoothClip.total x.1.p r (x.1.values y) ≤
        (1 + x.1.ε / 2) * SmoothClip.total x.1.p r (x.1.values g) + x.1.ε / 32

/-- Relative `1 / 16` accuracy for an approximate evaluation `v` of `SmoothClip.total`. -/
def TotalApprox (x : HighInput) (r : ℝ) (y : Fin x.1.m → ℝ) (v : ℝ) : Prop :=
  |v - SmoothClip.total x.1.p r (x.1.values y)| ≤
    (1 / 16 : ℝ) * SmoothClip.total x.1.p r (x.1.values y)

/-- **Unconditional Stage 2 soundness:** two nearby scales `a, b` with `b / a ≤ 1 + 1 / (2p)`,
`ApproxGood` candidates `y_a, y_b`, and `1/16`-accurate evaluations satisfying `v_a > 1/2`
and `v_b ≤ 1/2` certify purely relative `(1 + ε)OPT` for `y_b`. -/
theorem approx_bisect_sound (x : HighInput) {a b v_a v_b : ℝ}
    {y_a y_b : Fin x.1.m → ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hnear : b / a ≤ 1 + 1 / (2 * (x.1.p : ℝ)))
    (hga : ApproxGood x a y_a) (hgb : ApproxGood x b y_b)
    (hva : TotalApprox x a y_a v_a) (hvb : TotalApprox x b y_b v_b)
    (hrej : 1 / 2 < v_a) (hacc : v_b ≤ 1 / 2) :
    ∀ g, x.1.toNetData.Feasible g →
      ∑ B, x.1.values y_b B ^ x.1.p ≤ (1 + x.1.ε) * ∑ B, x.1.values g B ^ x.1.p := by
  have he0 : 0 ≤ x.1.ε := div_nonneg (Nat.cast_nonneg _) x.2.shape.net.U_pos.le
  have he1 : x.1.ε ≤ 1 := (div_le_one x.2.shape.net.U_pos).mpr (by exact_mod_cast x.2.shape.net.eps_le)
  have htot_a_lb : 8 / 17 < SmoothClip.total x.1.p a (x.1.values y_a) := by
    have h1 := (abs_le.mp hva).2
    linarith
  have htot_b_ub : SmoothClip.total x.1.p b (x.1.values y_b) ≤ 8 / 15 := by
    have h1 := (abs_le.mp hvb).1
    linarith
  intro g hg
  have ha_pow : a ^ x.1.p < 4 * Scaling.energy x.1.p (x.1.values g) := by
    by_contra! hle
    have hrat : Scaling.energy x.1.p (x.1.values g) / a ^ x.1.p ≤ 1 / 4 := by
      rw [div_le_iff₀ (pow_pos ha _)]
      linarith
    have hcomp := (hga.2 g hg).trans (add_le_add
      (mul_le_mul_of_nonneg_left (SmoothClip.total_le_energy x.1.p a (x.1.values g))
        (by linarith : (0 : ℝ) ≤ 1 + x.1.ε / 2)) le_rfl)
    have hcomp2 := hcomp.trans (add_le_add
      (mul_le_mul_of_nonneg_left hrat (by linarith : (0 : ℝ) ≤ 1 + x.1.ε / 2)) le_rfl)
    linarith
  have hb_pow : b ^ x.1.p ≤ 8 * Scaling.energy x.1.p (x.1.values g) := by
    linarith only [Scaling.nearby ha hb x.2.exponent hnear, ha_pow]
  have htrial_b : Scaling.trial x.1.p b (x.1.values y_b) < 1 :=
    (SmoothClip.trial_le_total x.1.p b (x.1.values y_b)).trans_lt (by linarith)
  have hexact := Scaling.accepted_exact hb (high_values_nonneg x hgb.1) htrial_b
  have hcomp_b : Scaling.energy x.1.p (x.1.values y_b) / b ^ x.1.p ≤
      (1 + x.1.ε / 2) * (Scaling.energy x.1.p (x.1.values g) / b ^ x.1.p) + x.1.ε / 32 := by
    rw [← hexact]
    exact (SmoothClip.trial_le_total x.1.p b (x.1.values y_b)).trans
      ((hgb.2 g hg).trans (add_le_add
        (mul_le_mul_of_nonneg_left (SmoothClip.total_le_energy x.1.p b (x.1.values g))
          (by linarith : (0 : ℝ) ≤ 1 + x.1.ε / 2)) le_rfl))
  have hmul := mul_le_mul_of_nonneg_right hcomp_b (pow_nonneg hb.le x.1.p)
  have hbp_ne : b ^ x.1.p ≠ 0 := (pow_pos hb x.1.p).ne'
  have hmul' : Scaling.energy x.1.p (x.1.values y_b) ≤
      (1 + x.1.ε / 2) * Scaling.energy x.1.p (x.1.values g) + x.1.ε / 32 * b ^ x.1.p := by
    have h1 : Scaling.energy x.1.p (x.1.values y_b) / b ^ x.1.p * b ^ x.1.p =
        Scaling.energy x.1.p (x.1.values y_b) := div_mul_cancel₀ _ hbp_ne
    have h2 : ((1 + x.1.ε / 2) * (Scaling.energy x.1.p (x.1.values g) / b ^ x.1.p) + x.1.ε / 32) * b ^ x.1.p =
        (1 + x.1.ε / 2) * Scaling.energy x.1.p (x.1.values g) + x.1.ε / 32 * b ^ x.1.p := by
      field_simp [hbp_ne]
    linarith
  change Scaling.energy x.1.p (x.1.values y_b) ≤ (1 + x.1.ε) * Scaling.energy x.1.p (x.1.values g)
  have he_nn : 0 ≤ x.1.ε * Scaling.energy x.1.p (x.1.values g) :=
    mul_nonneg he0 (Finset.sum_nonneg fun B _ => pow_nonneg (high_values_nonneg x hg B) _)
  nlinarith [mul_le_mul_of_nonneg_left hb_pow he0]

/-- At `a_0 = lo / (2 * U)`, any `ApproxGood` candidate has `1/16`-approximate evaluation `> 1/2`. -/
theorem approx_bisect_reject_initial (x : HighInput) {y : Fin x.1.m → ℝ} {v : ℝ}
    (hg : ApproxGood x ((x.1.lo : ℝ) / (2 * (x.1.U : ℝ))) y)
    (hv : TotalApprox x ((x.1.lo : ℝ) / (2 * (x.1.U : ℝ))) y v) :
    1 / 2 < v := by
  have hsb := scaleBounds_of_high x
  have hU : (0 : ℝ) < x.1.U := x.2.shape.net.U_pos
  have ha_eq : (x.1.lo : ℝ) / (2 * (x.1.U : ℝ)) = ((x.1.lo : ℝ) / x.1.U) / 2 := by ring
  have ha_pos : 0 < (x.1.lo : ℝ) / (2 * (x.1.U : ℝ)) := by
    rw [ha_eq]; linarith [hsb.lower_pos]
  have htot_ge1 : 1 ≤ SmoothClip.total x.1.p ((x.1.lo : ℝ) / (2 * (x.1.U : ℝ))) (x.1.values y) := by
    by_contra! hlt
    have htr : Scaling.trial x.1.p ((x.1.lo : ℝ) / (2 * (x.1.U : ℝ))) (x.1.values y) < 1 :=
      (SmoothClip.trial_le_total _ _ _).trans_lt hlt
    have hex := Scaling.accepted_exact ha_pos (high_values_nonneg x hg.1) htr
    have hlb := hsb.lower_bound y hg.1
    rw [ha_eq] at htr hex
    have hpow_ge : 2 * (((x.1.lo : ℝ) / x.1.U) / 2) ^ x.1.p ≤ ((x.1.lo : ℝ) / x.1.U) ^ x.1.p := by
      rw [div_pow, mul_div_assoc', div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)]
      have h2p : (2 : ℝ) ≤ 2 ^ x.1.p := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) x.2.exponent
      have hpos_p : 0 < ((x.1.lo : ℝ) / x.1.U) ^ x.1.p := pow_pos hsb.lower_pos _
      nlinarith
    have htr_lt : Scaling.energy x.1.p (x.1.values y) < (((x.1.lo : ℝ) / x.1.U) / 2) ^ x.1.p := by
      rw [hex, div_lt_one (pow_pos (by linarith [hsb.lower_pos]) _)] at htr
      exact htr
    have hpos_ha : 0 < (((x.1.lo : ℝ) / x.1.U) / 2) ^ x.1.p := pow_pos (by linarith [hsb.lower_pos]) _
    linarith
  have h1 := (abs_le.mp hv).1
  linarith

/-- At `b_0 = 4 * hi / U`, any `ApproxGood` candidate has `1/16`-approximate evaluation `≤ 1/2`. -/
theorem approx_bisect_accept_initial (x : HighInput) {y : Fin x.1.m → ℝ} {v : ℝ}
    (hg : ApproxGood x (4 * ((x.1.hi : ℝ) / x.1.U)) y)
    (hv : TotalApprox x (4 * ((x.1.hi : ℝ) / x.1.U)) y v) :
    v ≤ 1 / 2 := by
  have hsb := scaleBounds_of_high x
  have he0 : 0 ≤ x.1.ε := div_nonneg (Nat.cast_nonneg _) x.2.shape.net.U_pos.le
  have he1 : x.1.ε ≤ 1 := (div_le_one x.2.shape.net.U_pos).mpr (by exact_mod_cast x.2.shape.net.eps_le)
  obtain ⟨z, hz, hzu⟩ := hsb.upper_witness
  have hu : 0 < (x.1.hi : ℝ) / x.1.U := hsb.lower_pos.trans_le hsb.order
  have hr : 0 < 4 * ((x.1.hi : ℝ) / x.1.U) := by positivity
  have hp4 : (4 : ℝ) ≤ 4 ^ x.1.p := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) x.2.exponent
  have hfour : 4 * ((x.1.hi : ℝ) / x.1.U) ^ x.1.p ≤ (4 * ((x.1.hi : ℝ) / x.1.U)) ^ x.1.p := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hp4 (pow_nonneg hu.le _)
  have htot_z : SmoothClip.total x.1.p (4 * ((x.1.hi : ℝ) / x.1.U)) (x.1.values z) ≤ 9 / 32 := by
    refine (SmoothClip.total_le_energy _ _ _).trans ?_
    rw [div_le_iff₀ (pow_pos hr _)]
    linarith
  have htot_y : SmoothClip.total x.1.p (4 * ((x.1.hi : ℝ) / x.1.U)) (x.1.values y) ≤ 29 / 64 := by
    have h := (hg.2 z hz).trans (add_le_add
      (mul_le_mul_of_nonneg_left htot_z (by linarith : (0 : ℝ) ≤ 1 + x.1.ε / 2)) le_rfl)
    linarith
  have h1 := (abs_le.mp hv).2
  linarith

/-! ## 6. Exact integer bisection grid -/

/-- Number of bisection halvings on the exact integer grid `r_den = 2 * U * 2 ^ S`. -/
def highBisectSteps (d : HighData) : ℕ :=
  Nat.clog 2 (32 * d.hi * d.p + 1) + 1

theorem highBisectPow_le (d : HighData) :
    2 ^ highBisectSteps d ≤ 128 * d.hi * d.p + 4 := by
  unfold highBisectSteps
  rw [pow_succ]
  have hclog : 2 ^ Nat.clog 2 (32 * d.hi * d.p + 1) ≤ 2 * (32 * d.hi * d.p + 1) := by
    set n := 32 * d.hi * d.p + 1
    cases hc : Nat.clog 2 n with
    | zero => simp; omega
    | succ k =>
      have hlt : 2 ^ k < n := by
        have h := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega : k < Nat.clog 2 n)
        exact h
      rw [pow_succ]
      omega
  have hmul4 : 4 * (32 * d.hi * d.p) = 128 * d.hi * d.p := by ring
  omega

/-- After `S = highBisectSteps d` exact halvings of `[lo * 2^S, 8 * hi * 2^S]`,
any interval `[a_num, b_num]` with `lo * 2^S ≤ a_num ≤ b_num` and
`b_num - a_num ≤ 8 * hi` satisfies `2 * p * (b_num - a_num) ≤ a_num`. -/
theorem highBisect_final_ratio (d : HighData) (hlo : 1 ≤ d.lo) (_hp : 1 ≤ d.p)
    {a_num b_num : ℕ}
    (ha_lo : d.lo * 2 ^ highBisectSteps d ≤ a_num)
    (hdiff : b_num - a_num ≤ 8 * d.hi) :
    2 * d.p * (b_num - a_num) ≤ a_num := by
  have hpow : 32 * d.hi * d.p + 1 ≤ 2 ^ highBisectSteps d := by
    unfold highBisectSteps
    have h1 : 32 * d.hi * d.p + 1 ≤ 2 ^ Nat.clog 2 (32 * d.hi * d.p + 1) :=
      Nat.le_pow_clog (by decide) _
    have h2 : 2 ^ Nat.clog 2 (32 * d.hi * d.p + 1) ≤ 2 ^ (Nat.clog 2 (32 * d.hi * d.p + 1) + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    exact h1.trans h2
  have h1 : 2 * d.p * (b_num - a_num) ≤ 16 * d.hi * d.p := by
    calc 2 * d.p * (b_num - a_num)
        ≤ 2 * d.p * (8 * d.hi) := Nat.mul_le_mul_left _ hdiff
      _ = 16 * d.hi * d.p := by ring
  have h2 : 2 ^ highBisectSteps d ≤ a_num :=
    (Nat.le_mul_of_pos_left _ hlo).trans ha_lo
  have h3 : 16 * d.hi * d.p ≤ 32 * d.hi * d.p := by
    calc 16 * d.hi * d.p = 16 * (d.hi * d.p) := by ring
      _ ≤ 32 * (d.hi * d.p) := Nat.mul_le_mul_right _ (by omega)
      _ = 32 * d.hi * d.p := by ring
  omega

end BlockFlow.Word.Applications.High
