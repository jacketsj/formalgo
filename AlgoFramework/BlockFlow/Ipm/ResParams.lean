import BlockFlow.Ipm.RefineParams
import BlockFlow.Ipm.PriceRep
import BlockFlow.Gen.Breg

/-!
# A3i: price norm and residual parameters for one refinement step (task A3i; part of C-A3)

* `wnorm_le`: `‖W Aᵀ y‖₁ ≤ ν + 5L·G(X) + ‖W e‖₁` (paper §4 "cost of an unbalanced point", via
  Lemma 3.2 = `Gen.Curvature.l1_grad_bound`).
* `phi_sums`: the potential `Φ` (P6 regularizer) controls `Σ|r|` and `Σ |r| (log₂(1+|r|) + 1)`.
* `res_halves`: the weighted residual bound of `refine_explicit` (third conclusion) is at most
  `√(m · Γ/2)` under the step parameters (`ℓ ≥ 100` is part of the parameter choice
  `ℓ = max(100, ⌈log₂(1 + 300m)⌉)`; with `κ = 10⁻⁴` the µ-part is ≈ 0.003 √(mΓ)).

Frozen (manager-written).
-/

namespace BlockFlow.Ipm.Saddle

open BlockFlow BlockFlow.Ipm.PriceRep

variable {I : BlockInstance}

-- Sketch: AT y = gradPsi − residual, so |X·AT y| ≤ |X·gradPsi| + |X·residual|; X·gradPsi on flows
-- and slacks is X c − 1, on loads τ z gC(z) + z c − k; sum: Σ X c + τ Σ_j |z_j gC_j(z)| + ν
-- (Σ mult = ν, `sum_mult`); `l1_grad_bound` gives τ·5L·C(z); with c ≥ 0, X > 0, L ≥ 1:
-- ≤ ν + 5L (τ C(z) + Σ c X) = ν + 5L G(X).
theorem wnorm_le {L : ℝ} (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    (st : I.Stage) (hτ : 0 ≤ st.tau) (hc : ∀ i, 0 ≤ st.c i) {X : I.Coord → ℝ} (hX : I.Pos X)
    (y : I.Row → ℝ) :
    wnorm I X y ≤ I.nu + 5 * L * I.Gval st X +
      I.weightedResidual (Gen.Curvature.costGrad I.totalCost) st X y := by
  set gC : (Fin I.J → ℝ) → Fin I.J → ℝ := Gen.Curvature.costGrad I.totalCost
  have hterm : ∀ i : I.Coord,
      |X i * I.AT y i| ≤ |X i * I.gradPsi gC st X i| +
        |X i * I.residual gC st X y i| := by
    intro i
    have hAT : I.AT y i = I.gradPsi gC st X i - I.residual gC st X y i := by
      simp [BlockFlow.BlockInstance.residual]
    rw [hAT]
    have hsub : X i * (I.gradPsi gC st X i - I.residual gC st X y i) =
        X i * I.gradPsi gC st X i - X i * I.residual gC st X y i := by ring
    rw [hsub]
    simpa [sub_eq_add_neg] using abs_add_le (X i * I.gradPsi gC st X i)
      (-(X i * I.residual gC st X y i))
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  rw [Finset.sum_add_distrib] at hsum
  -- decompose the gradient sum
  have hgrad_flow : ∀ e : Fin I.m,
      |X (.inl e) * I.gradPsi gC st X (.inl e)| ≤
        st.c (.inl e) * X (.inl e) + 1 := by
    intro e
    have hx : 0 < X (.inl e) := hX (.inl e)
    have hc0 : 0 ≤ st.c (.inl e) := hc (.inl e)
    have hrew : X (.inl e) * I.gradPsi gC st X (.inl e) =
        st.c (.inl e) * X (.inl e) - 1 := by
      simp only [BlockInstance.gradPsi]
      field_simp [hx.ne']
    rw [hrew]
    have hnonneg : 0 ≤ st.c (.inl e) * X (.inl e) := mul_nonneg hc0 hx.le
    rw [abs_le]
    constructor <;> linarith
  have hgrad_slack : ∀ e : Fin I.m,
      |X (.inr (.inl e)) * I.gradPsi gC st X (.inr (.inl e))| ≤
        st.c (.inr (.inl e)) * X (.inr (.inl e)) + 1 := by
    intro e
    have hx : 0 < X (.inr (.inl e)) := hX (.inr (.inl e))
    have hc0 : 0 ≤ st.c (.inr (.inl e)) := hc (.inr (.inl e))
    have hrew : X (.inr (.inl e)) * I.gradPsi gC st X (.inr (.inl e)) =
        st.c (.inr (.inl e)) * X (.inr (.inl e)) - 1 := by
      simp only [BlockInstance.gradPsi]
      field_simp [hx.ne']
    rw [hrew]
    have hnonneg : 0 ≤ st.c (.inr (.inl e)) * X (.inr (.inl e)) := mul_nonneg hc0 hx.le
    rw [abs_le]
    constructor <;> linarith
  have hgrad_load : ∀ j : Fin I.J,
      |X (.inr (.inr j)) * I.gradPsi gC st X (.inr (.inr j))| ≤
        st.c (.inr (.inr j)) * X (.inr (.inr j)) + (I.groupSize j : ℝ) +
          st.tau * |I.loadOf X j * gC (I.loadOf X) j| := by
    intro j
    have hx : 0 < X (.inr (.inr j)) := hX (.inr (.inr j))
    have hc0 : 0 ≤ st.c (.inr (.inr j)) := hc (.inr (.inr j))
    have hk0 : (0 : ℝ) ≤ (I.groupSize j : ℝ) := Nat.cast_nonneg _
    have hrew : X (.inr (.inr j)) * I.gradPsi gC st X (.inr (.inr j)) =
        st.tau * (I.loadOf X j * gC (I.loadOf X) j) +
          st.c (.inr (.inr j)) * X (.inr (.inr j)) - (I.groupSize j : ℝ) := by
      have hload : I.loadOf X j = X (.inr (.inr j)) := rfl
      simp only [BlockInstance.gradPsi, hload]
      field_simp [hx.ne']
    rw [hrew]
    have hb_nonneg : 0 ≤ st.c (.inr (.inr j)) * X (.inr (.inr j)) :=
      mul_nonneg hc0 hx.le
    have hA_abs : |st.tau * (I.loadOf X j * gC (I.loadOf X) j)| =
        st.tau * |I.loadOf X j * gC (I.loadOf X) j| := by
      rw [abs_mul, abs_of_nonneg hτ]
    have h1 : |st.tau * (I.loadOf X j * gC (I.loadOf X) j) +
        st.c (.inr (.inr j)) * X (.inr (.inr j)) - (I.groupSize j : ℝ)| ≤
        st.tau * |I.loadOf X j * gC (I.loadOf X) j| +
          st.c (.inr (.inr j)) * X (.inr (.inr j)) + (I.groupSize j : ℝ) := by
      have h := abs_add_le (st.tau * (I.loadOf X j * gC (I.loadOf X) j) +
          st.c (.inr (.inr j)) * X (.inr (.inr j))) (-(I.groupSize j : ℝ))
      have h2 := abs_add_le (st.tau * (I.loadOf X j * gC (I.loadOf X) j))
        (st.c (.inr (.inr j)) * X (.inr (.inr j)))
      have h3 : |(st.tau * (I.loadOf X j * gC (I.loadOf X) j) +
          st.c (.inr (.inr j)) * X (.inr (.inr j))) + (-(I.groupSize j : ℝ))| ≤
          |st.tau * (I.loadOf X j * gC (I.loadOf X) j)| +
            |st.c (.inr (.inr j)) * X (.inr (.inr j))| + |(I.groupSize j : ℝ)| := by
        rw [abs_neg] at h
        linarith
      have hEq : st.tau * (I.loadOf X j * gC (I.loadOf X) j) +
          st.c (.inr (.inr j)) * X (.inr (.inr j)) - (I.groupSize j : ℝ) =
          (st.tau * (I.loadOf X j * gC (I.loadOf X) j) +
            st.c (.inr (.inr j)) * X (.inr (.inr j))) + (-(I.groupSize j : ℝ)) := by ring
      rw [hEq]
      rw [abs_of_nonneg hb_nonneg, hA_abs, abs_of_nonneg hk0] at h3
      exact h3
    exact le_trans h1 (by linarith)
  have hsum_grad_le :
      (∑ i, |X i * I.gradPsi gC st X i|) ≤
        (∑ i, st.c i * X i) + I.nu +
          st.tau * ∑ j : Fin I.J, |I.loadOf X j * gC (I.loadOf X) j| := by
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type]
    -- now three sums: flow, slack, load
    have hflow := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => hgrad_flow e)
    have hslack := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => hgrad_slack e)
    have hload := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hgrad_load j)
    have hflow' : (∑ e : Fin I.m, |X (Sum.inl e) * I.gradPsi gC st X (Sum.inl e)|) ≤
        (∑ e : Fin I.m, st.c (Sum.inl e) * X (Sum.inl e)) + (I.m : ℝ) := by
      calc
        (∑ e : Fin I.m, |X (Sum.inl e) * I.gradPsi gC st X (Sum.inl e)|)
            ≤ ∑ e : Fin I.m, (st.c (Sum.inl e) * X (Sum.inl e) + 1) := hflow
        _ = (∑ e : Fin I.m, st.c (Sum.inl e) * X (Sum.inl e)) + (I.m : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp
    have hslack' : (∑ e : Fin I.m,
        |X (Sum.inr (Sum.inl e)) * I.gradPsi gC st X (Sum.inr (Sum.inl e))|) ≤
        (∑ e : Fin I.m, st.c (Sum.inr (Sum.inl e)) * X (Sum.inr (Sum.inl e))) +
          (I.m : ℝ) := by
      calc
        (∑ e : Fin I.m,
            |X (Sum.inr (Sum.inl e)) * I.gradPsi gC st X (Sum.inr (Sum.inl e))|)
            ≤ ∑ e : Fin I.m,
                (st.c (Sum.inr (Sum.inl e)) * X (Sum.inr (Sum.inl e)) + 1) := hslack
        _ = (∑ e : Fin I.m,
              st.c (Sum.inr (Sum.inl e)) * X (Sum.inr (Sum.inl e))) + (I.m : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp
    have hload' : (∑ j : Fin I.J,
        |X (Sum.inr (Sum.inr j)) * I.gradPsi gC st X (Sum.inr (Sum.inr j))|) ≤
        (∑ j : Fin I.J, st.c (Sum.inr (Sum.inr j)) * X (Sum.inr (Sum.inr j))) +
          (∑ j : Fin I.J, (I.groupSize j : ℝ)) +
          st.tau * ∑ j : Fin I.J, |I.loadOf X j * gC (I.loadOf X) j| := by
      calc
        (∑ j : Fin I.J,
            |X (Sum.inr (Sum.inr j)) * I.gradPsi gC st X (Sum.inr (Sum.inr j))|)
            ≤ ∑ j : Fin I.J,
                (st.c (Sum.inr (Sum.inr j)) * X (Sum.inr (Sum.inr j)) +
                  (I.groupSize j : ℝ) +
                  st.tau * |I.loadOf X j * gC (I.loadOf X) j|) := hload
        _ = (∑ j : Fin I.J,
              st.c (Sum.inr (Sum.inr j)) * X (Sum.inr (Sum.inr j))) +
            (∑ j : Fin I.J, (I.groupSize j : ℝ)) +
            st.tau * ∑ j : Fin I.J, |I.loadOf X j * gC (I.loadOf X) j| := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    have hnu : (I.m : ℝ) + (I.m : ℝ) + (∑ j : Fin I.J, (I.groupSize j : ℝ)) = I.nu := by
      have hsm := I.sum_mult
      simp only [Fintype.sum_sum_type, BlockInstance.mult] at hsm
      have h1 : (∑ _ : Fin I.m, (1 : ℝ)) = (I.m : ℝ) := by simp
      simp only [h1] at hsm
      linarith
    -- combine
    linarith [hflow', hslack', hload', hnu]
  -- apply l1_grad_bound
  have hzpos : ∀ j : Fin I.J, 0 < I.loadOf X j := fun j => hX (.inr (.inr j))
  have hzmem : I.loadOf X ∈ Gen.Curvature.posOrthant := hzpos
  have hgradC := Gen.Curvature.l1_grad_bound hcurv (I.loadOf X) hzmem
  have hsum_gradC : (∑ j : Fin I.J, |I.loadOf X j * gC (I.loadOf X) j|) ≤
      5 * L * I.totalCost (I.loadOf X) := by
    simpa [gC] using hgradC
  have hτmul := mul_le_mul_of_nonneg_left hsum_gradC hτ
  -- final assembly
  have hG0 : 0 ≤ ∑ i, st.c i * X i := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hc i) (le_of_lt (hX i))
  have hL1 : 1 ≤ L := hcurv.1
  have hLnonneg : 0 ≤ L := by linarith
  have hsum_le : wnorm I X y ≤
      (∑ i, st.c i * X i) + I.nu +
        st.tau * ∑ j : Fin I.J, |I.loadOf X j * gC (I.loadOf X) j| +
        I.weightedResidual gC st X y := by
    unfold wnorm
    have hwr : I.weightedResidual gC st X y =
        ∑ i, |X i * I.residual gC st X y i| := rfl
    rw [hwr]
    calc
      (∑ i, |X i * I.AT y i|)
          ≤ (∑ i, |X i * I.gradPsi gC st X i|) +
              (∑ i, |X i * I.residual gC st X y i|) := hsum
      _ ≤ ((∑ i, st.c i * X i) + I.nu +
            st.tau * ∑ j : Fin I.J, |I.loadOf X j * gC (I.loadOf X) j|) +
              (∑ i, |X i * I.residual gC st X y i|) := by
            linarith [hsum_grad_le]
      _ = (∑ i, st.c i * X i) + I.nu +
            st.tau * ∑ j : Fin I.J, |I.loadOf X j * gC (I.loadOf X) j| +
              (∑ i, |X i * I.residual gC st X y i|) := by ring
  refine le_trans hsum_le ?_
  have hGval : I.Gval st X = st.tau * I.totalCost (I.loadOf X) + ∑ i, st.c i * X i := rfl
  rw [hGval]
  -- hτmul : st.tau * sum |...| ≤ st.tau * (5 L C)
  have htau_bound : st.tau * ∑ j : Fin I.J, |I.loadOf X j * gC (I.loadOf X) j| ≤
      5 * L * (st.tau * I.totalCost (I.loadOf X)) := by
    calc
      st.tau * ∑ j : Fin I.J, |I.loadOf X j * gC (I.loadOf X) j|
          ≤ st.tau * (5 * L * I.totalCost (I.loadOf X)) := hτmul
      _ = 5 * L * (st.tau * I.totalCost (I.loadOf X)) := by ring
  have hLG : (∑ i, st.c i * X i) ≤ 5 * L * (∑ i, st.c i * X i) := by
    have h5 : (1 : ℝ) ≤ 5 * L := by nlinarith
    nlinarith [hG0]
  linarith [htau_bound, hLG]

private lemma logb_sub_one_le_H {u : ℝ} (hu : 0 ≤ u) :
    Real.logb 2 (1 + u) - 1 ≤ H u := by
  let j : ℕ := Nat.floor (Real.logb 2 (1 + u))
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hpos : 0 < 1 + u := by linarith
  have hlog_nonneg : 0 ≤ Real.logb 2 (1 + u) := Real.logb_nonneg h2 (by linarith)
  have hjle : ((j : ℕ) : ℝ) ≤ Real.logb 2 (1 + u) := Nat.floor_le hlog_nonneg
  have hlt : Real.logb 2 (1 + u) < ((j : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpowle : (2 : ℝ) ^ j ≤ 1 + u := by
    have h := (Real.le_logb_iff_rpow_le (b := 2) h2 hpos).mp hjle
    rwa [Real.rpow_natCast] at h
  have hlo : (2 : ℝ) ^ j - 1 ≤ u := by linarith
  have hH : H ((2 : ℝ) ^ j - 1) ≤ H u := H_strictMono.monotone hlo
  rw [H_on_powers j] at hH
  linarith

private lemma half_mul_H_le_Phi1 {t : ℝ} (ht : 0 ≤ t) :
    (t / 2) * H (t / 2) ≤ Phi1 t := by
  have ht2 : 0 ≤ t / 2 := by linarith
  have hsplit : Phi1 t = (∫ u in (0 : ℝ)..(t / 2), H u) +
      ∫ u in (t / 2)..t, H u := by
    unfold Phi1
    rw [intervalIntegral.integral_add_adjacent_intervals
      (H_continuous.intervalIntegrable 0 (t / 2))
      (H_continuous.intervalIntegrable (t / 2) t)]
  have hfirst : 0 ≤ ∫ u in (0 : ℝ)..(t / 2), H u := by
    apply intervalIntegral.integral_nonneg ht2
    intro u hu
    exact H_nonneg_of_nonneg hu.1
  have hmono : (∫ u in (t / 2)..t, H (t / 2)) ≤ ∫ u in (t / 2)..t, H u := by
    apply intervalIntegral.integral_mono_on (by linarith)
      intervalIntegrable_const (H_continuous.intervalIntegrable _ _)
    intro u hu
    exact H_strictMono.monotone hu.1
  have hconst : (∫ u in (t / 2)..t, H (t / 2)) = (t / 2) * H (t / 2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith

private lemma mul_logb_le_two_Phi1_add {s : ℝ} :
    |s| * (Real.logb 2 (1 + |s|) + 1) ≤ 2 * Phi1 s + 3 * |s| := by
  set t : ℝ := |s| with htdef
  have ht : 0 ≤ t := abs_nonneg s
  have hPhiabs : Phi1 t = Phi1 s := by
    rcases le_total 0 s with hs | hs
    · rw [htdef, abs_of_nonneg hs]
    · rw [htdef, abs_of_nonpos hs]
      exact Phi1_even s
  by_cases ht0 : t = 0
  · rw [ht0]
    norm_num
    linarith [Phi1_nonneg s]
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hhalf := half_mul_H_le_Phi1 ht
    have hH := logb_sub_one_le_H (show 0 ≤ t / 2 by linarith)
    have hstep : t * (Real.logb 2 (1 + t / 2) - 1) ≤ t * H (t / 2) :=
      mul_le_mul_of_nonneg_left hH ht
    have hhalf2 : t * (Real.logb 2 (1 + t / 2) - 1) ≤ 2 * Phi1 s := by
      have hrew : t * H (t / 2) = 2 * ((t / 2) * H (t / 2)) := by ring
      rw [← hPhiabs]
      linarith
    have hlog_le : Real.logb 2 (1 + t) ≤ Real.logb 2 (1 + t / 2) + 1 := by
      have hpos1 : 0 < 1 + t / 2 := by linarith
      have hpos2 : 0 < 1 + t := by linarith
      have hle : 1 + t ≤ 2 * (1 + t / 2) := by linarith
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos2 hle
      have hmul := Real.logb_mul (b := 2) (x := (2 : ℝ)) (y := 1 + t / 2)
        (by norm_num) hpos1.ne'
      have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
      rw [hmul, hlog2] at h1
      linarith
    have hdiff : t * (Real.logb 2 (1 + t) + 1) ≤
        t * (Real.logb 2 (1 + t / 2) - 1) + 3 * t := by
      have hlogdiff : Real.logb 2 (1 + t) - Real.logb 2 (1 + t / 2) + 2 ≤ 3 := by
        linarith
      have hm := mul_le_mul_of_nonneg_left hlogdiff ht
      have hrew : t * (Real.logb 2 (1 + t) + 1) =
          t * (Real.logb 2 (1 + t / 2) - 1) +
            t * (Real.logb 2 (1 + t) - Real.logb 2 (1 + t / 2) + 2) := by ring
      rw [hrew]
      linarith
    rw [htdef] at hdiff hhalf2 ⊢
    linarith

private lemma mul_logb_le_five_Phi1_add {s : ℝ} :
    |s| * (Real.logb 2 (1 + |s|) + 1) ≤ 5 * Phi1 s + 3 := by
  have hB := mul_logb_le_two_Phi1_add (s := s)
  have hA := abs_le_one_add_Phi1 s
  have h3t : 3 * |s| ≤ 3 * Phi1 s + 3 := by linarith
  linarith

-- Sketch: H is odd, nondecreasing, piecewise linear with H(2^j − 1) = j, so H ≥ 0 on t ≥ 0,
-- H ≥ 1 on t ≥ 1 and log₂(1+t) − 1 ≤ H(t) ≤ log₂(1+t). (i) |s| ≤ Φ₁(s) + 1. (ii) Φ₁(s) ≥
-- ∫_{|s|/2}^{|s|} H ≥ (|s|/2) H(|s|/2) and log₂(1+|s|) ≤ log₂(1+|s|/2) + 1, so
-- |s|(log₂(1+|s|)+1) ≤ 2Φ₁(s) + 3|s| ≤ 5Φ₁(s) + 3.
theorem phi_sums {k : ℕ} (r : Fin k → ℝ) :
    ∑ c, |r c| ≤ Phi r + k ∧
      ∑ c, |r c| * (Real.logb 2 (1 + |r c|) + 1) ≤ 6 * Phi r + 4 * k := by
  constructor
  · calc
      (∑ c, |r c|) ≤ ∑ c, (Phi1 (r c) + 1) :=
        Finset.sum_le_sum (fun c _ => by linarith [abs_le_one_add_Phi1 (r c)])
      _ = Phi r + (k : ℝ) := by
        unfold Phi
        rw [Finset.sum_add_distrib]
        simp
  · calc
      (∑ c, |r c| * (Real.logb 2 (1 + |r c|) + 1))
          ≤ ∑ c, (5 * Phi1 (r c) + 3) :=
            Finset.sum_le_sum (fun c _ => mul_logb_le_five_Phi1_add (s := r c))
      _ = 5 * Phi r + (3 * (k : ℝ)) := by
            unfold Phi
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 1
            simp [mul_comm]
      _ ≤ 6 * Phi r + 4 * k := by
            have hPhi0 : 0 ≤ Phi r := by
              unfold Phi
              exact Finset.sum_nonneg (fun c _ => Phi1_nonneg (r c))
            have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
            linarith

private lemma logb_two_one_add_le_two_mul {t : ℝ} (ht : 0 ≤ t) :
    Real.logb 2 (1 + t) ≤ 2 * t := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpos : 0 < 1 + t := by linarith
  have hlog : Real.log (1 + t) ≤ t := by
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  unfold Real.logb
  rw [div_le_iff₀ hlog2pos]
  have hprod : 0 ≤ t * (2 * Real.log 2 - 1) :=
    mul_nonneg ht (by linarith)
  nlinarith [hlog, hprod]

private lemma sqrt_rat_mul_m {m Γ : ℝ} (hm : 0 < m) (hΓ : 0 < Γ) :
    m * Real.sqrt (Γ / m) = Real.sqrt (m * Γ) := by
  calc
    m * Real.sqrt (Γ / m) = Real.sqrt (m ^ 2) * Real.sqrt (Γ / m) := by
      rw [Real.sqrt_sq hm.le]
    _ = Real.sqrt (m ^ 2 * (Γ / m)) := by
      rw [Real.sqrt_mul (sq_nonneg m)]
    _ = Real.sqrt (m * Γ) := by
      congr 1
      field_simp [hm.ne']

private lemma le_eight_sqrt {m Γ : ℝ} (hΓ : 0 < Γ) (hΓm : Γ ≤ 50 * m) :
    Γ ≤ 8 * Real.sqrt (m * Γ) := by
  have hm0 : 0 < m := by nlinarith
  let S : ℝ := Real.sqrt (m * Γ)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S ^ 2 = m * Γ := Real.sq_sqrt (by positivity)
  have hmul : Γ * Γ ≤ (50 * m) * Γ := mul_le_mul_of_nonneg_right hΓm hΓ.le
  have hsq : Γ ^ 2 ≤ (8 * S) ^ 2 := by
    rw [mul_pow, hS2]
    nlinarith [hmul, hΓ]
  have hB0 : 0 ≤ 8 * S := by positivity
  have h := sq_le_sq.mp hsq
  rwa [abs_of_nonneg hΓ.le, abs_of_nonneg hB0] at h

-- Sketch: split Σ (1+h|r|)(αh)(η + µ(log₂(1+|r|)+1)) into the η part (≤ √(mΓ)/4 by hηr) and the
-- µ part αhµ (Σ (log₂(1+|r|) + 1) + h Σ |r| (log₂(1+|r|)+1)) with αhµ = hκ/ℓ³, log₂(1+t) ≤ t,
-- hm ≤ 2√(mΓ), h²m ≤ 4Γ ≤ 4√50·√(mΓ) (Γ ≤ 50m): µ part ≤ κ√(mΓ)(2·1306 + 4√50·7812)/ℓ²
-- ≤ 0.003 √(mΓ). Total ≤ (1/4 + 0.003)√(mΓ) ≤ √(mΓ/2).
theorem res_halves {m Γ h α ℓ η B1 B2 : ℝ} {k : ℕ} (hm : 1 ≤ m) (hΓ : 0 < Γ) (hΓm : Γ ≤ 50 * m)
    (hh : Real.sqrt (Γ / m) ≤ h) (hh' : h ≤ 2 * Real.sqrt (Γ / m)) (hα : 0 < α)
    (hℓ : 100 ≤ ℓ) (hη : 0 ≤ η) (hk : (k : ℝ) ≤ 3 * m)
    (hB1 : B1 ≤ 1300 * m * ℓ) (hB2 : B2 ≤ 7800 * m * ℓ + 12 * m)
    (r : Fin k → ℝ) (hS1 : ∑ c, |r c| ≤ B1)
    (hS2 : ∑ c, |r c| * (Real.logb 2 (1 + |r c|) + 1) ≤ B2)
    (hηr : α * h * η * (k + h * B1) ≤ Real.sqrt (m * Γ) / 4) :
    ∑ c, (1 + h * |r c|) * (α * h) * (η + kappa / (α * ℓ ^ 3) * (Real.logb 2 (1 + |r c|) + 1)) ≤
      Real.sqrt (m * (Γ / 2)) := by
  have hm0 : 0 < m := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ2 : (10000 : ℝ) ≤ ℓ ^ 2 := by nlinarith
  let S : ℝ := Real.sqrt (m * Γ)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hh0 : 0 ≤ h := le_trans (Real.sqrt_nonneg _) hh
  have hhpos : 0 < h :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos hΓ hm0)) hh
  have hkappa0 : 0 ≤ kappa := by unfold kappa; norm_num
  let Lc : Fin k → ℝ := fun c => Real.logb 2 (1 + |r c|) + 1
  have hLc_nonneg : ∀ c, 0 ≤ Lc c := by
    intro c
    have hlog : 0 ≤ Real.logb 2 (1 + |r c|) :=
      Real.logb_nonneg (b := 2) (by norm_num) (by linarith [abs_nonneg (r c)])
    dsimp [Lc]
    linarith
  -- expand the sum
  have hterm_eq : ∀ c : Fin k,
      (1 + h * |r c|) * (α * h) *
          (η + kappa / (α * ℓ ^ 3) * (Real.logb 2 (1 + |r c|) + 1))
      = α * h * η * (1 + h * |r c|) +
        (h * kappa / ℓ ^ 3) * ((1 + h * |r c|) * Lc c) := by
    intro c
    dsimp [Lc]
    field_simp [hα.ne', hℓ0.ne']
  have hsum1 : (∑ c : Fin k, (1 + h * |r c|)) = (k : ℝ) + h * ∑ c, |r c| := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  have hsum2 : (∑ c : Fin k, (1 + h * |r c|) * Lc c) =
      (∑ c, Lc c) + h * ∑ c, |r c| * Lc c := by
    have hpt : ∀ c, (1 + h * |r c|) * Lc c = Lc c + h * (|r c| * Lc c) := by
      intro c; ring
    calc
      (∑ c : Fin k, (1 + h * |r c|) * Lc c)
          = ∑ c, (Lc c + h * (|r c| * Lc c)) :=
            Finset.sum_congr rfl (fun c _ => hpt c)
      _ = (∑ c, Lc c) + h * ∑ c, |r c| * Lc c := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hexp :
      (∑ c, (1 + h * |r c|) * (α * h) *
          (η + kappa / (α * ℓ ^ 3) * (Real.logb 2 (1 + |r c|) + 1)))
      = α * h * η * ((k : ℝ) + h * ∑ c, |r c|) +
        (h * kappa / ℓ ^ 3) * ((∑ c, Lc c) + h * ∑ c, |r c| * Lc c) := by
    calc
      (∑ c, (1 + h * |r c|) * (α * h) *
          (η + kappa / (α * ℓ ^ 3) * (Real.logb 2 (1 + |r c|) + 1)))
          = ∑ c, (α * h * η * (1 + h * |r c|) +
              (h * kappa / ℓ ^ 3) * ((1 + h * |r c|) * Lc c)) := by
                exact Finset.sum_congr rfl (fun c _ => hterm_eq c)
      _ = α * h * η * ∑ c, (1 + h * |r c|) +
            (h * kappa / ℓ ^ 3) * ∑ c, ((1 + h * |r c|) * Lc c) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = α * h * η * ((k : ℝ) + h * ∑ c, |r c|) +
            (h * kappa / ℓ ^ 3) * ((∑ c, Lc c) + h * ∑ c, |r c| * Lc c) := by
                rw [hsum1, hsum2]
  -- eta part
  have hE_bound : α * h * η * ((k : ℝ) + h * ∑ c, |r c|) ≤ S / 4 := by
    have hcoef0 : 0 ≤ α * h * η := mul_nonneg (mul_nonneg hα.le hh0) hη
    have hsum_le : (k : ℝ) + h * ∑ c, |r c| ≤ (k : ℝ) + h * B1 := by
      have h1 := mul_le_mul_of_nonneg_left hS1 hh0
      linarith
    have h2 := mul_le_mul_of_nonneg_left hsum_le hcoef0
    have h3 : α * h * η * ((k : ℝ) + h * B1) ≤ S / 4 := by
      dsimp [S]
      exact hηr
    exact le_trans h2 h3
  -- bounds on the log terms
  have hSL : (∑ c, Lc c) ≤ 2600 * m * ℓ + 3 * m := by
    have hpt : ∀ c, Lc c ≤ 2 * |r c| + 1 := by
      intro c
      have h := logb_two_one_add_le_two_mul (abs_nonneg (r c))
      dsimp [Lc]
      linarith
    have hsum := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hpt c)
    have hcalc : (∑ c : Fin k, (2 * |r c| + 1)) =
        2 * (∑ c, |r c|) + (k : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    rw [hcalc] at hsum
    have hB1' : 2 * B1 ≤ 2600 * m * ℓ := by
      have := mul_le_mul_of_nonneg_left hB1 (show (0 : ℝ) ≤ 2 by norm_num)
      linarith
    have hsum' : 2 * (∑ c, |r c|) + (k : ℝ) ≤ 2 * B1 + (k : ℝ) := by
      have := mul_le_mul_of_nonneg_left hS1 (show (0 : ℝ) ≤ 2 by norm_num)
      linarith
    linarith [hsum, hsum', hB1', hk]
  have hSTL : (∑ c, |r c| * Lc c) ≤ 7800 * m * ℓ + 12 * m := by
    have h : (∑ c, |r c| * Lc c) = ∑ c, |r c| * (Real.logb 2 (1 + |r c|) + 1) := rfl
    rw [h]
    exact le_trans hS2 hB2
  -- mu part
  have hhm : h * m ≤ 2 * S := by
    have h1 : h * m ≤ (2 * Real.sqrt (Γ / m)) * m := by
      have := mul_le_mul_of_nonneg_right hh' hm0.le
      linarith
    have h2 : m * Real.sqrt (Γ / m) = S := by
      dsimp [S]
      exact sqrt_rat_mul_m hm0 hΓ
    nlinarith [h1, h2]
  have hhm2 : h ^ 2 * m ≤ 32 * S := by
    have hsq : h ^ 2 ≤ (2 * Real.sqrt (Γ / m)) ^ 2 :=
      pow_le_pow_left₀ hh0 hh' 2
    have hsq2 : (2 * Real.sqrt (Γ / m)) ^ 2 = 4 * (Γ / m) := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hΓ.le hm0.le)]
      ring
    have hsq3 : h ^ 2 ≤ 4 * (Γ / m) := by rw [← hsq2]; exact hsq
    have hmul := mul_le_mul_of_nonneg_right hsq3 hm0.le
    have h4Γ : h ^ 2 * m ≤ 4 * Γ := by
      have : 4 * (Γ / m) * m = 4 * Γ := by field_simp [hm0.ne']
      linarith
    have hΓle : Γ ≤ 8 * S := by
      dsimp [S]
      exact le_eight_sqrt hΓ hΓm
    linarith
  have hM_inner : (∑ c, Lc c) + h * ∑ c, |r c| * Lc c ≤
      (2600 * m * ℓ + 3 * m) + h * (7800 * m * ℓ + 12 * m) := by
    have h1 := mul_le_mul_of_nonneg_left hSTL hh0
    linarith
  have hcoefM0 : 0 ≤ h * kappa / ℓ ^ 3 := by
    apply div_nonneg (mul_nonneg hh0 hkappa0)
    positivity
  have hpoly_bound :
      254800 * ℓ + 390 ≤ 26 * ℓ ^ 3 := by
    have hℓ3 : ℓ ^ 3 = ℓ * ℓ ^ 2 := by ring
    rw [hℓ3]
    have h1 : 26 * ℓ * 10000 ≤ 26 * ℓ * ℓ ^ 2 := by
      exact mul_le_mul_of_nonneg_left hℓ2 (by positivity)
    have h2 : 254800 * ℓ + 390 ≤ 260000 * ℓ := by
      have : 390 ≤ 5200 * ℓ := by linarith
      linarith
    have h3 : 26 * ℓ * 10000 = 260000 * ℓ := by ring
    linarith
  have hM_bound : (h * kappa / ℓ ^ 3) *
      ((∑ c, Lc c) + h * ∑ c, |r c| * Lc c) ≤ S / 4 := by
    have hstep := mul_le_mul_of_nonneg_left hM_inner hcoefM0
    have hrew :
        (h * kappa / ℓ ^ 3) *
          ((2600 * m * ℓ + 3 * m) + h * (7800 * m * ℓ + 12 * m)) =
        kappa * (((h * m) * (2600 * ℓ + 3) +
          (h ^ 2 * m) * (7800 * ℓ + 12)) / ℓ ^ 3) := by
      field_simp [hℓ0.ne']
    rw [hrew] at hstep
    have hnum_le : (h * m) * (2600 * ℓ + 3) + (h ^ 2 * m) * (7800 * ℓ + 12) ≤
        2 * S * (2600 * ℓ + 3) + 32 * S * (7800 * ℓ + 12) := by
      have hA : (h * m) * (2600 * ℓ + 3) ≤ (2 * S) * (2600 * ℓ + 3) :=
        mul_le_mul_of_nonneg_right hhm (by linarith)
      have hB : (h ^ 2 * m) * (7800 * ℓ + 12) ≤ (32 * S) * (7800 * ℓ + 12) :=
        mul_le_mul_of_nonneg_right hhm2 (by linarith)
      linarith
    have hnum_eq : 2 * S * (2600 * ℓ + 3) + 32 * S * (7800 * ℓ + 12) =
        S * (254800 * ℓ + 390) := by ring
    have hnum_le2 : (h * m) * (2600 * ℓ + 3) + (h ^ 2 * m) * (7800 * ℓ + 12) ≤
        S * (254800 * ℓ + 390) := by
      rw [← hnum_eq]
      exact hnum_le
    have hnum_le3 : (h * m) * (2600 * ℓ + 3) + (h ^ 2 * m) * (7800 * ℓ + 12) ≤
        S * (26 * ℓ ^ 3) := by
      refine le_trans hnum_le2 ?_
      exact mul_le_mul_of_nonneg_left hpoly_bound hS0
    have hdiv_le :
        ((h * m) * (2600 * ℓ + 3) + (h ^ 2 * m) * (7800 * ℓ + 12)) / ℓ ^ 3 ≤
          S * 26 := by
      have hpowpos : (0 : ℝ) < ℓ ^ 3 := by positivity
      calc
        ((h * m) * (2600 * ℓ + 3) + (h ^ 2 * m) * (7800 * ℓ + 12)) / ℓ ^ 3
            ≤ (S * (26 * ℓ ^ 3)) / ℓ ^ 3 :=
              div_le_div_of_nonneg_right hnum_le3 hpowpos.le
        _ = S * 26 := by
              field_simp [hℓ0.ne']
    have h1 := mul_le_mul_of_nonneg_left hdiv_le hkappa0
    have h2 : kappa * (S * 26) ≤ S / 4 := by
      have hk26 : 26 * kappa ≤ 1 / 4 := by unfold kappa; norm_num
      have h3 := mul_le_mul_of_nonneg_left hk26 hS0
      calc
        kappa * (S * 26) = S * (26 * kappa) := by ring
        _ ≤ S * (1 / 4) := h3
        _ = S / 4 := by ring
    exact le_trans hstep (le_trans h1 h2)
  -- combine
  have htotal : (∑ c, (1 + h * |r c|) * (α * h) *
      (η + kappa / (α * ℓ ^ 3) * (Real.logb 2 (1 + |r c|) + 1))) ≤ S / 2 := by
    rw [hexp]
    calc
      α * h * η * ((k : ℝ) + h * ∑ c, |r c|) +
          (h * kappa / ℓ ^ 3) * ((∑ c, Lc c) + h * ∑ c, |r c| * Lc c)
          ≤ S / 4 + S / 4 := add_le_add hE_bound hM_bound
      _ = S / 2 := by ring
  refine le_trans htotal ?_
  have hsq : (S / 2) ^ 2 ≤ (Real.sqrt (m * (Γ / 2))) ^ 2 := by
    dsimp [S]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ m * Γ),
      Real.sq_sqrt (by positivity : 0 ≤ m * (Γ / 2))]
    norm_num
    have hprod : 0 ≤ m * Γ := (mul_pos hm0 hΓ).le
    have hrhs : m * (Γ / 2) = m * Γ / 2 := by ring
    rw [hrhs]
    linarith
  have hS2_nonneg : 0 ≤ S / 2 := by positivity
  have hT_nonneg : 0 ≤ Real.sqrt (m * (Γ / 2)) := Real.sqrt_nonneg _
  have h := sq_le_sq.mp hsq
  rw [abs_of_nonneg hS2_nonneg, abs_of_nonneg hT_nonneg] at h
  linarith

end BlockFlow.Ipm.Saddle
