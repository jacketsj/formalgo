import BlockFlow.Ipm.Nonlinear.PrecisionBudget
import BlockFlow.Ipm.Driver.StageSize

/-! # Uniform precision under the existing chosen schedule

The chosen ξ = B⁻⁸² already covers the nonlinear stage-transfer
coefficient. A single envelope B¹⁵ bounds every required parameter,
even at objective scales beyond the certificate's maintained cap.
The schedule's original refinement count is therefore sufficient.
-/
namespace BlockFlow.Ipm.Nonlinear.Transitions

open BlockFlow Gen Gen.Curvature Driver Start
variable {I : BlockInstance}

-- Sketch: The existing tolerance is at most 1/(100(m+1)).
theorem chosen_precision_small {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (h : DataBounds I f0 L ε δ R) : 0 ≤ precision R ∧ precision R ≤ 1 / 20 := by
  have hp := chosen_precision_bounds h
  exact ⟨hp.1.le, hp.2.trans (one_div_le_one_div_of_le (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) I.m]))⟩

-- Sketch: B≥2 and m≤B give ν≤B³ and the first-stage envelope
-- 2ν+1≤7B≤B⁴. Both bounds fit B¹⁵.
theorem chosen_penalty_envelope {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (h : DataBounds I f0 L ε δ R) : 2 * I.nu + 1 ≤ dyadicScale R ^ 15 := by
  let B := dyadicScale R
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 ≤ B := by linarith [hB.two_le]
  have h7 : (7 : ℝ) ≤ B ^ 3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 3
    norm_num at hh
    linarith
  calc
    _ ≤ 7 * B := by unfold BlockInstance.nu; linarith [hB.edges_le, hB.two_le]
    _ ≤ B ^ 4 := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h7 hB0
    _ ≤ B ^ 15 := pow_le_pow_right₀ (by linarith [hB.two_le]) (by decide)

-- Sketch: The coefficient grows as at most 200 H⁴. Choose H=B¹⁵,
-- and absorb 200 B⁶⁰ into the scheduled precision denominator B⁸².
theorem chosen_precision_margin {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hcurv : CurvatureBound L I.totalCost) (h : DataBounds I f0 L ε δ R)
    {M G G' ratio : ℝ} (hM0 : 0 ≤ M) (hr0 : 0 ≤ ratio)
    (hM : M ≤ dyadicScale R ^ 15) (hG : G ≤ dyadicScale R ^ 15)
    (hG' : G' ≤ dyadicScale R ^ 15) (hr : ratio ≤ dyadicScale R ^ 15) :
    precision R * precisionCoeff I L M G G' ratio ≤ 1 := by
  let B := dyadicScale R
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hB1 : 1 ≤ B := by linarith [hB.two_le]
  have hn := chosen_penalty_envelope h
  have hν : I.nu ≤ B ^ 15 := by
    have hn0 : 0 ≤ I.nu := by unfold BlockInstance.nu; positivity
    linarith
  have hL : L ≤ B ^ 15 := hB.curvature_le.trans
    (by simpa using pow_le_pow_right₀ hB1 (show 1 ≤ 15 by decide))
  have hcoeff := precisionCoeff_le (I := I) (H := B ^ 15)
    (one_le_pow₀ hB1) (by linarith [hcurv.1]) hM0 hr0 hL hM hG hG' hr hν
  have hp := mul_le_mul_of_nonneg_left hcoeff (chosen_precision_bounds h).1.le
  refine hp.trans ?_
  change (1 / B ^ 82) * (200 * (B ^ 15) ^ 4) ≤ 1
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (pow_pos hB0 82), one_mul,
    ← pow_mul]
  norm_num
  have h200 : (200 : ℝ) ≤ B ^ 22 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 22
    norm_num at hh
    linarith
  calc
    200 * B ^ 60 ≤ B ^ 22 * B ^ 60 := mul_le_mul_of_nonneg_right h200 (pow_nonneg hB0.le 60)
    _ = B ^ 82 := by rw [← pow_add]

-- Sketch: Halving and dropping retain the same objective envelope,
-- and their exact center jumps are at most 2ν+1.
theorem chosen_penalty_margin {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hcurv : CurvatureBound L I.totalCost) (h : DataBounds I f0 L ε δ R)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : M ≤ 2 * I.nu + 1) :
    precision R * precisionCoeff I L M (2 * I.nu + 1) (2 * I.nu + 1) 1 ≤ 1 := by
  have hb := chosen_penalty_envelope h
  have hν : 0 ≤ I.nu := by unfold BlockInstance.nu; positivity
  exact chosen_precision_margin hcurv h hM0 (by norm_num) (hM.trans hb) hb hb (by linarith)

-- Sketch: By the center variational bound G(U)≤τ OPT+ν, the
-- scheduled τ cap B¹² and OPT≤C(f₀)≤B give G(U)≤B¹⁴.
theorem chosen_objective_envelope {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (h : DataBounds I f0 L ε δ R) (k : ℕ) (hk : k ≤ (chosenSchedule I f0 L R).doublings)
    {U : I.Coord → ℝ} (hU : Center.IsCenter I ((chosenSchedule I f0 L R).stage (.objective k)) U) :
    I.Gval ((chosenSchedule I f0 L R).stage (.objective k)) U ≤ dyadicScale R ^ 14 := by
  let B := dyadicScale R
  let a := chosenSchedule I f0 L R
  let st := a.stage (.objective k)
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 ≤ B := by linarith [hB.two_le]
  have hok := scheduled_stageOK (a := a) hcurv hf0 rfl (.objective k)
  have hv := center_G_le_opt st (fun _ => rfl) hok hU
  have hf : I.Feasible f0 := ⟨fun e => ⟨(hf0.1 e).1.le, (hf0.1 e).2.le⟩, hf0.2⟩
  have hOPT := (I.OPT_le hf).trans hB.cost_le
  have hτ := (chosen_tau_bounds hf0 hcurv h (.objective k) hk).2
  have hcost : st.tau * I.OPT ≤ B ^ 13 := by
    calc
      _ ≤ st.tau * B := mul_le_mul_of_nonneg_left hOPT hok.tau_pos.le
      _ ≤ B ^ 12 * B := mul_le_mul_of_nonneg_right hτ hB0
      _ = B ^ 13 := by ring
  have h3 : (3 : ℝ) ≤ B ^ 12 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 12
    norm_num at hh
    linarith
  have hν : I.nu ≤ B ^ 13 := by
    unfold BlockInstance.nu
    calc
      _ ≤ 3 * B := mul_le_mul_of_nonneg_left hB.edges_le (by norm_num)
      _ ≤ B ^ 13 := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h3 hB0
  change I.Gval st U ≤ B ^ 14
  calc
    _ ≤ 2 * B ^ 13 := by linarith only [hv, hcost, hν]
    _ ≤ B ^ 14 := by
      rw [pow_succ, mul_comm 2]
      exact mul_le_mul_of_nonneg_left hB.two_le (pow_nonneg hB0 13)

-- Sketch: At an objective stage the jump is ν, the new objective
-- envelope is twice B¹⁴ (≤B¹⁵), and the multiplier ratio is two.
theorem chosen_double_margin {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hcurv : CurvatureBound L I.totalCost) (h : DataBounds I f0 L ε δ R) :
    precision R * precisionCoeff I L I.nu (dyadicScale R ^ 14) (2 * dyadicScale R ^ 14) 2 ≤ 1 := by
  let B := dyadicScale R
  have hB := h.mono (le_dyadicScale R)
  have hB1 : 1 ≤ B := by linarith [hB.two_le]
  have hν0 : 0 ≤ I.nu := by unfold BlockInstance.nu; positivity
  have hν : I.nu ≤ B ^ 15 := by linarith [chosen_penalty_envelope h]
  have hG : B ^ 14 ≤ B ^ 15 := pow_le_pow_right₀ hB1 (by decide)
  have hG' : 2 * B ^ 14 ≤ B ^ 15 := by
    rw [pow_succ, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hB.two_le (pow_nonneg (by linarith : 0 ≤ B) 14)
  have hr : (2 : ℝ) ≤ B ^ 15 := hB.two_le.trans
    (by simpa using pow_le_pow_right₀ hB1 (show 1 ≤ 15 by decide))
  exact chosen_precision_margin hcurv h hν0 (by norm_num) hν hG hG' hr

end BlockFlow.Ipm.Nonlinear.Transitions
