import BlockFlow.Ipm.Driver.Facts
import BlockFlow.Ipm.Start

/-!
# L6: stage existence and center-cost bounds

Paper §6, "Center costs" and "Changing stage". These facts hold for
curvature-bounded block-convex costs. In the penalty phase the c vector
is a dyadic multiple of the original k/X⁰, and the center costs are
bounded using the variational inequality at X⁰. The objective phase
uses the bound on τ·OPT obtained from the exit certificate test.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Start Finset
open BlockFlow.Gen.Curvature

variable {I : BlockInstance}

/-- The curvature hypothesis supplies the cost derivative required by StageOK. -/
-- Sketch: ContDiff at an interior point gives HasFDerivAt with fderiv,
-- which is dotCLM of the vector of coordinate derivatives.
theorem hasCostGrad_of_curv {L : ℝ} (hcurv : CurvatureBound L I.totalCost) :
    Center.HasCostGrad I (costGrad I.totalCost) := by
  intro z hz
  have hd := hasFDerivAt_of_mem_posOrthant hcurv hz
  have heq : fderiv ℝ I.totalCost z = Gen.AffineCenter.dotCLM (costGrad I.totalCost z) := by
    ext v
    rw [fderiv_eq_sum_costGrad, Gen.AffineCenter.dotCLM_apply]
  rwa [heq] at hd

/-- The initial scale is positive and its contribution to the starting cost is at most 1/10. -/
-- Sketch: Expand τ₀ and use L≥1 and nonnegativity of the starting cost.
theorem start_scale_cost {L : ℝ} (hcurv : CurvatureBound L I.totalCost)
    {f0 : Fin I.m → ℝ} (hf0 : I.StrictlyFeasible f0) :
    0 < (startStage I f0 L).tau ∧
      (startStage I f0 L).tau * I.objective f0 ≤ 1 / 10 := by
  have hC := I.objective_nonneg (fun e => (hf0.1 e).1.le)
  have hL := hcurv.1
  have hden : 0 < 10 * L * (1 + I.objective f0) := by positivity
  change 0 < 1 / (10 * L * (1 + I.objective f0)) ∧
    (1 / (10 * L * (1 + I.objective f0))) * I.objective f0 ≤ 1 / 10
  refine ⟨one_div_pos.mpr hden, ?_⟩
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hden]
  nlinarith only [hL, hC, mul_nonneg (show 0 ≤ L - 1 by linarith) hC]

/-- Every scheduled stage satisfies the standing assumptions of Lemma 2.1. -/
-- Sketch: The initial τ is positive and c is nonnegative by strict feasibility.
-- Scaling by positive dyadic factors preserves these conditions.
theorem scheduled_stageOK {L : ℝ} (hcurv : CurvatureBound L I.totalCost)
    {f0 : Fin I.m → ℝ} (hf0 : I.StrictlyFeasible f0) {a : Schedule I}
    (ha : a.initial = startStage I f0 L) (p : Phase) :
    Center.StageOK I (a.stage p) (costGrad I.totalCost) := by
  have hτ : 0 < a.initial.tau := by rw [ha]; exact (start_scale_cost hcurv hf0).1
  have hc : ∀ i, 0 ≤ a.initial.c i := by
    rw [ha]
    exact fun i => div_nonneg (I.mult_pos i).le ((liftStart_pos hf0) i).le
  exact ⟨lt_of_lt_of_le hτ (a.tau_ge_initial hτ.le p), a.c_nonneg hc p,
    hasCostGrad_of_curv hcurv, ⟨f0, hf0⟩⟩

/-- On dropping the penalty the first objective scale is within the objective budget. -/
-- Sketch: OPT≤C(Pf⁰) and τ₀C(Pf⁰)≤1/10. The objective budget is at least 16.
theorem scale_at_drop {L ε : ℝ} (hcurv : CurvatureBound L I.totalCost)
    {f0 : Fin I.m → ℝ} (hf0 : I.StrictlyFeasible f0) {a : Schedule I}
    (ha : a.initial = startStage I f0 L) (hm : 1 ≤ (I.m : ℝ))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) : ScaleBound a ε (.objective 0) := by
  have hfeas : I.Feasible f0 := ⟨fun e => ⟨(hf0.1 e).1.le, (hf0.1 e).2.le⟩, hf0.2⟩
  have hopt := I.OPT_le hfeas
  have ht := start_scale_cost hcurv hf0
  have hscale := (mul_le_mul_of_nonneg_left hopt ht.1.le).trans ht.2
  change (a.stage (.objective 0)).tau * I.OPT ≤ 16 * I.m / ε
  rw [a.stage_drop 0, a.stage_initial, ha]
  apply hscale.trans
  rw [le_div_iff₀ hε0]
  linarith

/-- The uniform center-cost bound of the refinement contract at all phases. -/
-- Sketch: During penalty halvings use center_G_le_start. During the
-- objective phase use center_G_le_opt and the maintained τ·OPT bound.
theorem scheduled_center_cost {L ε : ℝ} (hcurv : CurvatureBound L I.totalCost)
    {f0 : Fin I.m → ℝ} (hf0 : I.StrictlyFeasible f0) {a : Schedule I}
    (ha : a.initial = startStage I f0 L) (hm : 1 ≤ (I.m : ℝ))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (p : Phase) (hscale : ScaleBound a ε p)
    {Xs : I.Coord → ℝ} (hXs : Center.IsCenter I (a.stage p) Xs) :
    I.Gval (a.stage p) Xs ≤ 20 * I.m / ε := by
  have hok := scheduled_stageOK hcurv hf0 ha p
  have hml : (I.m : ℝ) ≤ I.m / ε := by
    rw [le_div_iff₀ hε0]
    nlinarith only [hm, hε1, mul_nonneg (show 0 ≤ (I.m : ℝ) by positivity)
      (show 0 ≤ 1 - ε by linarith)]
  cases p with
  | penalty k =>
    have hτ : (a.stage (.penalty k)).tau = (startStage I f0 L).tau := by
      change a.initial.tau = _
      rw [ha]
    have hc : ∀ i, 0 ≤ a.initial.c i := by
      rw [ha]
      exact fun i => div_nonneg (I.mult_pos i).le ((liftStart_pos hf0) i).le
    have hcle : ∀ i, (a.stage (.penalty k)).c i ≤ (startStage I f0 L).c i := by
      rw [← ha]
      exact a.penalty_le_initial hc k
    have hG := (center_G_le_start hcurv hf0 _ hτ hok.c_nonneg hcle hok hXs).1
    change I.Gval (a.stage (.penalty k)) Xs ≤ 20 * I.m / ε
    have hnu : I.nu = 3 * I.m := rfl
    rw [hnu] at hG
    rw [mul_div_assoc]
    linarith
  | objective k =>
    have hG := center_G_le_opt _ (fun _ => rfl) hok hXs
    have hnu : I.nu = 3 * I.m := rfl
    rw [hnu] at hG
    change (a.stage (.objective k)).tau * I.OPT ≤ 16 * I.m / ε at hscale
    calc
      I.Gval (a.stage (.objective k)) Xs ≤
          (a.stage (.objective k)).tau * I.OPT + 3 * I.m := hG
      _ ≤ 16 * I.m / ε + 3 * I.m := add_le_add_left hscale _
      _ ≤ 20 * I.m / ε := by
        rw [mul_div_assoc, mul_div_assoc]
        linarith

/-- A stronger penalty estimate for halving c. At a center with penalty
a c⁰, 0 < a ≤ 1/2, the old penalty 2a c⁰ has total at most 2ν+1. -/
-- Sketch: Write S = Σ a c⁰_i V_i and T = Σ k_i X⁰_i/V_i.
-- The variational inequality gives S + T ≤ ν + aν + 1/10.
-- For t_i = V_i/X⁰_i, the square (a t_i−1)² gives
-- 1/t_i ≥ 2a−a²t_i. Thus T ≥ 2aν−aS. Combining yields
-- (1−a)(S−ν) ≤ 1/10, so S ≤ ν+1/5 and the old penalty is ≤ 2ν+1.
theorem center_old_penalty_le {L b : ℝ} (hcurv : CurvatureBound L I.totalCost)
    {f0 : Fin I.m → ℝ} (hf0 : I.StrictlyFeasible f0) {st : I.Stage}
    (htau : st.tau = (startStage I f0 L).tau)
    (hb0 : 0 < b) (hb1 : b ≤ 1 / 2)
    (hc : ∀ i, st.c i = b * (startStage I f0 L).c i)
    (hok : Center.StageOK I st (costGrad I.totalCost))
    {V : I.Coord → ℝ} (hV : Center.IsCenter I st V) :
    ∑ i, 2 * st.c i * V i ≤ 2 * I.nu + 1 := by
  let X0 := liftStart I f0
  let S := ∑ i, st.c i * V i
  let T := ∑ i, I.mult i * X0 i / V i
  have hX0 : I.Pos X0 := liftStart_pos hf0
  have hVpos := hV.2.1
  have hst := Center.center_variational hok hV (liftStart_onSlice hf0)
    (fun i => (hX0 i).le)
  have hG0 : I.Gval st X0 ≤ 1 / 10 + b * I.nu := by
    have hsum : ∑ i, st.c i * X0 i = b * I.nu := by
      rw [← I.sum_mult, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [hc i]
      change b * (I.mult i / X0 i) * X0 i = b * I.mult i
      field_simp [ne_of_gt (hX0 i)]
    unfold BlockInstance.Gval
    rw [hsum, htau]
    exact add_le_add_left (start_scale_cost hcurv hf0).2 _
  have hS : S ≤ I.Gval st V := by
    unfold BlockInstance.Gval
    have hC : 0 ≤ I.totalCost (I.loadOf V) := hcurv.2.2.1 _ (fun j => hVpos (.inr (.inr j)))
    have hp := mul_nonneg hok.tau_pos.le hC
    change S ≤ st.tau * I.totalCost (I.loadOf V) + S
    linarith
  have hvar : S + T ≤ I.nu + b * I.nu + 1 / 10 := by
    change I.Gval st V + T ≤ I.Gval st X0 + I.nu at hst
    linarith
  have hT : 2 * b * I.nu - b * S ≤ T := by
    dsimp only [S, T]
    rw [← I.sum_mult, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    let t := V i / X0 i
    have ht : 0 < t := div_pos (hVpos i) (hX0 i)
    have htangent : 2 * b - b ^ 2 * t ≤ 1 / t := by
      rw [le_div_iff₀ ht]
      nlinarith only [sq_nonneg (b * t - 1)]
    calc
      2 * b * I.mult i - b * (st.c i * V i) =
          I.mult i * (2 * b - b ^ 2 * t) := by
        rw [hc i]
        change _ * _ * _ - _ * (_ * (I.mult i / X0 i) * V i) = _
        dsimp only [t]
        ring
      _ ≤ I.mult i * (1 / t) := mul_le_mul_of_nonneg_left htangent (I.mult_pos i).le
      _ = I.mult i * X0 i / V i := by
        dsimp only [t]
        rw [one_div_div, mul_div_assoc]
  have hcombined : (1 - b) * (S - I.nu) ≤ 1 / 10 := by
    nlinarith only [hvar, hT]
  have hSbound : S ≤ I.nu + 1 / 5 := by
    by_contra! hbad
    have hmul := mul_pos (show 0 < 1 - b by linarith)
      (show 0 < S - I.nu - 1 / 5 by linarith)
    nlinarith only [hcombined, hmul, hb1]
  have hsum : ∑ i, 2 * st.c i * V i = 2 * S := by
    dsimp only [S]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [hsum]
  linarith

/-- Halving a scheduled penalty meets the stronger center bound of A3k. -/
-- Sketch: The new penalty multiplier is 1/2^(k+1)≤1/2. Apply
-- center_old_penalty_le, rewriting 2c_new pointwise as c_old.
theorem scheduled_halve_penalty {L : ℝ} (hcurv : CurvatureBound L I.totalCost)
    {f0 : Fin I.m → ℝ} (hf0 : I.StrictlyFeasible f0) {a : Schedule I}
    (ha : a.initial = startStage I f0 L) (k : ℕ)
    {V : I.Coord → ℝ} (hV : Center.IsCenter I (a.stage (.penalty (k + 1))) V) :
    ∑ i, (a.stage (.penalty k)).c i * V i ≤ 2 * I.nu + 1 := by
  have hok := scheduled_stageOK hcurv hf0 ha (.penalty (k + 1))
  have htau : (a.stage (.penalty (k + 1))).tau = (startStage I f0 L).tau := by
    change a.initial.tau = _
    rw [ha]
  let b : ℝ := 1 / 2 ^ (k + 1)
  have hb0 : 0 < b := by dsimp [b]; positivity
  have hb1 : b ≤ 1 / 2 := by
    have hpow : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    unfold b
    rw [div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ (k + 1)), pow_succ]
    linarith
  have hc : ∀ i, (a.stage (.penalty (k + 1))).c i = b * (startStage I f0 L).c i := by
    intro i
    change a.initial.c i / 2 ^ (k + 1) = _
    rw [ha]
    dsimp only [b]
    ring
  have h := center_old_penalty_le hcurv hf0 htau hb0 hb1 hc hok hV
  have heq : ∑ i, 2 * (a.stage (.penalty (k + 1))).c i * V i =
      ∑ i, (a.stage (.penalty k)).c i * V i := by
    apply sum_congr rfl
    intro i _
    rw [a.stage_halve k]
    change 2 * ((a.stage (.penalty k)).c i / 2) * V i = _
    ring
  rwa [heq] at h

end BlockFlow.Ipm.Driver
