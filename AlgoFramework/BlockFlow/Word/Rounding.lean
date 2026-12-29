import BlockFlow.Impl.Finite.OuterUpdate
import BlockFlow.Ipm.Transport
import BlockFlow.Ipm.Nonlinear.Facts
import BlockFlow.Ipm.Nonlinear.Problem
import BlockFlow.Ipm.Nonlinear.Trim
import BlockFlow.Ipm.Driver.OutwardTest
import BlockFlow.Ipm.Driver.GridExit
import BlockFlow.Rbcd.Scalar.GridSampler.Data

/-!
# WP1: rounding mathematics for the block-convex word route

Pure mathematics at `ℝ`; `WORD_RAM_PLAN.md` §6b.

* WP1b: the start scale may be any `τ` satisfying `StartTau`, in particular
  `1 / (10 L (1 + C0))` for a certified `C(z(f0)) ≤ C0 ≤ R`, or a power of two below it.
  Every later statement is phrased over `chosenScheduleAt`, so it applies to the exact,
  certified and power-of-two starts alike.
* WP1a: rounded readout. Trim: exact-load grouped trim.
* WP1c: sampling magnitudes from approximations.
* WP1d: outward certificate test and the rounded exit.

The whole interface and its proofs are in this file, so that the frozen signature check of
task WP1R sees every declaration.
-/

/-! # Definitions -/

namespace BlockFlow.Word

open Engine Engine.FixedGrid Engine.GridBracket
open BlockFlow.Impl BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Settings
open BlockFlow.Ipm BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver BlockFlow.Ipm.GridTrim
open BlockFlow.Ipm.Start BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep
open BlockFlow.Ipm.Certificate
open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Gen.ForestRouting
open BlockFlow.Algo BlockFlow.Rbcd Finset

variable {I : BlockInstance}

/-- The first stage with a chosen scale `τ`; the penalty is unchanged. -/
noncomputable def startStageAt (I : BlockInstance) (f0 : Fin I.m → ℝ) (τ : ℝ) : I.Stage where
  tau := τ
  c := fun i => I.mult i / liftStart I f0 i

/-- `τ = 1 / (10 L (1 + C0))`. -/
noncomputable def certTau (L C0 : ℝ) : ℝ := 1 / (10 * L * (1 + C0))

/-- The reciprocal of the first power of two at least `10 L (1 + C0)`. -/
noncomputable def powTau (L C0 : ℝ) : ℝ :=
  ((2 : ℝ) ^ Nat.clog 2 ⌈10 * L * (1 + C0)⌉₊)⁻¹

/-- The first stage built from a certified cost bound `C0`. -/
noncomputable def startStageWith (I : BlockInstance) (f0 : Fin I.m → ℝ) (L C0 : ℝ) : I.Stage :=
  startStageAt I f0 (certTau L C0)

/-- Power-of-two variant of `startStageWith`. -/
noncomputable def startStageWithPow (I : BlockInstance) (f0 : Fin I.m → ℝ) (L C0 : ℝ) :
    I.Stage :=
  startStageAt I f0 (powTau L C0)

/-- All that the analysis uses about the start scale. -/
structure StartTau (I : BlockInstance) (f0 : Fin I.m → ℝ) (L R τ : ℝ) : Prop where
  pos : 0 < τ
  lower : 1 / R ^ 7 ≤ τ
  le_one : τ ≤ 1
  cost : 10 * L * (τ * (1 + I.totalCost (I.load f0))) ≤ 1

/-- `chosenSchedule` with the start scale as a parameter. -/
noncomputable def chosenScheduleAt (I : BlockInstance) (f0 : Fin I.m → ℝ) (τ R : ℝ) :
    Schedule I where
  initial := startStageAt I f0 τ
  halvings := 8 * scaleBits R
  doublings := 12 * scaleBits R
  refinements := 169 * scaleBits R

/-- The schedule of a general problem with start scale `τ`. -/
noncomputable abbrev scheduleAt (d : Problem I) (τ : ℝ) : Schedule I :=
  chosenScheduleAt I d.f0 τ d.R

/-- The word trim: flows are lowered as in `lowerPoint`, while the slack and load words
are kept as stored. -/
noncomputable def exactPoint {C : ℕ} (x : IpmIn Nat I.n I.m I.J C I.K) (S : ℕ)
    (lam : Fin I.J → ℕ) : I.Coord → ℝ
  | .inl e => point S (lowerIndices x S lam (.inl e))
  | .inr (.inl e) => point S (x.slack e)
  | .inr (.inr j) => point S (x.load j)

end BlockFlow.Word

/-! # WP1b: the start scale and the schedule built on it -/

namespace BlockFlow.Word

open Engine Engine.FixedGrid Engine.GridBracket
open BlockFlow.Impl BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Settings
open BlockFlow.Ipm BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver BlockFlow.Ipm.GridTrim
open BlockFlow.Ipm.Start BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep
open BlockFlow.Ipm.Certificate
open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Gen.ForestRouting
open BlockFlow.Algo BlockFlow.Rbcd BlockFlow.Spec Finset

variable {I : BlockInstance}

/-! ## WP1b: start from a certified bound -/







private theorem load_cost_nonneg {f0 : Fin I.m → ℝ} {L : ℝ} (hf0 : I.StrictlyFeasible f0)
    (hcurv : CurvatureBound L I.totalCost) : 0 ≤ I.totalCost (I.load f0) :=
  hcurv.2.2.1 _ (fun j => liftStart_pos hf0 (.inr (.inr j)))

private theorem twenty_scale {R : ℝ} (hR : 2 ≤ R) :
    10 * R * (1 + R) ≤ R ^ 7 ∧ 2 * (10 * R * (1 + R)) ≤ R ^ 7 := by
  have h5 : (32 : ℝ) ≤ R ^ 5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hR 5
    norm_num at h
    exact h
  have h30 : 2 * (10 * R * (1 + R)) ≤ 30 * R ^ 2 := by nlinarith
  have h7 : 2 * (10 * R * (1 + R)) ≤ R ^ 7 := by
    apply h30.trans
    rw [show R ^ 7 = R ^ 5 * R ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg R)
  exact ⟨by nlinarith, h7⟩

/-- The curvature constant whose exact start scale is `τ`. -/
private noncomputable def widthL (I : BlockInstance) (f0 : Fin I.m → ℝ) (τ : ℝ) : ℝ :=
  1 / (10 * τ * (1 + I.totalCost (I.load f0)))

private theorem startStage_widthL {f0 : Fin I.m → ℝ} {L R τ : ℝ} (hf0 : I.StrictlyFeasible f0)
    (hcurv : CurvatureBound L I.totalCost) (hτ : StartTau I f0 L R τ) :
    startStage I f0 (widthL I f0 τ) = startStageAt I f0 τ := by
  have hC := load_cost_nonneg hf0 hcurv
  have h1 : (0 : ℝ) < 1 + I.totalCost (I.load f0) := by linarith
  have h2 := hτ.pos.ne'
  unfold startStage startStageAt
  congr 1
  unfold widthL
  field_simp

private theorem curv_widthL {f0 : Fin I.m → ℝ} {L R τ : ℝ} (hf0 : I.StrictlyFeasible f0)
    (hcurv : CurvatureBound L I.totalCost) (hτ : StartTau I f0 L R τ) :
    CurvatureBound (widthL I f0 τ) I.totalCost := by
  apply hcurv.mono
  have hC := load_cost_nonneg hf0 hcurv
  have h1 : (0 : ℝ) < 1 + I.totalCost (I.load f0) := by linarith
  have h2 := hτ.pos
  unfold widthL
  rw [le_div_iff₀ (by positivity)]
  linarith [hτ.cost, show L * (10 * τ * (1 + I.totalCost (I.load f0))) =
    10 * L * (τ * (1 + I.totalCost (I.load f0))) by ring]

private theorem schedule_widthL {f0 : Fin I.m → ℝ} {L R τ : ℝ} (hf0 : I.StrictlyFeasible f0)
    (hcurv : CurvatureBound L I.totalCost) (hτ : StartTau I f0 L R τ) :
    (chosenScheduleAt I f0 τ R).initial = startStage I f0 (widthL I f0 τ) :=
  (startStage_widthL hf0 hcurv hτ).symm

/-- The existing exact start is an instance. -/
theorem startTau_exact {f0 : Fin I.m → ℝ} {L ε δ R : ℝ} (hf0 : I.StrictlyFeasible f0)
    (hcurv : CurvatureBound L I.totalCost) (h : DataBounds I f0 L ε δ R) :
    StartTau I f0 L R (startStage I f0 L).tau := by
  obtain ⟨hlo, hhi⟩ := start_tau_bounds hf0 hcurv h
  have hC : 0 ≤ I.objective f0 := I.objective_nonneg (fun e => (hf0.1 e).1.le)
  have hL := hcurv.1
  refine ⟨(start_scale_cost hcurv hf0).1, hlo, hhi, le_of_eq ?_⟩
  change 10 * L * (1 / (10 * L * (1 + I.objective f0)) * (1 + I.objective f0)) = 1
  have h1 : (0 : ℝ) < 1 + I.objective f0 := by linarith
  have h2 : L ≠ 0 := by linarith
  field_simp

theorem startTau_certified {f0 : Fin I.m → ℝ} {L ε δ R C0 : ℝ} (hf0 : I.StrictlyFeasible f0)
    (hcurv : CurvatureBound L I.totalCost) (h : DataBounds I f0 L ε δ R)
    (hC0 : I.totalCost (I.load f0) ≤ C0) (hC0R : C0 ≤ R) :
    StartTau I f0 L R (certTau L C0) := by
  have hC := load_cost_nonneg hf0 hcurv
  have hL := hcurv.1
  have hR := h.two_le
  have hC0' : 0 ≤ C0 := hC.trans hC0
  have hden : 0 < 10 * L * (1 + C0) := by positivity
  have hD : 10 * L * (1 + C0) ≤ R ^ 7 :=
    le_trans (mul_le_mul (by linarith [h.curvature_le]) (by linarith)
      (by linarith) (by positivity)) (twenty_scale hR).1
  refine ⟨one_div_pos.mpr hden, one_div_le_one_div_of_le hden hD, ?_, ?_⟩
  · unfold certTau
    rw [div_le_one hden]
    nlinarith [mul_nonneg (show 0 ≤ L - 1 by linarith) hC0']
  · have heq : 10 * L * (certTau L C0 * (1 + I.totalCost (I.load f0))) =
        (1 + I.totalCost (I.load f0)) / (1 + C0) := by
      unfold certTau
      have h1 : (0 : ℝ) < 1 + C0 := by linarith
      have h2 : L ≠ 0 := by linarith
      field_simp
    rw [heq, div_le_one (by linarith)]
    linarith

theorem startTau_pow {f0 : Fin I.m → ℝ} {L ε δ R C0 : ℝ} (hf0 : I.StrictlyFeasible f0)
    (hcurv : CurvatureBound L I.totalCost) (h : DataBounds I f0 L ε δ R)
    (hC0 : I.totalCost (I.load f0) ≤ C0) (hC0R : C0 ≤ R) :
    StartTau I f0 L R (powTau L C0) := by
  have hC := load_cost_nonneg hf0 hcurv
  have hL := hcurv.1
  have hR := h.two_le
  have hC0' : 0 ≤ C0 := hC.trans hC0
  have hcert := startTau_certified hf0 hcurv h hC0 hC0R
  set x : ℝ := 10 * L * (1 + C0) with hx
  have hx10 : (10 : ℝ) ≤ x := by
    rw [hx]
    nlinarith [mul_nonneg (show 0 ≤ L - 1 by linarith) hC0']
  have hxR : x ≤ 10 * R * (1 + R) :=
    mul_le_mul (by linarith [h.curvature_le]) (by linarith) (by linarith) (by positivity)
  set n := ⌈x⌉₊ with hn
  have hxn : x ≤ n := Nat.le_ceil x
  have hnx : (n : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hn1 : 1 < n := by
    have : (1 : ℝ) < n := by linarith
    exact_mod_cast this
  have hlow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  have hhigh : 2 ^ (Nat.clog 2 n).pred < n := Nat.pow_pred_clog_lt_self (by norm_num) hn1
  have hk : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) hn1
  have hsplit : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n).pred := by
    rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hk]
  have hup : 2 ^ Nat.clog 2 n + 2 ≤ 2 * n := by omega
  have hPlo : x ≤ (2 : ℝ) ^ Nat.clog 2 n := hxn.trans (by exact_mod_cast hlow)
  have hPhi : (2 : ℝ) ^ Nat.clog 2 n ≤ 2 * x := by
    have : (2 : ℝ) ^ Nat.clog 2 n + 2 ≤ 2 * (n : ℝ) := by exact_mod_cast hup
    linarith
  have hP0 : (0 : ℝ) < 2 ^ Nat.clog 2 n := by positivity
  have hpow : powTau L C0 = ((2 : ℝ) ^ Nat.clog 2 n)⁻¹ := rfl
  have hle : powTau L C0 ≤ certTau L C0 := by
    rw [hpow]
    unfold certTau
    rw [← hx, one_div]
    exact inv_anti₀ (by linarith) hPlo
  have h20 : (2 : ℝ) ^ Nat.clog 2 n ≤ R ^ 7 := by
    have := (twenty_scale hR).2
    linarith
  refine ⟨by rw [hpow]; positivity, ?_, hle.trans hcert.le_one, ?_⟩
  · rw [hpow, one_div]
    exact inv_anti₀ hP0 h20
  · refine le_trans ?_ hcert.cost
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (by linarith))
      (by linarith)

theorem start_residual_at {f0 : Fin I.m → ℝ} {L R τ : ℝ}
    (hcurv : CurvatureBound L I.totalCost) (hf0 : I.StrictlyFeasible f0)
    (hτ : StartTau I f0 L R τ) :
    I.Pos (liftStart I f0) ∧
      I.weightedResidual (costGrad I.totalCost) (startStageAt I f0 τ)
        (liftStart I f0) (fun _ => 0) ≤ 1 / 2 := by
  rw [← startStage_widthL hf0 hcurv hτ]
  exact start_residual (curv_widthL hf0 hcurv hτ) hf0

theorem center_G_le_start_at {f0 : Fin I.m → ℝ} {L R τ : ℝ}
    (hcurv : CurvatureBound L I.totalCost) (hf0 : I.StrictlyFeasible f0)
    (hτ : StartTau I f0 L R τ) (st : I.Stage) (htau : st.tau = τ) (hc0 : ∀ i, 0 ≤ st.c i)
    (hcle : ∀ i, st.c i ≤ (startStageAt I f0 τ).c i)
    (hok : Center.StageOK I st (costGrad I.totalCost))
    {Xs : I.Coord → ℝ} (hXs : Center.IsCenter I st Xs) :
    I.Gval st Xs ≤ 2 * I.nu + 1 ∧
      ∑ i, I.mult i * liftStart I f0 i / Xs i ≤ 2 * I.nu + 1 := by
  rw [← startStage_widthL hf0 hcurv hτ] at hcle
  refine center_G_le_start (curv_widthL hf0 hcurv hτ) hf0 st ?_ hc0 hcle hok hXs
  rw [startStage_widthL hf0 hcurv hτ]
  exact htau

theorem start_J_at {f0 : Fin I.m → ℝ} {L R τ : ℝ}
    (hcurv : CurvatureBound L I.totalCost) (hf0 : I.StrictlyFeasible f0)
    (hτ : StartTau I f0 L R τ)
    (hok : Center.StageOK I (startStageAt I f0 τ) (costGrad I.totalCost))
    {Xs : I.Coord → ℝ} (hXs : Center.IsCenter I (startStageAt I f0 τ) Xs) :
    I.Jmeas (costGrad I.totalCost) (startStageAt I f0 τ) Xs (liftStart I f0) ≤ I.nu + 1 := by
  rw [← startStage_widthL hf0 hcurv hτ] at hok hXs ⊢
  exact start_J (curv_widthL hf0 hcurv hτ) hf0 hok hXs

theorem start_inv_at {f0 : Fin I.m → ℝ} {L R τ ε : ℝ}
    (hcurv : CurvatureBound L I.totalCost) (hf0 : I.StrictlyFeasible f0)
    (hτ : StartTau I f0 L R τ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hm : 1 ≤ (I.m : ℝ))
    (hok : Center.StageOK I (startStageAt I f0 τ) (costGrad I.totalCost)) :
    IpmInv I (costGrad I.totalCost) ε
      ⟨liftStart I f0, fun _ => 0, startStageAt I f0 τ, 9 * I.m⟩ := by
  rw [← startStage_widthL hf0 hcurv hτ] at hok ⊢
  exact BlockFlow.Ipm.Loop.start_inv (curv_widthL hf0 hcurv hτ) hf0 hε0 hε1 hm rfl hok

/-- WP1b headline: `StageStart.start_inv` for the certified start. -/
theorem start_inv_certified {f0 : Fin I.m → ℝ} {L ε δ R C0 : ℝ}
    (hcurv : CurvatureBound L I.totalCost) (hf0 : I.StrictlyFeasible f0)
    (h : DataBounds I f0 L ε δ R) (hC0 : I.totalCost (I.load f0) ≤ C0) (hC0R : C0 ≤ R)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hm : 1 ≤ (I.m : ℝ))
    (hok : Center.StageOK I (startStageWith I f0 L C0) (costGrad I.totalCost)) :
    IpmInv I (costGrad I.totalCost) ε
      ⟨liftStart I f0, fun _ => 0, startStageWith I f0 L C0, 9 * I.m⟩ :=
  start_inv_at hcurv hf0 (startTau_certified hf0 hcurv h hC0 hC0R) hε0 hε1 hm hok

/-! ### The chosen schedule over an admissible start scale -/


theorem chosenSchedule_eq_at (f0 : Fin I.m → ℝ) (L R : ℝ) :
    chosenSchedule I f0 L R = chosenScheduleAt I f0 (startStage I f0 L).tau R := rfl

section Schedule

variable {f0 : Fin I.m → ℝ} {L ε δ R τ : ℝ}
  (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
  (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R) (hτ : StartTau I f0 L R τ)

include hf0 hcurv hτ in
theorem scheduled_stageOK_at (p : Phase) :
    Center.StageOK I ((chosenScheduleAt I f0 τ R).stage p) (costGrad I.totalCost) := by
  exact scheduled_stageOK (curv_widthL hf0 hcurv hτ) hf0 (schedule_widthL hf0 hcurv hτ) p

include h hτ in
theorem chosen_tau_bounds_at (p : Phase) (hp : (chosenScheduleAt I f0 τ R).Valid p) :
    1 / dyadicScale R ^ 7 ≤ ((chosenScheduleAt I f0 τ R).stage p).tau ∧
      ((chosenScheduleAt I f0 τ R).stage p).tau ≤ dyadicScale R ^ 12 := by
  let B := dyadicScale R
  let a := chosenScheduleAt I f0 τ R
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hR0 : 0 < R := by linarith [h.two_le]
  have hlo0 : 1 / B ^ 7 ≤ τ :=
    (one_div_le_one_div_of_le (pow_pos hR0 7)
      (pow_le_pow_left₀ hR0.le (le_dyadicScale R) 7)).trans hτ.lower
  have hlo : 1 / B ^ 7 ≤ (a.stage p).tau := hlo0.trans (a.tau_ge_initial hτ.pos.le p)
  refine ⟨hlo, ?_⟩
  cases p with
  | penalty k =>
    exact hτ.le_one.trans (one_le_pow₀ (by linarith [hB.two_le]))
  | objective k =>
    change k ≤ 12 * scaleBits R at hp
    change 2 ^ k * τ ≤ B ^ 12
    calc
      2 ^ k * τ ≤ 2 ^ k * 1 := mul_le_mul_of_nonneg_left hτ.le_one (by positivity)
      _ ≤ B ^ 12 := by
        rw [mul_one, dyadicScale_pow]
        exact pow_le_pow_right₀ (by norm_num) hp

include hf0 hcurv hm hτ in
theorem scheduled_center_cost_at (hε0 : 0 < ε) (hε1 : ε ≤ 1) (p : Phase)
    (hscale : ScaleBound (chosenScheduleAt I f0 τ R) ε p) {Xs : I.Coord → ℝ}
    (hXs : Center.IsCenter I ((chosenScheduleAt I f0 τ R).stage p) Xs) :
    I.Gval ((chosenScheduleAt I f0 τ R).stage p) Xs ≤ 20 * I.m / ε := by
  exact scheduled_center_cost (curv_widthL hf0 hcurv hτ) hf0 (schedule_widthL hf0 hcurv hτ)
    hm hε0 hε1 p hscale hXs

include hf0 hcurv hτ in
theorem scheduled_halve_penalty_at (k : ℕ) {V : I.Coord → ℝ}
    (hV : Center.IsCenter I ((chosenScheduleAt I f0 τ R).stage (.penalty (k + 1))) V) :
    ∑ i, ((chosenScheduleAt I f0 τ R).stage (.penalty k)).c i * V i ≤ 2 * I.nu + 1 := by
  exact scheduled_halve_penalty (curv_widthL hf0 hcurv hτ) hf0
    (schedule_widthL hf0 hcurv hτ) k hV

include hf0 h in
theorem chosen_drop_bound_at {X : I.Coord → ℝ} (hs : I.OnSlice X) (hp : I.Pos X) :
    ∑ i, ((chosenScheduleAt I f0 τ R).stage
      (.penalty (chosenScheduleAt I f0 τ R).halvings)).c i * X i ≤ 1 := by
  exact chosen_drop_bound (L := L) hf0 h hs hp

include hf0 hcurv hm h hτ in
theorem chosen_schedule_bounds_at (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) :
    ScheduleBounds (chosenScheduleAt I f0 τ R) ε δ (precision R) := by
  have hcap : 8 * I.m ≤
      ((chosenScheduleAt I f0 τ R).stage (.objective (12 * scaleBits R))).tau * δ := by
    have htau := (chosen_tau_bounds_at h hτ (.objective 0) (Nat.zero_le _)).1
    change 1 / dyadicScale R ^ 7 ≤ 2 ^ 0 * τ at htau
    rw [pow_zero, one_mul] at htau
    let B := dyadicScale R
    have hB := h.mono (le_dyadicScale R)
    have hB0 : 0 < B := by linarith [hB.two_le]
    have hδinv := h.mono (le_dyadicScale R) |>.two_le
    have hδlo : 1 / B ≤ δ := by
      have := h.inv_delta_le.trans (le_dyadicScale R)
      rw [← one_div, div_le_iff₀ hδ] at this
      rw [div_le_iff₀ hB0]
      linarith
    have h3 : (8 : ℝ) ≤ B ^ 3 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 3
      norm_num at hh
      exact hh
    change 8 * I.m ≤ ((2 : ℝ) ^ (12 * scaleBits R) * τ) * δ
    rw [← dyadicScale_pow R 12]
    calc
      8 * I.m ≤ 8 * B := by linarith [hB.edges_le]
      _ ≤ B ^ 4 := by
        rw [show B ^ 4 = B ^ 3 * B by ring]
        exact mul_le_mul_of_nonneg_right h3 hB0.le
      _ = B ^ 12 * (1 / B ^ 7) * (1 / B) := by field_simp
      _ ≤ B ^ 12 * τ * δ := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left htau (pow_nonneg hB0.le 12)
        · exact hδlo
        · positivity
        · exact mul_nonneg (pow_nonneg hB0.le _) hτ.pos.le
  exact ⟨hε0, hε1, hδ, (chosen_precision_bounds h).1,
    Nat.mul_pos (by decide) (scaleBits_pos h.two_le), chosen_accuracy h,
    scale_at_drop (curv_widthL hf0 hcurv hτ) hf0 (schedule_widthL hf0 hcurv hτ) hm hε0 hε1,
    hcap⟩

theorem chosen_gamma_bounds_at (hR : 2 ≤ R) (hm' : 1 ≤ (I.m : ℝ)) (r : ℕ) :
    1 / dyadicScale R ^ 169 ≤ (chosenScheduleAt I f0 τ R).gamma r ∧
      (chosenScheduleAt I f0 τ R).gamma r ≤ 9 * I.m := by
  exact chosen_gamma_bounds (I := I) (f0 := f0) (L := 0) hR hm' r

include hf0 hcurv hm h hτ in
theorem chosen_center_lower_at (p : Phase) (hp : (chosenScheduleAt I f0 τ R).Valid p)
    {Xs : I.Coord → ℝ}
    (hXs : Center.IsCenter I ((chosenScheduleAt I f0 τ R).stage p) Xs) :
    ∀ i, 1 / exitScale R ≤ Xs i := by
  let B := dyadicScale R
  let a := chosenScheduleAt I f0 τ R
  let st := a.stage p
  let X0 := liftStart I f0
  let D := I.Gval st X0 + I.nu
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hX0 : I.Pos X0 := liftStart_pos hf0
  have hok := scheduled_stageOK_at hf0 hcurv hτ p
  have hτ := chosen_tau_bounds_at h hτ p hp
  have hc0 : ∀ i, 0 ≤ a.initial.c i := fun i => div_nonneg (I.mult_pos i).le (hX0 i).le
  have hcle : ∀ i, st.c i ≤ a.initial.c i := by
    dsimp only [st]
    cases p with
    | penalty k => exact a.penalty_le_initial hc0 k
    | objective k => exact hc0
  have hsum : ∑ i, st.c i * X0 i ≤ I.nu := by
    rw [← I.sum_mult]
    apply sum_le_sum
    intro i _
    calc
      st.c i * X0 i ≤ a.initial.c i * X0 i :=
        mul_le_mul_of_nonneg_right (hcle i) (hX0 i).le
      _ = I.mult i := by
        change I.mult i / X0 i * X0 i = _
        exact div_mul_cancel₀ _ (ne_of_gt (hX0 i))
  have hC0 := I.objective_nonneg (fun e => (hf0.1 e).1.le)
  have hcost : st.tau * I.objective f0 ≤ B ^ 13 := by
    rw [pow_succ]
    exact mul_le_mul hτ.2 hB.cost_le hC0 (pow_nonneg hB0.le 12)
  have hG : I.Gval st X0 ≤ B ^ 13 + I.nu := by
    exact add_le_add hcost hsum
  have hD0 : 0 < D := by
    have hG0 := Center.Gval_nonneg I st hok.tau_pos hok.c_nonneg (fun i => (hX0 i).le)
    have hnu : I.nu = 3 * I.m := rfl
    dsimp only [D]
    linarith
  have hDle : D ≤ B ^ 16 := by
    have h6 : (6 : ℝ) ≤ B ^ 12 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 12
      norm_num at hh
      linarith
    have h2 : (2 : ℝ) ≤ B ^ 3 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 3
      norm_num at hh
      linarith
    have hnu : I.nu = 3 * I.m := rfl
    calc
      D ≤ B ^ 13 + 6 * B := by dsimp only [D]; linarith [hB.edges_le]
      _ ≤ 2 * B ^ 13 := by
        have hh := mul_le_mul_of_nonneg_right h6 hB0.le
        have hh' : 6 * B ≤ B ^ 13 := by simpa only [pow_succ] using hh
        linarith only [hh']
      _ ≤ B ^ 16 := by
        rw [show B ^ 16 = B ^ 3 * B ^ 13 by ring]
        exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hB0.le 13)
  intro i
  have hlower := center_lower hcurv hf0 st hok.tau_pos.le hok.c_nonneg hok hXs i
  change 1 / B ^ 18 ≤ Xs i
  calc
    1 / B ^ 18 = (1 / B ^ 2) / B ^ 16 := by rw [div_div, ← pow_add]
    _ ≤ (1 / B ^ 2) / D := by
      exact div_le_div_of_nonneg_left (by positivity) hD0 hDle
    _ ≤ X0 i / D := div_le_div_of_nonneg_right (liftStart_lower hf0 hB i) hD0.le
    _ ≤ Xs i := hlower

include hf0 hcurv hm h hτ in
theorem chosen_center_grid_lower_at (p : Phase) (hp : (chosenScheduleAt I f0 τ R).Valid p)
    {Xs : I.Coord → ℝ}
    (hXs : Center.IsCenter I ((chosenScheduleAt I f0 τ R).stage p) Xs) :
    ∀ i, 1 / gridExitScale R ≤ Xs i := by
  let B := dyadicScale R
  let a := chosenScheduleAt I f0 τ R
  let st := a.stage p
  let X0 := liftStart I f0
  let D := I.Gval st X0 + I.nu
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hX0 : I.Pos X0 := liftStart_pos hf0
  have hok := scheduled_stageOK_at hf0 hcurv hτ p
  have hτ := chosen_tau_bounds_at h hτ p hp
  have hc0 : ∀ i, 0 ≤ a.initial.c i := fun i => div_nonneg (I.mult_pos i).le (hX0 i).le
  have hcle : ∀ i, st.c i ≤ a.initial.c i := by
    dsimp only [st]
    cases p with
    | penalty k => exact a.penalty_le_initial hc0 k
    | objective k => exact hc0
  have hsum : ∑ i, st.c i * X0 i ≤ I.nu := by
    rw [← I.sum_mult]
    apply sum_le_sum
    intro i _
    calc
      _ ≤ a.initial.c i * X0 i := mul_le_mul_of_nonneg_right (hcle i) (hX0 i).le
      _ = I.mult i := by
        change I.mult i / X0 i * X0 i = I.mult i
        exact div_mul_cancel₀ _ (hX0 i).ne'
  have hC0 := I.objective_nonneg (fun e => (hf0.1 e).1.le)
  have hcost : st.tau * I.objective f0 ≤ B ^ 13 := by
    rw [pow_succ]
    exact mul_le_mul hτ.2 hB.cost_le hC0 (pow_nonneg hB0.le 12)
  have hG : I.Gval st X0 ≤ B ^ 13 + I.nu := add_le_add hcost hsum
  have hD0 : 0 < D := by
    have hG0 := Center.Gval_nonneg I st hok.tau_pos hok.c_nonneg (fun i => (hX0 i).le)
    have hnu : I.nu = 3 * I.m := rfl
    dsimp only [D]
    linarith
  have hDle : D ≤ B ^ 14 := by
    have h6 : (6 : ℝ) ≤ B ^ 12 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 12
      norm_num at hh
      linarith
    have hnu : I.nu = 3 * I.m := rfl
    calc
      D ≤ B ^ 13 + 6 * B := by dsimp only [D]; linarith [hB.edges_le]
      _ ≤ 2 * B ^ 13 := by
        have hh := mul_le_mul_of_nonneg_right h6 hB0.le
        have hh' : 6 * B ≤ B ^ 13 := by simpa only [pow_succ] using hh
        linarith
      _ ≤ B ^ 14 := by
        rw [show B ^ 14 = B * B ^ 13 by ring]
        exact mul_le_mul_of_nonneg_right hB.two_le (pow_nonneg hB0.le 13)
  intro i
  have hlower := center_lower hcurv hf0 st hok.tau_pos.le hok.c_nonneg hok hXs i
  change 1 / B ^ 16 ≤ Xs i
  calc
    1 / B ^ 16 = (1 / B ^ 2) / B ^ 14 := by rw [div_div, ← pow_add]
    _ ≤ (1 / B ^ 2) / D := div_le_div_of_nonneg_left (by positivity) hD0 hDle
    _ ≤ X0 i / D := div_le_div_of_nonneg_right (liftStart_lower hf0 hB i) hD0.le
    _ ≤ Xs i := hlower

include h hτ in
theorem chosen_gap_precision_at (hδ : 0 < δ) (p : Phase)
    (hp : (chosenScheduleAt I f0 τ R).Valid p) :
    10000 * (I.m : ℝ) ^ 3 * exitScale R ^ 3 * precision R ≤
      δ * ((chosenScheduleAt I f0 τ R).stage p).tau / 8 := by
  let B := dyadicScale R
  let st := (chosenScheduleAt I f0 τ R).stage p
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hτ := (chosen_tau_bounds_at h hτ p hp).1
  have hδinv := hB.inv_delta_le
  rw [← one_div, div_le_iff₀ hδ] at hδinv
  have hδlo : 1 / B ≤ δ := by rw [div_le_iff₀ hB0]; linarith
  have hpow14 : (10000 : ℝ) ≤ B ^ 14 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 14
    norm_num at hh
    linarith
  have hpow3 : (8 : ℝ) ≤ B ^ 3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 3
    norm_num at hh
    exact hh
  have hmul : 1 / B ^ 8 ≤ δ * st.tau := by
    rw [show 1 / B ^ 8 = (1 / B) * (1 / B ^ 7) by ring]
    exact mul_le_mul hδlo hτ (by positivity) hδ.le
  change 10000 * (I.m : ℝ) ^ 3 * (B ^ 18) ^ 3 * (1 / B ^ 82) ≤ δ * st.tau / 8
  calc
    10000 * (I.m : ℝ) ^ 3 * (B ^ 18) ^ 3 * (1 / B ^ 82) ≤
        10000 * B ^ 3 * (B ^ 18) ^ 3 * (1 / B ^ 82) := by
      have hh := pow_le_pow_left₀ (Nat.cast_nonneg I.m) hB.edges_le 3
      gcongr
    _ = 10000 / B ^ 25 := by field_simp
    _ ≤ B ^ 14 / B ^ 25 := div_le_div_of_nonneg_right hpow14 (pow_nonneg hB0.le 25)
    _ = 1 / B ^ 11 := by field_simp
    _ ≤ (1 / B ^ 8) / 8 := by
      rw [div_div]
      apply one_div_le_one_div_of_le (by positivity)
      rw [show B ^ 11 = B ^ 8 * B ^ 3 by ring]
      exact mul_le_mul_of_nonneg_left hpow3 (pow_nonneg hB0.le 8)
    _ ≤ δ * st.tau / 8 := div_le_div_of_nonneg_right hmul (by norm_num)

include h hτ in
theorem chosen_grid_gap_precision_at (hδ : 0 < δ) (p : Phase)
    (hp : (chosenScheduleAt I f0 τ R).Valid p) :
    10000 * (I.m : ℝ) ^ 3 * gridExitScale R ^ 3 * precision R ≤
      δ * ((chosenScheduleAt I f0 τ R).stage p).tau / 32 := by
  let B := dyadicScale R
  let st := (chosenScheduleAt I f0 τ R).stage p
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hτ := (chosen_tau_bounds_at h hτ p hp).1
  have hδinv := hB.inv_delta_le
  rw [← one_div, div_le_iff₀ hδ] at hδinv
  have hδlo : 1 / B ≤ δ := by rw [div_le_iff₀ hB0]; linarith
  have hpow14 : (10000 : ℝ) ≤ B ^ 14 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 14
    norm_num at hh
    linarith
  have hpow5 : (32 : ℝ) ≤ B ^ 5 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 5
    norm_num at hh
    exact hh
  have hmul : 1 / B ^ 8 ≤ δ * st.tau := by
    rw [show 1 / B ^ 8 = (1 / B) * (1 / B ^ 7) by ring]
    exact mul_le_mul hδlo hτ (by positivity) hδ.le
  change 10000 * (I.m : ℝ) ^ 3 * (B ^ 16) ^ 3 * (1 / B ^ 82) ≤ δ * st.tau / 32
  calc
    _ ≤ 10000 * B ^ 3 * (B ^ 16) ^ 3 * (1 / B ^ 82) := by
      have hh := pow_le_pow_left₀ (Nat.cast_nonneg I.m) hB.edges_le 3
      gcongr
    _ = 10000 / B ^ 31 := by field_simp
    _ ≤ B ^ 14 / B ^ 31 := div_le_div_of_nonneg_right hpow14 (pow_nonneg hB0.le _)
    _ = 1 / B ^ 17 := by field_simp
    _ ≤ 1 / B ^ 13 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith [hB.two_le]) (by decide))
    _ ≤ (1 / B ^ 8) / 32 := by
      rw [div_div]
      apply one_div_le_one_div_of_le (by positivity)
      rw [show B ^ 13 = B ^ 8 * B ^ 5 by ring]
      exact mul_le_mul_of_nonneg_left hpow5 (pow_nonneg hB0.le 8)
    _ ≤ _ := div_le_div_of_nonneg_right hmul (by norm_num)

include hf0 hcurv hm h hτ in
theorem scheduled_point_bounds_at (p : Phase) (hp : (chosenScheduleAt I f0 τ R).Valid p)
    {X : I.Coord → ℝ} (hX : I.Pos X)
    (hJ : ∀ Xs, Center.IsCenter I ((chosenScheduleAt I f0 τ R).stage p) Xs →
      I.Jmeas (costGrad I.totalCost) ((chosenScheduleAt I f0 τ R).stage p) Xs X ≤ 50 * I.m) :
    ∀ i, 1 / dyadicScale R ^ 25 ≤ X i ∧ X i ≤ dyadicScale R ^ 10 := by
  let B := dyadicScale R
  let a := chosenScheduleAt I f0 τ R
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hok := scheduled_stageOK_at hf0 hcurv hτ p
  obtain ⟨Xs, hXs, _⟩ := Center.exists_unique_center hok
  have hlo := chosen_center_lower_at hf0 hcurv hm h hτ p hp hXs
  have hhi := slice_upper hB hXs.1 hXs.2.1
  have h51 : (51 : ℝ) ≤ B ^ 6 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 6
    norm_num at hh
    linarith
  have hbound : 50 * (I.m : ℝ) + 2 ≤ B ^ 7 := calc
    50 * (I.m : ℝ) + 2 ≤ 51 * B := by linarith [hB.two_le, hB.edges_le]
    _ ≤ B ^ 7 := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h51 hB0.le
  intro i
  obtain ⟨hup, hdown⟩ := ratio_bounds_of_progress hcurv _ hok.tau_pos hXs.2.1 hX (hJ Xs hXs) i
  have hup' := hup.trans hbound
  have hdown' := hdown.trans hbound
  rw [div_le_iff₀ (hXs.2.1 i)] at hup'
  rw [div_le_iff₀ (hX i)] at hdown'
  change 1 / B ^ 25 ≤ X i ∧ X i ≤ B ^ 10
  constructor
  · have hh : 1 / B ^ 18 ≤ B ^ 7 * X i := (hlo i).trans hdown'
    calc
      1 / B ^ 25 = (1 / B ^ 18) / B ^ 7 := by rw [div_div, ← pow_add]
      _ ≤ X i := by rw [div_le_iff₀ (pow_pos hB0 _)]; linarith [mul_comm (X i) (B ^ 7)]
  · calc
      X i ≤ B ^ 7 * Xs i := hup'
      _ ≤ B ^ 7 * B ^ 3 := mul_le_mul_of_nonneg_left (hhi i) (pow_nonneg hB0.le _)
      _ = B ^ 10 := by ring

include hf0 hcurv hm h hτ in
theorem trimmed_point_bounds_at {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv (chosenScheduleAt I f0 τ R) (costGrad I.totalCost) ε p r s)
    {lam : Fin I.J → ℝ} (hlam : TrimOK s lam) :
    ∀ i, 1 / dyadicScale R ^ 25 ≤ (trimState s lam).X i ∧
      (trimState s lam).X i ≤ dyadicScale R ^ 10 := by
  have ht := active_trim_invariant hcurv hm hs hlam
  apply scheduled_point_bounds_at hf0 hcurv hm h hτ p hs.valid ht.pos
  intro Xs hXs
  rw [← hs.stage_eq] at hXs ⊢
  exact (ht.progress Xs hXs).trans ht.gamma_le

private theorem active_point_bounds_at {f0 : Fin I.m → ℝ} {L ε δ R τ : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R) (hτ : StartTau I f0 L R τ)
    {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv (chosenScheduleAt I f0 τ R) (costGrad I.totalCost) ε p r s) :
    ∀ i, 1 / dyadicScale R ^ 25 ≤ s.X i ∧ s.X i ≤ dyadicScale R ^ 10 := by
  apply scheduled_point_bounds_at hf0 hcurv hm h hτ p hs.valid hs.ipm.2.1
  intro Xs hXs
  rw [← hs.stage_eq] at hXs ⊢
  exact (hs.ipm.2.2.2.2.2.2 Xs hXs).trans hs.ipm.2.2.2.1

private theorem active_flow_load_upper_at {f0 : Fin I.m → ℝ} {L ε δ R τ : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R) (hτ : StartTau I f0 L R τ)
    {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv (chosenScheduleAt I f0 τ R) (costGrad I.totalCost) ε p r s)
    (j : Fin I.J) :
    I.P (I.flowOf s.X) j ≤ dyadicScale R ^ 12 := by
  let B := dyadicScale R
  have hB := h.mono (le_dyadicScale R)
  have hx := active_point_bounds_at hf0 hcurv hm h hτ hs
  have hX := hs.ipm.2.1
  have hB0 : 0 ≤ B := by linarith [hB.two_le]
  unfold BlockInstance.P
  calc
    ∑ e with I.group e = j, I.coeff e * I.flowOf s.X e ≤ ∑ _e : Fin I.m, B ^ 11 := by
      apply le_trans (sum_le_sum _)
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => pow_nonneg hB0 _))
      intro e _
      rw [show B ^ 11 = B * B ^ 10 by ring]
      exact mul_le_mul (hB.coeff_le e) (hx (.inl e)).2 (hX (.inl e)).le hB0
    _ = I.m * B ^ 11 := by simp
    _ ≤ B ^ 12 := by
      rw [show B ^ 12 = B * B ^ 11 by ring]
      exact mul_le_mul_of_nonneg_right hB.edges_le (pow_nonneg hB0 _)

private theorem active_trimDepth_le_at {f0 : Fin I.m → ℝ} {L ε δ R τ : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R) (hτ : StartTau I f0 L R τ)
    {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv (chosenScheduleAt I f0 τ R) (costGrad I.totalCost) ε p r s) :
    trimDepth s ≤ 75 * scaleBits R := by
  let B := dyadicScale R
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hx := active_point_bounds_at hf0 hcurv hm h hτ hs
  have hratio (j : Fin I.J) : I.P (I.flowOf s.X) j / I.loadOf s.X j ≤ B ^ 37 := by
    have hz : 0 < I.loadOf s.X j := hs.ipm.2.1 (.inr (.inr j))
    rw [div_le_iff₀ hz]
    have hmul := mul_le_mul_of_nonneg_left (hx (.inr (.inr j))).1 (pow_nonneg hB0.le 37)
    have heq : B ^ 37 * (1 / B ^ 25) = B ^ 12 := by field_simp
    rw [heq] at hmul
    exact (active_flow_load_upper_at hf0 hcurv hm h hτ hs j).trans hmul
  have hratio0 (j : Fin I.J) : 0 ≤ I.P (I.flowOf s.X) j / I.loadOf s.X j := by
    apply div_nonneg _ (hs.ipm.2.1 (.inr (.inr j))).le
    unfold BlockInstance.P
    exact sum_nonneg fun e _ => mul_nonneg (I.coeff_pos e).le (hs.ipm.2.1 (.inl e)).le
  have hsum : ∑ j, (I.groupSize j : ℝ) * (I.P (I.flowOf s.X) j / I.loadOf s.X j) ^ 2 ≤ B ^ 75 := by
    calc
      ∑ j, (I.groupSize j : ℝ) * (I.P (I.flowOf s.X) j / I.loadOf s.X j) ^ 2 ≤
          ∑ j, (I.groupSize j : ℝ) * B ^ 74 := by
        apply sum_le_sum
        intro j _
        rw [show B ^ 74 = (B ^ 37) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hratio0 j) (hratio j) 2)
          (Nat.cast_nonneg _)
      _ = I.m * B ^ 74 := by rw [← sum_mul, groupSize_sum]
      _ ≤ B ^ 75 := by
        rw [show B ^ 75 = B * B ^ 74 by ring]
        exact mul_le_mul_of_nonneg_right hB.edges_le (pow_nonneg hB0.le 74)
  unfold trimDepth scaleBits
  apply Nat.clog_le_of_le_pow
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow, Nat.cast_ofNat]
  change _ ≤ (2 : ℝ) ^ (75 * scaleBits R)
  rw [← dyadicScale_pow]
  exact hsum

include hf0 hcurv hm h hτ in
theorem multipliers_ok_at {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv (chosenScheduleAt I f0 τ R) (costGrad I.totalCost) ε p r s) :
    TrimOK s (BlockFlow.Ipm.Nonlinear.multipliers R s) := by
  apply evalExact_of_link (trimLamM_spec (groupView I) s.X hs.ipm.2.1 s.y
    ⟨s.st.tau,s.st.c⟩ (fun _ => s.st.tau) [] _ (trimFrame_rep s) (75 * scaleBits R) ?_)
  intro j
  have hp : 0 < I.loadOf s.X j := hs.ipm.2.1 (.inr (.inr j))
  have hd := active_trimDepth_le_at hf0 hcurv hm h hτ hs
  have hnb := trimDepth_spec hs.ipm.2.1 j
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd)).trans hnb

end Schedule


end BlockFlow.Word

/-! # WP1b: stage transitions and the exit for that schedule -/

namespace BlockFlow.Word

open Engine Engine.FixedGrid Engine.GridBracket
open BlockFlow.Impl BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Settings
open BlockFlow.Ipm BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver BlockFlow.Ipm.GridTrim
open BlockFlow.Ipm.Start BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep
open BlockFlow.Ipm.Certificate
open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Gen.ForestRouting
open BlockFlow.Algo BlockFlow.Rbcd BlockFlow.Spec Finset
open BlockFlow.Ipm.Nonlinear.Exit BlockFlow.Ipm.Exit BlockFlow.Ipm.CenterGap

variable {I : BlockInstance}

/-! ## WP1b: start from a certified bound -/







private theorem chosen_objective_envelope_at {f0 : Fin I.m → ℝ} {L ε δ R τ : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (h : DataBounds I f0 L ε δ R) (hτ : StartTau I f0 L R τ) (k : ℕ) (hk : k ≤ (chosenScheduleAt
        I f0 τ R).doublings)
    {U : I.Coord → ℝ} (hU : Center.IsCenter I ((chosenScheduleAt I f0 τ R).stage (.objective k))
        U) :
    I.Gval ((chosenScheduleAt I f0 τ R).stage (.objective k)) U ≤ dyadicScale R ^ 14 := by
  let B := dyadicScale R
  let a := chosenScheduleAt I f0 τ R
  let st := a.stage (.objective k)
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 ≤ B := by linarith [hB.two_le]
  have hok := scheduled_stageOK_at hf0 hcurv hτ (.objective k)
  have hv := center_G_le_opt st (fun _ => rfl) hok hU
  have hf : I.Feasible f0 := ⟨fun e => ⟨(hf0.1 e).1.le, (hf0.1 e).2.le⟩, hf0.2⟩
  have hOPT := (I.OPT_le hf).trans hB.cost_le
  have hτ := (chosen_tau_bounds_at h hτ (.objective k) hk).2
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

private theorem penalty_center_cost_at {f0 : Fin I.m → ℝ} {L R τ : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost) (hτ : StartTau I f0 L R τ)
    (k : ℕ) {U : I.Coord → ℝ}
    (hU : Center.IsCenter I ((chosenScheduleAt I f0 τ R).stage (.penalty k)) U) :
    I.Gval ((chosenScheduleAt I f0 τ R).stage (.penalty k)) U ≤ 2 * I.nu + 1 := by
  let a := chosenScheduleAt I f0 τ R
  have hc0 : ∀ i, 0 ≤ a.initial.c i :=
    fun i => div_nonneg (I.mult_pos i).le ((liftStart_pos hf0) i).le
  have hok := scheduled_stageOK_at hf0 hcurv hτ (.penalty k)
  exact (center_G_le_start_at hcurv hf0 hτ (a.stage (.penalty k)) rfl hok.c_nonneg
    (a.penalty_le_initial hc0 k) hok hU).1

private theorem chosen_halve_inv_at {f0 : Fin I.m → ℝ} {L ε δ R τ : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R) (hτ : StartTau I f0 L R τ) (k : ℕ) (s :
        IpmState I)
    (hs : s.st = (chosenScheduleAt I f0 τ R).stage (.penalty k))
    (hinv : IpmInv I (costGrad I.totalCost) ε s) (hΓ : s.Γ ≤ precision R ^ 2) :
    IpmInv I (costGrad I.totalCost) ε
      (enterStage (chosenScheduleAt I f0 τ R) (.penalty (k + 1)) s.X s.y) := by
  let a := chosenScheduleAt I f0 τ R
  change s.st = a.stage (.penalty k) at hs
  obtain ⟨U, hU⟩ := (center_facts hinv).1
  have hGU : I.Gval s.st U ≤ 2 * I.nu + 1 := by
    rw [hs] at hU ⊢
    exact penalty_center_cost_at hf0 hcurv hτ k hU
  have hstage : a.stage (.penalty (k + 1)) = ⟨s.st.tau, fun i => s.st.c i / 2⟩ := by
    rw [a.stage_halve k, ← hs]
  have hV : ∀ V, Center.IsCenter I ⟨s.st.tau, fun i => s.st.c i / 2⟩ V →
      ∑ i, s.st.c i * V i ≤ 2 * I.nu + 1 := by
    intro V hVc
    rw [← hstage] at hVc
    rw [hs]
    exact scheduled_halve_penalty_at hf0 hcurv hτ k hVc
  have hν : 0 ≤ I.nu := by unfold BlockInstance.nu; positivity
  have hp := Transitions.chosen_penalty_margin hcurv h
    (M := (2 * I.nu + 1) / 2) (by linarith) (by linarith)
  have hξ := Transitions.chosen_precision_small h
  have hnext := Transitions.halve_inv hcurv hm hξ.1 hξ.2 s hinv hΓ hU hGU hV hp
  change IpmInv I (costGrad I.totalCost) ε ⟨s.X, s.y, a.stage (.penalty (k + 1)), 9 * I.m⟩
  rw [hstage]
  exact hnext

private theorem chosen_drop_inv_at {f0 : Fin I.m → ℝ} {L ε δ R τ : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R) (hτ : StartTau I f0 L R τ) (s : IpmState I)
    (hs : s.st = (chosenScheduleAt I f0 τ R).stage (.penalty (chosenScheduleAt I f0 τ R).halvings))
    (hinv : IpmInv I (costGrad I.totalCost) ε s) (hΓ : s.Γ ≤ precision R ^ 2) :
    IpmInv I (costGrad I.totalCost) ε
      (enterStage (chosenScheduleAt I f0 τ R) (.objective 0) s.X s.y) := by
  let a := chosenScheduleAt I f0 τ R
  change s.st = a.stage (.penalty a.halvings) at hs
  obtain ⟨U, hU⟩ := (center_facts hinv).1
  have hGU : I.Gval s.st U ≤ 2 * I.nu + 1 := by
    rw [hs] at hU ⊢
    exact penalty_center_cost_at hf0 hcurv hτ a.halvings hU
  have hcU : ∑ i, s.st.c i * U i ≤ 1 := by
    rw [hs]
    exact chosen_drop_bound_at (τ := τ) hf0 h hU.1 hU.2.1
  have hstage : a.stage (.objective 0) = ⟨s.st.tau, fun _ => 0⟩ := by
    rw [a.stage_drop a.halvings, ← hs]
  have hV : ∀ V, Center.IsCenter I ⟨s.st.tau, fun _ => 0⟩ V → ∑ i, s.st.c i * V i ≤ 1 := by
    intro V hVc
    rw [hs]
    exact chosen_drop_bound_at (τ := τ) hf0 h hVc.1 hVc.2.1
  have hν : 0 ≤ I.nu := by unfold BlockInstance.nu; positivity
  have hp := Transitions.chosen_penalty_margin hcurv h (M := 1) (by norm_num) (by linarith)
  have hξ := Transitions.chosen_precision_small h
  have hnext := Transitions.drop_inv hcurv hm hξ.1 hξ.2 s hinv hΓ hU hGU hcU hV hp
  change IpmInv I (costGrad I.totalCost) ε ⟨s.X, s.y, a.stage (.objective 0), 9 * I.m⟩
  rw [hstage]
  exact hnext

private theorem chosen_double_inv_at {f0 : Fin I.m → ℝ} {L ε δ R τ : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (hε : 0 < ε) (h : DataBounds I f0 L ε δ R) (hτ : StartTau I f0 L R τ)
    (k : ℕ) (hk : k < (chosenScheduleAt I f0 τ R).doublings) (s : IpmState I)
    (hs : s.st = (chosenScheduleAt I f0 τ R).stage (.objective k))
    (hinv : IpmInv I (costGrad I.totalCost) ε s) (hΓ : s.Γ ≤ precision R ^ 2)
    (hG : I.Gval s.st s.X ≤ 40 * I.m / ε) :
    IpmInv I (costGrad I.totalCost) ε
      (enterStage (chosenScheduleAt I f0 τ R) (.objective (k + 1)) s.X (fun r => 2 * s.y r)) := by
  let a := chosenScheduleAt I f0 τ R
  change s.st = a.stage (.objective k) at hs
  obtain ⟨U, hU⟩ := (center_facts hinv).1
  have hGU : I.Gval s.st U ≤ dyadicScale R ^ 14 := by
    rw [hs] at hU ⊢
    exact chosen_objective_envelope_at hf0 hcurv h hτ k hk.le hU
  have hc : ∀ i, s.st.c i = 0 := by rw [hs]; exact fun _ => rfl
  have hstage : a.stage (.objective (k + 1)) = ⟨2 * s.st.tau, fun _ => 0⟩ := by
    rw [a.stage_double k, ← hs]
  have hp := Transitions.chosen_double_margin hcurv h
  have hξ := Transitions.chosen_precision_small h
  have hnext := Transitions.double_inv hcurv hm hε hξ.1 hξ.2 s hinv hΓ hc hG hU hGU hp
  change IpmInv I (costGrad I.totalCost) ε
    ⟨s.X, fun r => 2 * s.y r, a.stage (.objective (k + 1)), 9 * I.m⟩
  rw [hstage]
  exact hnext

private theorem scheduled_gap_at {f0 : Fin I.m → ℝ} {L ε δ R τ : ℝ} (hf0 : I.StrictlyFeasible
    f0) (hc : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (hδ : 0 < δ) (h : DataBounds I f0 L ε δ R) (hτ : StartTau I f0 L R τ)
    (k : ℕ) (hk : k ≤ (chosenScheduleAt I f0 τ R).doublings) (s : IpmState I)
    (hs : s.st = (chosenScheduleAt I f0 τ R).stage (.objective k))
    (hinv : IpmInv I (costGrad I.totalCost) ε s) (hΓ : s.Γ ≤ precision R ^ 2)
    {U : I.Coord → ℝ} (hu : Center.IsCenter I s.st U)
    (hclose : ∀ i, |s.X i - U i| ≤ 3 * precision R * s.X i ∧
      |s.X i - U i| ≤ 3 * precision R * U i)
    {f : Fin I.m → ℝ} (hf : I.StrictlyFeasible f)
    (he : ∀ e, |f e - I.lower e - I.flowOf U e| ≤
      6 * ((I.m : ℝ) + 1) * precision R * min (I.flowOf s.X e) (I.slackOf s.X e)) :
    I.objective f - I.lowerBound f (vertexPrices I s.y s.st.tau) ≤ I.nu / s.st.tau + δ / 8 := by
  let B := dyadicScale R
  let η := 30 * ((I.m : ℝ) + 1) * precision R
  have hB : DataBounds I f0 L ε δ B := h.mono (le_dyadicScale R)
  have hp : (chosenScheduleAt I f0 τ R).Valid (.objective k) := hk
  have hz : ∀ i, s.st.c i = 0 := by rw [hs]; exact fun _ => rfl
  have ht := hinv.1.tau_pos
  have hξ := chosen_precision_bounds h
  have hξ10 : precision R ≤ 1 / 10 := hξ.2.trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hlow : ∀ i, 1 / B ^ 18 ≤ U i := by
    rw [hs] at hu
    exact chosen_center_lower_at hf0 hc hm h hτ (.objective k) hp hu
  have hbox := box_ratio hB hinv.2.1 hlow hξ10 hclose
  have hrel := lift_relative hu.1 hu.2.1 hinv.2.1 hξ.1.le hξ10 hclose f he
  have hsmall : 24 * L * η ≤ 1 :=
    gradient_small hB.two_le hm hB.edges_le hB.curvature_le rfl
  have hη : 0 ≤ η := mul_nonneg (by positivity) hξ.1.le
  have hb0 : 0 < B := by linarith [hB.two_le]
  have hh := direct_gap hc ht hz hinv.2.1 hη hsmall
    (show 0 ≤ 2 * B ^ 21 by positivity) hf hrel hbox
  have hw := residual_bound hinv hm hξ.1.le hΓ
  have hbound := scaled_error hB.two_le hm hB.edges_le hc.1 hB.curvature_le hξ.1.le
    hw (current_cost s hB hinv hz)
  have hgap : 10000 * (I.m : ℝ) ^ 3 * (B ^ 18) ^ 3 * precision R ≤ δ * s.st.tau / 8 := by
    rw [hs]
    exact chosen_gap_precision_at h hτ hδ (.objective k) hp
  have hl := (hh.trans hbound).trans (add_le_add_right hgap _)
  rw [← mul_le_mul_iff_right₀ ht, mul_add, mul_div_cancel₀ _ ht.ne']
  unfold BlockInstance.nu
  linarith only [hl]

private theorem candidate_ok_at {f0 : Fin I.m → ℝ} {L ε δ R τ : ℝ} (hf0 : I.StrictlyFeasible f0)
    (hc : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (hδ : 0 < δ) (h : DataBounds I f0 L ε δ R) (hτ : StartTau I f0 L R τ)
    (k : ℕ) (hk : k ≤ (chosenScheduleAt I f0 τ R).doublings) (s : IpmState I)
    (hs : s.st = (chosenScheduleAt I f0 τ R).stage (.objective k))
    (hinv : IpmInv I (costGrad I.totalCost) ε s) (hΓ : s.Γ ≤ precision R ^ 2)
    (F : Finset (Fin I.m))
    (hF : MaxSpanningForest I.G (fun e => min (I.flowOf s.X e) (I.slackOf s.X e)) F)
    (x : Fin I.m → ℝ)
    (hx : Routes I.G F (fun v => I.shiftedDemand v - I.G.inflow (blend s.X) v) x) :
    ExitOK (costGrad I.totalCost) δ s.st.tau (candidate s x) ∧
      Margin (exitMargin R) (candidate s x) := by
  obtain ⟨U,hu⟩ := (Center.exists_unique_center hinv.1).exists
  have hξ := chosen_precision_bounds h
  have hξ10 : precision R ≤ 1 / 10 := hξ.2.trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hclose := close_of_J hc s.st hinv.1.tau_pos hu.2.1 hinv.2.1 hξ.1.le hξ10
    ((hinv.2.2.2.2.2.2 U hu).trans hΓ)
  have hb := exit_balance hu.1 hu.2.1 hinv.2.1 hξ.1.le hξ.2 hclose F hF x hx
  have hf := candidate_strict s x hb.1 hb.2.2
  refine ⟨⟨hf.feasible, subgradient_at_positive hinv.1.grad hf.positive, ?_⟩, ?_⟩
  · apply scheduled_gap_at hf0 hc hm hδ h hτ k hk s hs hinv hΓ hu hclose hf
    intro e
    simpa only [candidate, add_sub_cancel_right] using hb.2.1 e
  · intro e
    have hmarg := exit_balance_margin hu.1 hu.2.1 hinv.2.1 hξ.1.le hξ.2 hclose F hF x hx e
    have hlow : ∀ i, 1 / exitScale R ≤ U i := by
      rw [hs] at hu
      exact chosen_center_lower_at hf0 hc hm h hτ (.objective k) hk hu
    have hl : 1 / exitScale R ≤ I.flowOf U e := hlow (.inl e)
    have hh : 1 / exitScale R ≤ I.slackOf U e := hlow (.inr (.inl e))
    unfold BlockInstance.cap at hmarg
    simp only [candidate, exitMargin, show 1 / (2 * exitScale R) = (1 / exitScale R) / 2 by ring]
    constructor <;> linarith only [hl, hh, hmarg.1, hmarg.2]

section Schedule

variable {f0 : Fin I.m → ℝ} {L ε δ R τ : ℝ}
  (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
  (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R) (hτ : StartTau I f0 L R τ)

include hf0 hcurv hm h hτ in
theorem margin_service_at (hδ : 0 < δ) :
    MarginService (chosenScheduleAt I f0 τ R) (costGrad I.totalCost)
      ε δ (precision R) (exitMargin R) := by
  intro k s hk hs hinv hΓ
  obtain ⟨U, hu⟩ := (Center.exists_unique_center hinv.1).exists
  obtain ⟨F, hF⟩ := exists_maxSpanningForest I.G
    (fun e => min (I.flowOf s.X e) (I.slackOf s.X e))
  obtain ⟨x, hx⟩ := exit_route_exists hu.1 F hF
  exact ⟨candidate s x, candidate_ok_at hf0 hcurv hm hδ h hτ k hk s hs hinv hΓ F hF x hx⟩

include hf0 hcurv hm h hτ in
theorem stageFacts_at (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) :
    StageFacts (chosenScheduleAt I f0 τ R) (costGrad I.totalCost)
      (liftStart I f0) ε δ (precision R) := by
  refine
    { start := ?_
      halve := fun k s _ hs hinv hΓ => chosen_halve_inv_at hf0 hcurv hm h hτ k s hs hinv hΓ
      drop := fun s hs hinv hΓ => chosen_drop_inv_at hf0 hcurv hm h hτ s hs hinv hΓ
      double := fun k s hk hs hinv hΓ hG =>
        chosen_double_inv_at hf0 hcurv hm hε0 h hτ k hk s hs hinv hΓ hG
      center_cost := fun p _ hs _ hX =>
        scheduled_center_cost_at hf0 hcurv hm hτ hε0 hε1 p hs hX
      exit := ?_ }
  · have hok := scheduled_stageOK_at (R := R) hf0 hcurv hτ (.penalty 0)
    rw [Schedule.stage_initial] at hok
    have hi := start_inv_at hcurv hf0 hτ hε0 hε1 hm hok
    change IpmInv I (costGrad I.totalCost) ε
      ⟨liftStart I f0, fun _ => 0, (chosenScheduleAt I f0 τ R).stage (.penalty 0), 9 * I.m⟩
    rw [Schedule.stage_initial]
    exact hi
  · intro k s hk hs hinv hΓ
    obtain ⟨out, ho, _⟩ := margin_service_at hf0 hcurv hm h hτ hδ k s hk hs hinv hΓ
    exact ⟨out, ho⟩

end Schedule

end BlockFlow.Word

/-! # WP1a: the three estimates of the rounded readout -/

namespace BlockFlow.Word

open Engine Engine.FixedGrid Engine.GridBracket
open BlockFlow.Impl BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Settings
open BlockFlow.Ipm BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver BlockFlow.Ipm.GridTrim
open BlockFlow.Ipm.Start BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep
open BlockFlow.Ipm.Certificate
open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Gen.ForestRouting
open BlockFlow.Algo BlockFlow.Rbcd Finset

variable {I : BlockInstance}

/-- The symmetrized cost divergence is nonnegative. -/
theorem symCost_nonneg {L : ℝ} (hcurv : CurvatureBound L I.totalCost)
    {V X : I.Coord → ℝ} (hV : I.Pos V) (hX : I.Pos X) :
    0 ≤ symCost (costGrad I.totalCost) V X := by
  have hlV : I.loadOf V ∈ posOrthant := fun j => hV (.inr (.inr j))
  have hlX : I.loadOf X ∈ posOrthant := fun j => hX (.inr (.inr j))
  rw [← symCost_eq]
  exact add_nonneg (bregman_nonneg hcurv _ _ hlX hlV) (bregman_nonneg hcurv _ _ hlV hlX)

private theorem eta_tiny {B : ℝ} (hB : 2 ≤ B) : 1 / B ^ 235 ≤ 1 / 1000 := by
  have h3 : (1000 : ℝ) ≤ B ^ 235 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB 10
    norm_num at hh
    exact (show (1000 : ℝ) ≤ B ^ 10 by linarith).trans
      (pow_le_pow_right₀ (by linarith) (by norm_num))
  exact one_div_le_one_div_of_le (by norm_num) h3

/-- The facts about a point rounded down from an accepted refinement. -/
structure ReadoutData (d : Problem I) (t : IpmState I) (Z : I.Coord → ℝ) (B η : ℝ) : Prop where
  data : DataBounds I d.f0 d.L d.ε d.δ B
  eta_eq : η = 1 / B ^ 235
  margin : RefineMargin (costGrad I.totalCost) d.ε t
  cost : I.Gval t.st t.X ≤ 34 * I.m / d.ε
  bounds : ∀ i, 1 / B ^ 25 ≤ t.X i ∧ t.X i ≤ B ^ 10
  gamma : 1 / B ^ 169 ≤ t.Γ ∧ t.Γ ≤ 9 * I.m
  pos : I.Pos Z
  down : ∀ i, Z i ≤ t.X i
  rel : ∀ i, |Z i / t.X i - 1| ≤ η
  close : ∀ j, |I.loadOf Z j - I.loadOf t.X j| ≤ η * I.loadOf t.X j

variable {d : Problem I} {t : IpmState I} {Z : I.Coord → ℝ} {B η : ℝ}

theorem readout_cost (a : ReadoutData d t Z B η) : I.Gval t.st Z ≤ 40 * I.m / d.ε := by
  have hB := a.data
  have hB2 : 2 ≤ B := hB.two_le
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have ht := a.margin
  have hG34 := a.cost
  have htinv := ht.inv
  have hX := a.bounds
  have hXpos := htinv.2.1
  have hΓ0 : 0 < t.Γ := htinv.2.2.1
  have hg := a.gamma
  have hηdef := a.eta_eq
  have hη0 : 0 ≤ η := by rw [hηdef]; positivity
  have hZpos := a.pos
  have hdown := a.down
  have hrel := a.rel
  have hsmallpow : ∀ (a b : ℕ), a + 1 ≤ b → 1 / B ^ b ≤ 1 / B ^ a / 2 := by
    intro a b hab
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    calc B ^ a * 2 ≤ B ^ a * B := mul_le_mul_of_nonneg_left hB2 (by positivity)
      _ = B ^ (a + 1) := (pow_succ _ _).symm
      _ ≤ B ^ b := pow_le_pow_right₀ hB1 hab
  have hη1 : η ≤ 1 / B ^ 200 := by
    rw [hηdef]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hB1 (by norm_num))
  have hηsmall : η ≤ 1 / 24 := by rw [hηdef]; exact (eta_tiny hB2).trans (by norm_num)
  have hlX : I.loadOf t.X ∈ posOrthant := fun j => hXpos (.inr (.inr j))
  have hlZ : I.loadOf Z ∈ posOrthant := fun j => hZpos (.inr (.inr j))
  have hclose := a.close
  have hL1 := d.curvature.1
  have hLB : d.L ≤ B := hB.curvature_le
  have hηL : η * d.L ≤ 1 / 1000 := by
    have h1 : η * d.L ≤ 1 / B ^ 235 * B := by
      rw [hηdef]
      exact mul_le_mul_of_nonneg_left hLB (by positivity)
    have h2 : 1 / B ^ 235 * B = 1 / B ^ 234 := by field_simp
    have h3 : (1000 : ℝ) ≤ B ^ 234 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB2 10
      norm_num at hh
      exact (show (1000 : ℝ) ≤ B ^ 10 by linarith).trans (pow_le_pow_right₀ hB1 (by norm_num))
    refine h1.trans ?_
    rw [h2]
    exact one_div_le_one_div_of_le (by norm_num) h3
  have h24 : 24 * d.L * η ≤ 1 := by linarith
  set C := I.totalCost (I.loadOf t.X) with hCdef
  have hC0 : 0 ≤ C := d.curvature.2.2.1 _ hlX
  have hτ0 := htinv.1.tau_pos
  have hcX : 0 ≤ ∑ i, t.st.c i * t.X i :=
    sum_nonneg fun i _ => mul_nonneg (htinv.1.c_nonneg i) (hXpos i).le
  have hτC : t.st.tau * C ≤ I.Gval t.st t.X := by
    unfold BlockInstance.Gval
    rw [← hCdef]
    linarith
  have hmε : (I.m : ℝ) / d.ε ≤ B ^ 2 := by
    rw [div_eq_mul_inv, sq]
    exact mul_le_mul hB.edges_le hB.inv_eps_le (inv_nonneg.mpr d.eps_pos.le) hB0.le
  have hmε0 : 0 ≤ (I.m : ℝ) / d.ε := div_nonneg (Nat.cast_nonneg _) d.eps_pos.le
  have hG34' : I.Gval t.st t.X ≤ 34 * (I.m / d.ε) := by rw [← mul_div_assoc]; exact hG34
  have hgd : ∑ j, |I.loadOf t.X j * (costGrad I.totalCost (I.loadOf Z) j -
      costGrad I.totalCost (I.loadOf t.X) j)| ≤ 576 * d.L ^ 2 * η * C :=
    BlockFlow.Ipm.Nonlinear.Exit.relative_gradient d.curvature hlX hlZ hη0 h24 hclose
  have hnu : I.nu = 3 * I.m := rfl
  have hm0 : (0 : ℝ) ≤ I.m := Nat.cast_nonneg _
  have hτgd : t.st.tau * (576 * d.L ^ 2 * η * C) ≤ B ^ 20 * η * B ^ 2 := by
    have h1 : 576 * d.L ^ 2 * (t.st.tau * C) ≤ 576 * B ^ 2 * (34 * B ^ 2) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hLB 2) (by norm_num)
      · exact (hτC.trans hG34').trans (mul_le_mul_of_nonneg_left hmε (by norm_num))
      · exact mul_nonneg hτ0.le hC0
      · positivity
    have h2 : (19584 : ℝ) ≤ B ^ 18 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB2 18
      norm_num at hh
      linarith
    have h3 : 576 * B ^ 2 * (34 * B ^ 2) ≤ B ^ 20 * B ^ 2 := by
      have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ B ^ 4 by positivity)
      rw [show B ^ 20 * B ^ 2 = B ^ 18 * B ^ 4 by ring]
      linarith only [this, show 576 * B ^ 2 * (34 * B ^ 2) = 19584 * B ^ 4 by ring]
    have h4 := mul_le_mul_of_nonneg_right (h1.trans h3) hη0
    linarith only [h4]
  have hnu : I.nu = 3 * I.m := rfl
  have hm0 : (0 : ℝ) ≤ I.m := Nat.cast_nonneg _
  have hbr := bregman_nonneg d.curvature (I.loadOf t.X) (I.loadOf Z) hlX hlZ
  unfold bregman at hbr
  have h1 : I.totalCost (I.loadOf Z) - C ≤
      η * ∑ j, |I.loadOf t.X j * costGrad I.totalCost (I.loadOf Z) j| := by
    refine le_trans (show _ ≤ -∑ j, costGrad I.totalCost (I.loadOf Z) j *
        (I.loadOf t.X j - I.loadOf Z j) by linarith) ?_
    rw [← sum_neg_distrib, mul_sum]
    refine sum_le_sum fun j _ => (neg_le_abs _).trans ?_
    have hc := hclose j
    rw [abs_sub_comm] at hc
    rw [abs_mul, abs_mul, abs_of_pos (hlX j), ← mul_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  have h2 : ∑ j, |I.loadOf t.X j * costGrad I.totalCost (I.loadOf Z) j| ≤
      5 * d.L * C + 576 * d.L ^ 2 * η * C := by
    refine le_trans ?_ (add_le_add (l1_grad_bound d.curvature _ hlX) hgd)
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    refine le_trans (le_of_eq ?_) (abs_add_le _ _)
    congr 1
    ring
  have h3 : η * (5 * d.L + 576 * d.L ^ 2 * η) ≤ 1 / 6 := by
    have h5 : 0 ≤ η * d.L := mul_nonneg hη0 (by linarith)
    have h6 := mul_le_mul hηL hηL h5 (by norm_num : (0:ℝ) ≤ 1 / 1000)
    linarith only [hηL, h6, show η * (5 * d.L + 576 * d.L ^ 2 * η) =
      5 * (η * d.L) + 576 * ((η * d.L) * (η * d.L)) by ring]
  have h6 : I.totalCost (I.loadOf Z) ≤ C + C * (1 / 6) := by
    have h7 := mul_le_mul_of_nonneg_left h2 hη0
    have h8 := mul_le_mul_of_nonneg_left h3 hC0
    linarith only [h1, h7, h8]
  have h9 : ∑ i, t.st.c i * Z i ≤ ∑ i, t.st.c i * t.X i :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdown i) (htinv.1.c_nonneg i)
  have h10 := mul_le_mul_of_nonneg_left h6 hτ0.le
  have h11 : I.Gval t.st Z ≤ I.Gval t.st t.X + I.Gval t.st t.X * (1 / 6) := by
    unfold BlockInstance.Gval at hτC ⊢
    rw [← hCdef] at hτC ⊢
    linarith only [h9, h10, mul_le_mul_of_nonneg_right hτC (by norm_num : (0:ℝ) ≤ 1 / 6)]
  rw [mul_div_assoc]
  linarith only [h11, hG34', hmε0]

private theorem readout_same_price (a : ReadoutData d t Z B η) :
    I.weightedResidual (costGrad I.totalCost) t.st Z t.y ≤
      I.weightedResidual (costGrad I.totalCost) t.st t.X t.y +
        (t.st.tau * (576 * d.L ^ 2 * η * I.totalCost (I.loadOf t.X)) + η * I.nu) := by
  have hB := a.data
  have hB2 : 2 ≤ B := hB.two_le
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have ht := a.margin
  have hG34 := a.cost
  have htinv := ht.inv
  have hX := a.bounds
  have hXpos := htinv.2.1
  have hΓ0 : 0 < t.Γ := htinv.2.2.1
  have hg := a.gamma
  have hηdef := a.eta_eq
  have hη0 : 0 ≤ η := by rw [hηdef]; positivity
  have hZpos := a.pos
  have hdown := a.down
  have hrel := a.rel
  have hsmallpow : ∀ (a b : ℕ), a + 1 ≤ b → 1 / B ^ b ≤ 1 / B ^ a / 2 := by
    intro a b hab
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    calc B ^ a * 2 ≤ B ^ a * B := mul_le_mul_of_nonneg_left hB2 (by positivity)
      _ = B ^ (a + 1) := (pow_succ _ _).symm
      _ ≤ B ^ b := pow_le_pow_right₀ hB1 hab
  have hη1 : η ≤ 1 / B ^ 200 := by
    rw [hηdef]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hB1 (by norm_num))
  have hηsmall : η ≤ 1 / 24 := by rw [hηdef]; exact (eta_tiny hB2).trans (by norm_num)
  have hlX : I.loadOf t.X ∈ posOrthant := fun j => hXpos (.inr (.inr j))
  have hlZ : I.loadOf Z ∈ posOrthant := fun j => hZpos (.inr (.inr j))
  have hclose := a.close
  have hL1 := d.curvature.1
  have hLB : d.L ≤ B := hB.curvature_le
  have hηL : η * d.L ≤ 1 / 1000 := by
    have h1 : η * d.L ≤ 1 / B ^ 235 * B := by
      rw [hηdef]
      exact mul_le_mul_of_nonneg_left hLB (by positivity)
    have h2 : 1 / B ^ 235 * B = 1 / B ^ 234 := by field_simp
    have h3 : (1000 : ℝ) ≤ B ^ 234 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB2 10
      norm_num at hh
      exact (show (1000 : ℝ) ≤ B ^ 10 by linarith).trans (pow_le_pow_right₀ hB1 (by norm_num))
    refine h1.trans ?_
    rw [h2]
    exact one_div_le_one_div_of_le (by norm_num) h3
  have h24 : 24 * d.L * η ≤ 1 := by linarith
  set C := I.totalCost (I.loadOf t.X) with hCdef
  have hC0 : 0 ≤ C := d.curvature.2.2.1 _ hlX
  have hτ0 := htinv.1.tau_pos
  have hcX : 0 ≤ ∑ i, t.st.c i * t.X i :=
    sum_nonneg fun i _ => mul_nonneg (htinv.1.c_nonneg i) (hXpos i).le
  have hτC : t.st.tau * C ≤ I.Gval t.st t.X := by
    unfold BlockInstance.Gval
    rw [← hCdef]
    linarith
  have hmε : (I.m : ℝ) / d.ε ≤ B ^ 2 := by
    rw [div_eq_mul_inv, sq]
    exact mul_le_mul hB.edges_le hB.inv_eps_le (inv_nonneg.mpr d.eps_pos.le) hB0.le
  have hmε0 : 0 ≤ (I.m : ℝ) / d.ε := div_nonneg (Nat.cast_nonneg _) d.eps_pos.le
  have hG34' : I.Gval t.st t.X ≤ 34 * (I.m / d.ε) := by rw [← mul_div_assoc]; exact hG34
  have hgd : ∑ j, |I.loadOf t.X j * (costGrad I.totalCost (I.loadOf Z) j -
      costGrad I.totalCost (I.loadOf t.X) j)| ≤ 576 * d.L ^ 2 * η * C :=
    BlockFlow.Ipm.Nonlinear.Exit.relative_gradient d.curvature hlX hlZ hη0 h24 hclose
  have hnu : I.nu = 3 * I.m := rfl
  have hm0 : (0 : ℝ) ≤ I.m := Nat.cast_nonneg _
  have hτgd : t.st.tau * (576 * d.L ^ 2 * η * C) ≤ B ^ 20 * η * B ^ 2 := by
    have h1 : 576 * d.L ^ 2 * (t.st.tau * C) ≤ 576 * B ^ 2 * (34 * B ^ 2) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hLB 2) (by norm_num)
      · exact (hτC.trans hG34').trans (mul_le_mul_of_nonneg_left hmε (by norm_num))
      · exact mul_nonneg hτ0.le hC0
      · positivity
    have h2 : (19584 : ℝ) ≤ B ^ 18 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB2 18
      norm_num at hh
      linarith
    have h3 : 576 * B ^ 2 * (34 * B ^ 2) ≤ B ^ 20 * B ^ 2 := by
      have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ B ^ 4 by positivity)
      rw [show B ^ 20 * B ^ 2 = B ^ 18 * B ^ 4 by ring]
      linarith only [this, show 576 * B ^ 2 * (34 * B ^ 2) = 19584 * B ^ 4 by ring]
    have h4 := mul_le_mul_of_nonneg_right (h1.trans h3) hη0
    linarith only [h4]
  have hnu : I.nu = 3 * I.m := rfl
  have hm0 : (0 : ℝ) ≤ I.m := Nat.cast_nonneg _
  change _ ≤ _ + (t.st.tau * (576 * d.L ^ 2 * η * C) + η * I.nu)
  have hsplit : ∀ i, Z i * I.residual (costGrad I.totalCost) t.st Z t.y i =
      (Z i / t.X i) * (t.X i * I.residual (costGrad I.totalCost) t.st t.X t.y i) +
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun j =>
        t.st.tau * (Z (.inr (.inr j)) * (costGrad I.totalCost (I.loadOf Z) j -
          costGrad I.totalCost (I.loadOf t.X) j))) i +
        (Z i / t.X i - 1) * I.mult i) := by
    intro i
    have h1 := (hXpos i).ne'
    have h2 := (hZpos i).ne'
    rcases i with e | (e | j) <;>
      simp only [BlockInstance.residual, BlockInstance.gradPsi, BlockInstance.mult,
        Sum.elim_inl, Sum.elim_inr] <;>
      field_simp [h1, h2] <;> ring
  have hterm : ∑ i, |Sum.elim (fun _ : Fin I.m => (0:ℝ))
      (Sum.elim (fun _ : Fin I.m => (0:ℝ)) fun j =>
        t.st.tau * (Z (.inr (.inr j)) * (costGrad I.totalCost (I.loadOf Z) j -
          costGrad I.totalCost (I.loadOf t.X) j))) i| ≤
      t.st.tau * (576 * d.L ^ 2 * η * C) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, abs_zero, sum_const_zero, zero_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hgd hτ0.le)
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_of_pos hτ0]
    refine mul_le_mul_of_nonneg_left ?_ hτ0.le
    rw [abs_mul, abs_mul, abs_of_pos (hZpos _), abs_of_pos (hlX j)]
    exact mul_le_mul_of_nonneg_right (hdown _) (abs_nonneg _)
  unfold BlockInstance.weightedResidual
  rw [← I.sum_mult, mul_sum]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add hterm le_rfl))
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [hsplit i]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans (add_le_add le_rfl ?_)))
  · rw [abs_mul, abs_of_pos (div_pos (hZpos i) (hXpos i))]
    exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (hXpos i)).mpr (hdown i))
  · rw [abs_mul, abs_of_pos (I.mult_pos i)]
    exact mul_le_mul_of_nonneg_right (hrel i) (I.mult_pos i).le

private theorem readout_price (a : ReadoutData d t Z B η) {S D : ℕ} (hS : B ^ 260 ≤ (S : ℝ))
    (hD : (D : ℝ) ≤ B ^ 8) (z : I.Row → ℝ)
    (hy : ∀ i, |t.y i - z i| ≤ (2 * (D : ℝ) + 1) / S) :
    ∑ i, |Z i * (I.AT t.y i - I.AT z i)| ≤ 1 / B ^ 200 := by
  have hB := a.data
  have hB2 : 2 ≤ B := hB.two_le
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hX := a.bounds
  have hZpos := a.pos
  have hdown := a.down
  have hS0 : (0 : ℝ) < S := (pow_pos hB0 260).trans_le hS
  have he : (2 * (D : ℝ) + 1) / S ≤ B ^ 10 / S := by
    have h8 : 1 ≤ B ^ 8 := one_le_pow₀ hB1
    have h4 : 3 ≤ B ^ 2 := by nlinarith
    apply div_le_div_of_nonneg_right _ hS0.le
    calc 2 * (D : ℝ) + 1 ≤ 3 * B ^ 8 := by linarith
      _ ≤ B ^ 2 * B ^ 8 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = B ^ 10 := by ring
  have hcard : (Fintype.card I.Coord : ℝ) ≤ B ^ 3 := calc
    _ ≤ 3 * (I.m : ℝ) := card_coord_le I
    _ ≤ 3 * B := by linarith [hB.edges_le]
    _ ≤ B ^ 2 * B := mul_le_mul_of_nonneg_right (by nlinarith) hB0.le
    _ = _ := by ring
  have hamp : 3 + B ≤ B ^ 3 := calc
    _ ≤ 3 * B := by linarith
    _ ≤ B ^ 2 * B := mul_le_mul_of_nonneg_right (by nlinarith) hB0.le
    _ = _ := by ring
  have hZU : ∀ i, |Z i| ≤ B ^ 10 := fun i => by
    rw [abs_of_pos (hZpos i)]
    exact (hdown i).trans (hX i).2
  calc
    _ ≤ (Fintype.card I.Coord : ℝ) * B ^ 10 * ((3 + B) * ((2 * (D : ℝ) + 1) / S)) :=
      weighted_price_error hB0.le (by positivity) (by positivity) hB.coeff_le Z hZU _ _ hy
    _ ≤ B ^ 3 * B ^ 10 * (B ^ 3 * (B ^ 10 / S)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right hcard (by positivity)
      · exact mul_le_mul hamp he (by positivity) (by positivity)
      · positivity
      · positivity
    _ = B ^ 26 / S := by ring
    _ ≤ B ^ 26 / B ^ 260 := div_le_div_of_nonneg_left (by positivity) (by positivity) hS
    _ = 1 / B ^ 234 := by field_simp
    _ ≤ 1 / B ^ 200 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hB1 (by norm_num))

theorem readout_residual (a : ReadoutData d t Z B η) {S D : ℕ} (hS : B ^ 260 ≤ (S : ℝ))
    (hD : (D : ℝ) ≤ B ^ 8) (z : I.Row → ℝ)
    (hy : ∀ i, |t.y i - z i| ≤ (2 * (D : ℝ) + 1) / S) :
    I.weightedResidual (costGrad I.totalCost) t.st Z z ≤ 2 * Real.sqrt (I.m * t.Γ) := by
  have hB := a.data
  have hB2 : 2 ≤ B := hB.two_le
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have ht := a.margin
  have hG34 := a.cost
  have htinv := ht.inv
  have hX := a.bounds
  have hXpos := htinv.2.1
  have hΓ0 : 0 < t.Γ := htinv.2.2.1
  have hg := a.gamma
  have hηdef := a.eta_eq
  have hη0 : 0 ≤ η := by rw [hηdef]; positivity
  have hZpos := a.pos
  have hdown := a.down
  have hrel := a.rel
  have hsmallpow : ∀ (a b : ℕ), a + 1 ≤ b → 1 / B ^ b ≤ 1 / B ^ a / 2 := by
    intro a b hab
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    calc B ^ a * 2 ≤ B ^ a * B := mul_le_mul_of_nonneg_left hB2 (by positivity)
      _ = B ^ (a + 1) := (pow_succ _ _).symm
      _ ≤ B ^ b := pow_le_pow_right₀ hB1 hab
  have hη1 : η ≤ 1 / B ^ 200 := by
    rw [hηdef]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hB1 (by norm_num))
  have hηsmall : η ≤ 1 / 24 := by rw [hηdef]; exact (eta_tiny hB2).trans (by norm_num)
  have hlX : I.loadOf t.X ∈ posOrthant := fun j => hXpos (.inr (.inr j))
  have hlZ : I.loadOf Z ∈ posOrthant := fun j => hZpos (.inr (.inr j))
  have hclose := a.close
  have hL1 := d.curvature.1
  have hLB : d.L ≤ B := hB.curvature_le
  have hηL : η * d.L ≤ 1 / 1000 := by
    have h1 : η * d.L ≤ 1 / B ^ 235 * B := by
      rw [hηdef]
      exact mul_le_mul_of_nonneg_left hLB (by positivity)
    have h2 : 1 / B ^ 235 * B = 1 / B ^ 234 := by field_simp
    have h3 : (1000 : ℝ) ≤ B ^ 234 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB2 10
      norm_num at hh
      exact (show (1000 : ℝ) ≤ B ^ 10 by linarith).trans (pow_le_pow_right₀ hB1 (by norm_num))
    refine h1.trans ?_
    rw [h2]
    exact one_div_le_one_div_of_le (by norm_num) h3
  have h24 : 24 * d.L * η ≤ 1 := by linarith
  set C := I.totalCost (I.loadOf t.X) with hCdef
  have hC0 : 0 ≤ C := d.curvature.2.2.1 _ hlX
  have hτ0 := htinv.1.tau_pos
  have hcX : 0 ≤ ∑ i, t.st.c i * t.X i :=
    sum_nonneg fun i _ => mul_nonneg (htinv.1.c_nonneg i) (hXpos i).le
  have hτC : t.st.tau * C ≤ I.Gval t.st t.X := by
    unfold BlockInstance.Gval
    rw [← hCdef]
    linarith
  have hmε : (I.m : ℝ) / d.ε ≤ B ^ 2 := by
    rw [div_eq_mul_inv, sq]
    exact mul_le_mul hB.edges_le hB.inv_eps_le (inv_nonneg.mpr d.eps_pos.le) hB0.le
  have hmε0 : 0 ≤ (I.m : ℝ) / d.ε := div_nonneg (Nat.cast_nonneg _) d.eps_pos.le
  have hG34' : I.Gval t.st t.X ≤ 34 * (I.m / d.ε) := by rw [← mul_div_assoc]; exact hG34
  have hgd : ∑ j, |I.loadOf t.X j * (costGrad I.totalCost (I.loadOf Z) j -
      costGrad I.totalCost (I.loadOf t.X) j)| ≤ 576 * d.L ^ 2 * η * C :=
    BlockFlow.Ipm.Nonlinear.Exit.relative_gradient d.curvature hlX hlZ hη0 h24 hclose
  have hnu : I.nu = 3 * I.m := rfl
  have hm0 : (0 : ℝ) ≤ I.m := Nat.cast_nonneg _
  have hτgd : t.st.tau * (576 * d.L ^ 2 * η * C) ≤ B ^ 20 * η * B ^ 2 := by
    have h1 : 576 * d.L ^ 2 * (t.st.tau * C) ≤ 576 * B ^ 2 * (34 * B ^ 2) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hLB 2) (by norm_num)
      · exact (hτC.trans hG34').trans (mul_le_mul_of_nonneg_left hmε (by norm_num))
      · exact mul_nonneg hτ0.le hC0
      · positivity
    have h2 : (19584 : ℝ) ≤ B ^ 18 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB2 18
      norm_num at hh
      linarith
    have h3 : 576 * B ^ 2 * (34 * B ^ 2) ≤ B ^ 20 * B ^ 2 := by
      have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ B ^ 4 by positivity)
      rw [show B ^ 20 * B ^ 2 = B ^ 18 * B ^ 4 by ring]
      linarith only [this, show 576 * B ^ 2 * (34 * B ^ 2) = 19584 * B ^ 4 by ring]
    have h4 := mul_le_mul_of_nonneg_right (h1.trans h3) hη0
    linarith only [h4]
  have hnu : I.nu = 3 * I.m := rfl
  have hm0 : (0 : ℝ) ≤ I.m := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) < S := (pow_pos hB0 260).trans_le hS
  refine le_trans (weightedResidual_price _ _ _ t.y _) ?_
  have hmain := readout_same_price a
  have hprice := readout_price a hS hD z hy
  change _ ≤ _ + (t.st.tau * (576 * d.L ^ 2 * η * C) + η * I.nu) at hmain
  have hroot : 1 / B ^ 85 ≤ Real.sqrt (I.m * t.Γ) := by
    have he : (1 / B ^ 85) ^ 2 ≤ I.m * t.Γ := by
      have h1 : (1 / B ^ 85) ^ 2 = 1 / B ^ 170 := by field_simp
      rw [h1]
      refine (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ hB1 (by norm_num : 169 ≤ 170))).trans (hg.1.trans ?_)
      exact le_mul_of_one_le_left hΓ0.le d.edges
    have h := Real.sqrt_le_sqrt he
    rwa [Real.sqrt_sq (by positivity)] at h
  have ha : t.st.tau * (576 * d.L ^ 2 * η * C) ≤ 1 / B ^ 200 := by
    refine hτgd.trans ?_
    have h1 : B ^ 20 * η * B ^ 2 = 1 / B ^ 213 := by rw [hηdef]; field_simp
    rw [h1]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hB1 (by norm_num))
  have hb : η * I.nu ≤ 1 / B ^ 200 := by
    have h1 : I.nu ≤ B ^ 3 := by
      rw [hnu]
      have h4 : 3 ≤ B ^ 2 := by nlinarith
      calc 3 * (I.m : ℝ) ≤ B ^ 2 * B := mul_le_mul h4 hB.edges_le hm0 (by positivity)
        _ = B ^ 3 := by ring
    refine (mul_le_mul_of_nonneg_left h1 hη0).trans ?_
    have h2 : η * B ^ 3 = 1 / B ^ 232 := by rw [hηdef]; field_simp
    rw [h2]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hB1 (by norm_num))
  have htot : 3 * (1 / B ^ 200) ≤ 1 / B ^ 85 := by
    have h1 := hsmallpow 85 87 (by norm_num)
    have h2 := hsmallpow 87 89 (by norm_num)
    have h3 : 1 / B ^ 200 ≤ 1 / B ^ 89 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hB1 (by norm_num))
    have h0 : 0 ≤ 1 / B ^ 85 := by positivity
    linarith only [h1, h2, h3, h0]
  linarith only [hmain, ht.residual, ha, hb, hprice, htot, hroot]

theorem readout_progress (a : ReadoutData d t Z B η) :
    ∀ Xs, Center.IsCenter I t.st Xs →
      I.Jmeas (costGrad I.totalCost) t.st Xs Z ≤ t.Γ := by
  have hB := a.data
  have hB2 : 2 ≤ B := hB.two_le
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have ht := a.margin
  have hG34 := a.cost
  have htinv := ht.inv
  have hX := a.bounds
  have hXpos := htinv.2.1
  have hΓ0 : 0 < t.Γ := htinv.2.2.1
  have hg := a.gamma
  have hηdef := a.eta_eq
  have hη0 : 0 ≤ η := by rw [hηdef]; positivity
  have hZpos := a.pos
  have hdown := a.down
  have hrel := a.rel
  have hsmallpow : ∀ (a b : ℕ), a + 1 ≤ b → 1 / B ^ b ≤ 1 / B ^ a / 2 := by
    intro a b hab
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    calc B ^ a * 2 ≤ B ^ a * B := mul_le_mul_of_nonneg_left hB2 (by positivity)
      _ = B ^ (a + 1) := (pow_succ _ _).symm
      _ ≤ B ^ b := pow_le_pow_right₀ hB1 hab
  have hη1 : η ≤ 1 / B ^ 200 := by
    rw [hηdef]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hB1 (by norm_num))
  have hηsmall : η ≤ 1 / 24 := by rw [hηdef]; exact (eta_tiny hB2).trans (by norm_num)
  have hlX : I.loadOf t.X ∈ posOrthant := fun j => hXpos (.inr (.inr j))
  have hlZ : I.loadOf Z ∈ posOrthant := fun j => hZpos (.inr (.inr j))
  have hclose := a.close
  have hL1 := d.curvature.1
  have hLB : d.L ≤ B := hB.curvature_le
  have hηL : η * d.L ≤ 1 / 1000 := by
    have h1 : η * d.L ≤ 1 / B ^ 235 * B := by
      rw [hηdef]
      exact mul_le_mul_of_nonneg_left hLB (by positivity)
    have h2 : 1 / B ^ 235 * B = 1 / B ^ 234 := by field_simp
    have h3 : (1000 : ℝ) ≤ B ^ 234 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB2 10
      norm_num at hh
      exact (show (1000 : ℝ) ≤ B ^ 10 by linarith).trans (pow_le_pow_right₀ hB1 (by norm_num))
    refine h1.trans ?_
    rw [h2]
    exact one_div_le_one_div_of_le (by norm_num) h3
  have h24 : 24 * d.L * η ≤ 1 := by linarith
  set C := I.totalCost (I.loadOf t.X) with hCdef
  have hC0 : 0 ≤ C := d.curvature.2.2.1 _ hlX
  have hτ0 := htinv.1.tau_pos
  have hcX : 0 ≤ ∑ i, t.st.c i * t.X i :=
    sum_nonneg fun i _ => mul_nonneg (htinv.1.c_nonneg i) (hXpos i).le
  have hτC : t.st.tau * C ≤ I.Gval t.st t.X := by
    unfold BlockInstance.Gval
    rw [← hCdef]
    linarith
  have hmε : (I.m : ℝ) / d.ε ≤ B ^ 2 := by
    rw [div_eq_mul_inv, sq]
    exact mul_le_mul hB.edges_le hB.inv_eps_le (inv_nonneg.mpr d.eps_pos.le) hB0.le
  have hmε0 : 0 ≤ (I.m : ℝ) / d.ε := div_nonneg (Nat.cast_nonneg _) d.eps_pos.le
  have hG34' : I.Gval t.st t.X ≤ 34 * (I.m / d.ε) := by rw [← mul_div_assoc]; exact hG34
  have hgd : ∑ j, |I.loadOf t.X j * (costGrad I.totalCost (I.loadOf Z) j -
      costGrad I.totalCost (I.loadOf t.X) j)| ≤ 576 * d.L ^ 2 * η * C :=
    BlockFlow.Ipm.Nonlinear.Exit.relative_gradient d.curvature hlX hlZ hη0 h24 hclose
  have hnu : I.nu = 3 * I.m := rfl
  have hm0 : (0 : ℝ) ≤ I.m := Nat.cast_nonneg _
  have hτgd : t.st.tau * (576 * d.L ^ 2 * η * C) ≤ B ^ 20 * η * B ^ 2 := by
    have h1 : 576 * d.L ^ 2 * (t.st.tau * C) ≤ 576 * B ^ 2 * (34 * B ^ 2) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hLB 2) (by norm_num)
      · exact (hτC.trans hG34').trans (mul_le_mul_of_nonneg_left hmε (by norm_num))
      · exact mul_nonneg hτ0.le hC0
      · positivity
    have h2 : (19584 : ℝ) ≤ B ^ 18 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB2 18
      norm_num at hh
      linarith
    have h3 : 576 * B ^ 2 * (34 * B ^ 2) ≤ B ^ 20 * B ^ 2 := by
      have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ B ^ 4 by positivity)
      rw [show B ^ 20 * B ^ 2 = B ^ 18 * B ^ 4 by ring]
      linarith only [this, show 576 * B ^ 2 * (34 * B ^ 2) = 19584 * B ^ 4 by ring]
    have h4 := mul_le_mul_of_nonneg_right (h1.trans h3) hη0
    linarith only [h4]
  have hnu : I.nu = 3 * I.m := rfl
  have hm0 : (0 : ℝ) ≤ I.m := Nat.cast_nonneg _
  intro Xs hXs
  have hJX := ht.progress Xs hXs
  have hXsP := hXs.2.1
  have hlXs : I.loadOf Xs ∈ posOrthant := fun j => hXsP (.inr (.inr j))
  have hXsle : ∀ i, Xs i ≤ B ^ 3 := slice_upper hB hXs.1 hXsP
  rw [J_eq _ _ hXsP hXpos] at hJX
  rw [J_eq _ _ hXsP hZpos]
  have hbar := barrier_transfer t.st hXpos hXsP hZpos hη0 (hηsmall.trans (by norm_num)) hrel
  have hbar0 : 0 ≤ Progress.barrierPart I Xs t.X := by
    unfold Progress.barrierPart
    exact sum_nonneg fun i _ =>
      mul_nonneg (I.mult_pos i).le (Gen.Barrier.j_nonneg (div_pos (hXpos i) (hXsP i)))
  have hsym0 : 0 ≤ symCost (costGrad I.totalCost) Xs t.X :=
    symCost_nonneg d.curvature hXsP hXpos
  have hfar : ∀ j, |I.loadOf Z j - I.loadOf Xs j| ≤ B ^ 35 * I.loadOf t.X j := by
    intro j
    set i : I.Coord := .inr (.inr j)
    change |Z i - Xs i| ≤ B ^ 35 * t.X i
    have h1 : |Z i - Xs i| ≤ t.X i + B ^ 3 := by
      rw [abs_le]
      constructor <;> linarith [hZpos i, hXsP i, hdown i, hXsle i]
    have h2 : B ^ 3 ≤ B ^ 28 * t.X i := by
      have h3 := mul_le_mul_of_nonneg_left (hX i).1 (show 0 ≤ B ^ 28 by positivity)
      have h4 : B ^ 28 * (1 / B ^ 25) = B ^ 3 := by field_simp
      linarith only [h3, h4]
    have h5 : 1 + B ^ 28 ≤ B ^ 35 := by
      have h6 : (2 : ℝ) ≤ B ^ 7 := hB2.trans (by
        simpa using pow_le_pow_right₀ hB1 (show 1 ≤ 7 by norm_num))
      have h7 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ B ^ 28 by positivity)
      have h8 : 1 ≤ B ^ 28 := one_le_pow₀ hB1
      rw [show B ^ 35 = B ^ 7 * B ^ 28 by ring]
      linarith only [h7, h8]
    have h9 := mul_le_mul_of_nonneg_right h5 (hXpos i).le
    linarith only [h1, h2, h9]
  have hcostT := cost_transfer (costGrad I.totalCost) (U := t.X) (V := Xs) (X := Z) hXpos
    hclose hfar
  have hgE : gradError (costGrad I.totalCost) t.X Z ≤ 576 * d.L ^ 2 * η * C := by
    unfold gradError
    refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) hgd
    rw [abs_mul, abs_mul, abs_sub_comm]
  set D := bregman I.totalCost (I.loadOf t.X) (I.loadOf Xs) with hDdef
  have hD0 : 0 ≤ D := bregman_nonneg d.curvature _ _ hlX hlXs
  have hgE' : gradError (costGrad I.totalCost) t.X Xs ≤ 12 * d.L * (Real.sqrt (C * D) + D) :=
    l1_grad_diff_bound d.curvature _ _ hlX hlXs
  have hDsym : D ≤ symCost (costGrad I.totalCost) Xs t.X := by
    rw [← symCost_eq]
    have : 0 ≤ bregman I.totalCost (I.loadOf Xs) (I.loadOf t.X) :=
      bregman_nonneg d.curvature _ _ hlXs hlX
    change D ≤ D + bregman I.totalCost (I.loadOf Xs) (I.loadOf t.X)
    linarith
  have hΓm : t.Γ ≤ 9 * B := hg.2.trans (by linarith [hB.edges_le])
  have hτD : t.st.tau * D ≤ 9 * B := by
    have h1 := mul_le_mul_of_nonneg_left hDsym hτ0.le
    linarith only [h1, hJX, hbar0, hΓm, hΓ0]
  have hτC' : t.st.tau * C ≤ 34 * B ^ 2 :=
    (hτC.trans hG34').trans (mul_le_mul_of_nonneg_left hmε (by norm_num))
  have hsq : t.st.tau * Real.sqrt (C * D) ≤ 18 * B ^ 2 := by
    have h1 : t.st.tau * Real.sqrt (C * D) = Real.sqrt ((t.st.tau * C) * (t.st.tau * D)) := by
      rw [show (t.st.tau * C) * (t.st.tau * D) = t.st.tau ^ 2 * (C * D) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hτ0.le]
    rw [h1, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h2 := mul_le_mul hτC' hτD (mul_nonneg hτ0.le hD0) (by positivity)
    have h3 : B ^ 3 ≤ B ^ 4 := pow_le_pow_right₀ hB1 (by norm_num)
    have h4 : 0 ≤ B ^ 3 := by positivity
    linarith only [h2, h3, h4, show 34 * B ^ 2 * (9 * B) = 306 * B ^ 3 by ring,
      show (18 * B ^ 2) ^ 2 = 324 * B ^ 4 by ring]
  have hτgE' : t.st.tau * gradError (costGrad I.totalCost) t.X Xs ≤ B ^ 12 := by
    have h1 := mul_le_mul_of_nonneg_left hgE' hτ0.le
    have h2 : t.st.tau * (Real.sqrt (C * D) + D) ≤ 27 * B ^ 2 := by
      have h3 : B ≤ B ^ 2 := by nlinarith
      linarith only [hsq, hτD, h3]
    have h4 : 12 * d.L * (t.st.tau * (Real.sqrt (C * D) + D)) ≤ 12 * B * (27 * B ^ 2) :=
      mul_le_mul (by linarith) h2
        (mul_nonneg hτ0.le (add_nonneg (Real.sqrt_nonneg _) hD0)) (by positivity)
    have h5 : (324 : ℝ) ≤ B ^ 9 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB2 9
      norm_num at hh
      linarith
    have h6 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ B ^ 3 by positivity)
    rw [show B ^ 12 = B ^ 9 * B ^ 3 by ring]
    linarith only [h1, h4, h6, show 12 * B * (27 * B ^ 2) = 324 * B ^ 3 by ring]
  have hτgE : t.st.tau * gradError (costGrad I.totalCost) t.X Z ≤ B ^ 22 * η :=
    (mul_le_mul_of_nonneg_left hgE hτ0.le).trans
      (hτgd.trans (le_of_eq (by ring)))
  have hmain : Progress.barrierPart I Xs Z + t.st.tau * symCost (costGrad I.totalCost) Xs Z ≤
      (1 + 4 * η) * ((5 / 8) * t.Γ) + η * (24 * I.m + B ^ 57 + B ^ 12) := by
    have h1 := mul_le_mul_of_nonneg_left hcostT hτ0.le
    have h2 := mul_le_mul_of_nonneg_left hτgE (show 0 ≤ B ^ 35 by positivity)
    have h3 := mul_le_mul_of_nonneg_left hτgE' hη0
    have h4 := mul_le_mul_of_nonneg_left hJX (show 0 ≤ 1 + 4 * η by linarith)
    have h5 := mul_nonneg (mul_nonneg (show 0 ≤ 4 * η by linarith) hτ0.le) hsym0
    have h6 : B ^ 35 * (B ^ 22 * η) = η * B ^ 57 := by ring
    rw [hnu] at hbar
    linarith only [hbar, h1, h2, h3, h4, h5, h6]
  refine hmain.trans ?_
  have hbig : 24 * (I.m : ℝ) + B ^ 57 + B ^ 12 ≤ B ^ 60 := by
    have h1 : 24 * (I.m : ℝ) ≤ B ^ 57 := by
      have h2 : (24 : ℝ) ≤ B ^ 5 := by
        have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB2 5
        norm_num at hh
        linarith
      refine (mul_le_mul h2 hB.edges_le hm0 (by positivity)).trans ?_
      rw [← pow_succ]
      exact pow_le_pow_right₀ hB1 (by norm_num)
    have h3 : B ^ 12 ≤ B ^ 57 := pow_le_pow_right₀ hB1 (by norm_num)
    have h4 : (3 : ℝ) ≤ B ^ 3 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB2 3
      norm_num at hh
      linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ B ^ 57 by positivity)
    rw [show B ^ 60 = B ^ 3 * B ^ 57 by ring]
    linarith only [h1, h3, h5]
  have h6 := mul_le_mul_of_nonneg_left hbig hη0
  have h7 : η * B ^ 60 = 1 / B ^ 175 := by rw [hηdef]; field_simp
  have h8 : 1 / B ^ 175 ≤ t.Γ / 8 := by
    have h9 := hsmallpow 173 175 (by norm_num)
    have h11 := hsmallpow 171 173 (by norm_num)
    have h12 := hsmallpow 169 171 (by norm_num)
    linarith only [h9, h11, h12, hg.1]
  have h10 := mul_le_mul_of_nonneg_right hηsmall hΓ0.le
  linarith only [h6, h7, h8, h10, hΓ0]

end BlockFlow.Word

/-! # WP1d: the rounded, forest-corrected exit -/

namespace BlockFlow.Word

open Engine Engine.FixedGrid Engine.GridBracket
open BlockFlow.Impl BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Settings
open BlockFlow.Ipm BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver BlockFlow.Ipm.GridTrim
open BlockFlow.Ipm.Start BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep
open BlockFlow.Ipm.Certificate
open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Gen.ForestRouting
open BlockFlow.Algo BlockFlow.Rbcd Finset
open BlockFlow.Ipm.Nonlinear.Exit BlockFlow.Ipm.Exit BlockFlow.Ipm.CenterGap

variable {I : BlockInstance}

theorem active_point_bounds_at' {f0 : Fin I.m → ℝ} {L ε δ R τ : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R) (hτ : StartTau I f0 L R τ)
    {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv (chosenScheduleAt I f0 τ R) (costGrad I.totalCost) ε p r s) :
    ∀ i, 1 / dyadicScale R ^ 25 ≤ s.X i ∧ s.X i ≤ dyadicScale R ^ 10 := by
  apply scheduled_point_bounds_at hf0 hcurv hm h hτ p hs.valid hs.ipm.2.1
  intro Xs hXs
  rw [← hs.stage_eq] at hXs ⊢
  exact (hs.ipm.2.2.2.2.2.2 Xs hXs).trans hs.ipm.2.2.2.1

private theorem active_wnorm_bound_at {f0 : Fin I.m → ℝ} {L ε δ R τ : ℝ}
    (hcurv : CurvatureBound L I.totalCost) (hε : 0 < ε)
    (h : DataBounds I f0 L ε δ R) (hτ : StartTau I f0 L R τ) {phase : Phase} {r : ℕ} {s :
        IpmState I}
    (hs : ActiveInv (chosenScheduleAt I f0 τ R) (costGrad I.totalCost) ε phase r s) :
    wnorm I s.X s.y ≤ dyadicScale R ^ 13 := by
  let B := dyadicScale R
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hm0 : (0 : ℝ) ≤ I.m := Nat.cast_nonneg _
  have hΓ := active_gamma_le hs
  have hsqrt : Real.sqrt ((I.m : ℝ) * s.Γ) ≤ 3 * I.m := by
    have hh := mul_le_mul_of_nonneg_left hΓ hm0
    calc
      _ ≤ Real.sqrt ((3 * (I.m : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith only [hh])
      _ = _ := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
  have hres : I.weightedResidual (costGrad I.totalCost) s.st s.X s.y ≤ 6 * I.m := by
    have hh := hs.ipm.2.2.2.2.1
    linarith only [hh, hsqrt]
  have hG : I.Gval s.st s.X ≤ 200 * B ^ 2 := calc
    _ ≤ 200 * I.m / ε := hs.ipm.2.2.2.2.2.1
    _ = 200 * ((I.m : ℝ) * ε⁻¹) := by ring
    _ ≤ 200 * (B * B) := mul_le_mul_of_nonneg_left
      (mul_le_mul hB.edges_le hB.inv_eps_le (inv_nonneg.mpr hε.le) hB0.le) (by norm_num)
    _ = _ := by ring
  have hG0 := Center.Gval_nonneg I s.st hs.ipm.1.tau_pos hs.ipm.1.c_nonneg
    (fun i => (hs.ipm.2.1 i).le)
  have hcost : 5 * L * I.Gval s.st s.X ≤ 1000 * B ^ 3 := by
    have hh := mul_le_mul hB.curvature_le hG hG0 hB0.le
    nlinarith only [hh]
  have hcoef : (1009 : ℝ) ≤ B ^ 10 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 10
    norm_num at hh
    linarith
  have hBcube : B ≤ B ^ 3 := by
    simpa using (pow_le_pow_right₀ (show 1 ≤ B by linarith [hB.two_le])
      (show 1 ≤ 3 by decide))
  calc
    _ ≤ I.nu + 5 * L * I.Gval s.st s.X +
        I.weightedResidual (costGrad I.totalCost) s.st s.X s.y :=
      wnorm_le hcurv s.st hs.ipm.1.tau_pos.le hs.ipm.1.c_nonneg hs.ipm.2.1 s.y
    _ ≤ 1009 * B ^ 3 := by unfold BlockInstance.nu; linarith [hres, hcost, hB.edges_le]
    _ ≤ B ^ 10 * B ^ 3 := mul_le_mul_of_nonneg_right hcoef (pow_nonneg hB0.le 3)
    _ = _ := by ring

private theorem active_AT_bound_at {f0 : Fin I.m → ℝ} {L ε δ R τ : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (hε : 0 < ε)
    (h : DataBounds I f0 L ε δ R) (hτ : StartTau I f0 L R τ) {phase : Phase} {r : ℕ} {s :
        IpmState I}
    (hs : ActiveInv (chosenScheduleAt I f0 τ R) (costGrad I.totalCost) ε phase r s) :
    ∀ i, |I.AT s.y i| ≤ dyadicScale R ^ 38 := by
  let B := dyadicScale R
  have hB0 : 0 < B := by linarith [h.two_le.trans (le_dyadicScale R)]
  have hw := active_wnorm_bound_at hcurv hε h hτ hs
  have hx := active_point_bounds_at' hf0 hcurv hm h hτ hs
  intro i
  have hterm : |s.X i * I.AT s.y i| ≤ wnorm I s.X s.y := by
    unfold wnorm
    exact single_le_sum (fun j _ => abs_nonneg (s.X j * I.AT s.y j)) (mem_univ i)
  rw [abs_mul, abs_of_pos (hs.ipm.2.1 i)] at hterm
  have hmul : (1 / B ^ 25) * |I.AT s.y i| ≤ B ^ 13 :=
    (mul_le_mul_of_nonneg_right (hx i).1 (abs_nonneg _)).trans (hterm.trans hw)
  calc
    |I.AT s.y i| = (1 / B ^ 25 * |I.AT s.y i|) * B ^ 25 := by field_simp
    _ ≤ B ^ 13 * B ^ 25 := mul_le_mul_of_nonneg_right hmul (pow_nonneg hB0.le 25)
    _ = _ := by ring

private theorem active_price_gradient_bound_at {f0 : Fin I.m → ℝ} {L ε δ R τ : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (hε : 0 < ε)
    (h : DataBounds I f0 L ε δ R) (hτ : StartTau I f0 L R τ) {phase : Phase} {r : ℕ} {s :
        IpmState I}
    (hs : ActiveInv (chosenScheduleAt I f0 τ R) (costGrad I.totalCost) ε phase r s) :
    ∀ e, |I.G.grad (vertexPrices I s.y s.st.tau) e| ≤ dyadicScale R ^ 47 := by
  let B := dyadicScale R
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hAT := active_AT_bound_at hf0 hcurv hm hε h hτ hs
  have hτ := (chosen_tau_bounds_at h hτ phase hs.valid).1
  rw [← hs.stage_eq] at hτ
  intro e
  have hbal := Ipm.Exit.grad_bal_eq s.y e
  have hgrad : |I.G.grad (fun v => s.y (.inl v)) e| ≤ B ^ 40 := by
    rw [hbal]
    calc
      _ ≤ |I.AT s.y (.inl e) - I.AT s.y (.inr (.inl e))| +
          |I.coeff e * I.AT s.y (.inr (.inr (I.group e)))| := abs_add_le _ _
      _ ≤ |I.AT s.y (.inl e)| + |I.AT s.y (.inr (.inl e))| +
          |I.coeff e| * |I.AT s.y (.inr (.inr (I.group e)))| := by
        rw [abs_mul]
        exact add_le_add (abs_sub (I.AT s.y (.inl e)) (I.AT s.y (.inr (.inl e)))) le_rfl
      _ ≤ B ^ 38 + B ^ 38 + B * B ^ 38 := by
        have hc : |I.coeff e| ≤ B := by rw [abs_of_pos (I.coeff_pos e)]; exact hB.coeff_le e
        exact add_le_add (add_le_add (hAT _) (hAT _))
          (mul_le_mul hc (hAT _) (abs_nonneg _) hB0.le)
      _ = (2 + B) * B ^ 38 := by ring
      _ ≤ B ^ 2 * B ^ 38 := mul_le_mul_of_nonneg_right
        (by nlinarith [hB.two_le]) (pow_nonneg hB0.le 38)
      _ = _ := by ring
  have heq : I.G.grad (vertexPrices I s.y s.st.tau) e =
      I.G.grad (fun v => s.y (.inl v)) e / s.st.tau := by
    unfold vertexPrices Digraph.grad
    ring
  rw [heq, abs_div, abs_of_pos hs.ipm.1.tau_pos]
  calc
    _ ≤ B ^ 40 / s.st.tau := div_le_div_of_nonneg_right hgrad hs.ipm.1.tau_pos.le
    _ ≤ B ^ 40 / (1 / B ^ 7) := div_le_div_of_nonneg_left (by positivity) (by positivity) hτ
    _ = _ := by field_simp; ring

/-- Costs grow by at most a factor three under a small relative change of the loads. -/
private theorem cost_near {L η : ℝ} (hc : CurvatureBound L I.totalCost)
    {x z : Fin I.J → ℝ} (hx : x ∈ posOrthant) (hη : 0 < η) (hsmall : 24 * L * η ≤ 1)
    (hclose : ∀ j, |z j - x j| ≤ η * x j) : I.totalCost z ≤ 3 * I.totalCost x := by
  have hh : ∀ j, |((z j - x j) / η)| ≤ x j := by
    intro j
    rw [abs_div, abs_of_pos hη, div_le_iff₀ hη, mul_comm]
    exact hclose j
  have ht : |η| ≤ 1 / (4 * L) := by
    have hL := hc.1
    rw [abs_of_pos hη, le_div_iff₀ (by positivity)]
    nlinarith only [hsmall, mul_nonneg (show 0 ≤ L by linarith) hη.le]
  have h := line_max_bound hc x hx (fun j => (z j - x j) / η) hh η ht
  have heq : (x + η • fun j => (z j - x j) / η) = z := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rwa [heq] at h

/-- The certificate gap under bounded flow and reduced-gradient perturbations. -/
private theorem gap_perturb (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (out next : ExitResult I)
    {C H ηg ηf : ℝ} (hcap : ∀ e, I.cap e ≤ C)
    (hgrad : ∀ e, |reducedGrad I gC out.price out.flow e| ≤ H)
    (hg : ∀ e, |reducedGrad I gC next.price next.flow e -
      reducedGrad I gC out.price out.flow e| ≤ ηg)
    (hnext : InBounds I next.flow) (hf : ∀ e, |next.flow e - out.flow e| ≤ ηf) :
    I.objective next.flow - certificateValue I gC next.flow next.price ≤
      I.objective out.flow - certificateValue I gC out.flow out.price +
        (I.m : ℝ) * (ηg * C + H * ηf) := by
  rw [gap_eq_max_sum, gap_eq_max_sum]
  rw [← show ∑ _e : Fin I.m, (ηg * C + H * ηf) = (I.m : ℝ) * (ηg * C + H * ηf) by
    simp; ring, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  set g := reducedGrad I gC out.price out.flow e with hgdef
  set g' := reducedGrad I gC next.price next.flow e with hg'def
  set a := out.flow e - I.lower e with hadef
  set a' := next.flow e - I.lower e with ha'def
  set b := I.upper e - out.flow e with hbdef
  set b' := I.upper e - next.flow e with hb'def
  have ha : |a' - a| ≤ ηf := by
    rw [show a' - a = next.flow e - out.flow e by rw [hadef, ha'def]; ring]
    exact hf e
  have hb : |b' - b| ≤ ηf := by
    rw [show b' - b = -(next.flow e - out.flow e) by rw [hbdef, hb'def]; ring, abs_neg]
    exact hf e
  have hnext' := hnext e
  have hc := hcap e
  unfold BlockInstance.cap at hc
  have haprod : |g' * a' - g * a| ≤ ηg * C + H * ηf := product_perturb
    (show 0 ≤ a' by linarith [hnext'.1]) (show a' ≤ C by linarith [hnext'.2])
    (hgrad e) (hg e) ha
  have hbprod : |g' * b' - g * b| ≤ ηg * C + H * ηf := product_perturb
    (show 0 ≤ b' by linarith [hnext'.2]) (show b' ≤ C by linarith [hnext'.1])
    (hgrad e) (hg e) hb
  apply max_le
  · linarith only [(abs_le.mp haprod).2, le_max_left (g * a) (-(g * b))]
  · linarith only [(abs_le.mp hbprod).1, le_max_right (g * a) (-(g * b))]

/-- The unrounded candidate has gap `ν / τ + δ / 64`. -/
private theorem sharp_gap {f0 : Fin I.m → ℝ} {L ε δ R τ : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hc : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (hδ : 0 < δ) (h : DataBounds I f0 L ε δ R)
    (hτ : StartTau I f0 L R τ)
    (k : ℕ) (hk : k ≤ (chosenScheduleAt I f0 τ R).doublings) (s : IpmState I)
    (hs : s.st = (chosenScheduleAt I f0 τ R).stage (.objective k))
    (hinv : IpmInv I (costGrad I.totalCost) ε s) (hΓ : s.Γ ≤ precision R ^ 2)
    {U : I.Coord → ℝ} (hu : Center.IsCenter I s.st U)
    (hclose : ∀ i, |s.X i - U i| ≤ 3 * precision R * s.X i ∧
      |s.X i - U i| ≤ 3 * precision R * U i)
    {f : Fin I.m → ℝ} (hf : I.StrictlyFeasible f)
    (he : ∀ e, |f e - I.lower e - I.flowOf U e| ≤
      6 * ((I.m : ℝ) + 1) * precision R * min (I.flowOf s.X e) (I.slackOf s.X e)) :
    I.objective f - I.lowerBound f (vertexPrices I s.y s.st.tau) ≤
      I.nu / s.st.tau + δ / 64 := by
  let B := dyadicScale R
  let η := 30 * ((I.m : ℝ) + 1) * precision R
  have hB : DataBounds I f0 L ε δ B := h.mono (le_dyadicScale R)
  have hB2 : 2 ≤ B := hB.two_le
  have hb0 : 0 < B := by linarith
  have hb1 : 1 ≤ B := by linarith
  have hp : (chosenScheduleAt I f0 τ R).Valid (.objective k) := hk
  have hz : ∀ i, s.st.c i = 0 := by rw [hs]; exact fun _ => rfl
  have ht := hinv.1.tau_pos
  have hξ := chosen_precision_bounds h
  have hξ10 : precision R ≤ 1 / 10 := hξ.2.trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hlow : ∀ i, 1 / B ^ 18 ≤ U i := by
    rw [hs] at hu
    exact chosen_center_lower_at hf0 hc hm h hτ (.objective k) hp hu
  have hbox := box_ratio hB hinv.2.1 hlow hξ10 hclose
  have hrel := lift_relative hu.1 hu.2.1 hinv.2.1 hξ.1.le hξ10 hclose f he
  have hsmall : 24 * L * η ≤ 1 :=
    gradient_small hB.two_le hm hB.edges_le hB.curvature_le rfl
  have hη : 0 ≤ η := mul_nonneg (by positivity) hξ.1.le
  have hh := direct_gap hc ht hz hinv.2.1 hη hsmall
    (show 0 ≤ 2 * B ^ 21 by positivity) hf hrel hbox
  have hw := residual_bound hinv hm hξ.1.le hΓ
  have hcost := current_cost s hB hinv hz
  have hm0 : (0 : ℝ) ≤ I.m := by linarith
  have hξ0 := hξ.1.le
  have hmB := hB.edges_le
  have hLB := hB.curvature_le
  have hL1 := hc.1
  have h1 : η * I.nu ≤ 180 * B ^ 26 * precision R := by
    have h2 : η ≤ 60 * B * precision R :=
      mul_le_mul_of_nonneg_right (by linarith) hξ0
    have h3 : I.nu ≤ 3 * B := by unfold BlockInstance.nu; linarith
    have h4 := mul_le_mul h2 h3 (by unfold BlockInstance.nu; positivity)
      (by positivity : 0 ≤ 60 * B * precision R)
    have h5 : B ^ 2 ≤ B ^ 26 := pow_le_pow_right₀ hb1 (by norm_num)
    have h6 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ 180 * precision R by positivity)
    linarith only [h4, h6]
  have h7 : 2 * B ^ 21 * I.weightedResidual (costGrad I.totalCost) s.st s.X s.y ≤
      4 * B ^ 26 * precision R := by
    have h2 : I.weightedResidual (costGrad I.totalCost) s.st s.X s.y ≤ 2 * B * precision R :=
      hw.trans (mul_le_mul_of_nonneg_right (by linarith) hξ0)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * B ^ 21 by positivity)
    have h5 : B ^ 22 ≤ B ^ 26 := pow_le_pow_right₀ hb1 (by norm_num)
    have h6 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ 4 * precision R by positivity)
    linarith only [h3, h6]
  have h8 : s.st.tau * (2 * B ^ 21 * (576 * L ^ 2 * η * I.totalCost (I.loadOf s.X))) ≤
      13824000 * B ^ 26 * precision R := by
    have h2 : η ≤ 60 * B * precision R :=
      mul_le_mul_of_nonneg_right (by linarith) hξ0
    have h3 : 576 * L ^ 2 * η ≤ 576 * B ^ 2 * (60 * B * precision R) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hLB 2)
        (by norm_num)) h2 hη (by positivity)
    have hC : 0 ≤ I.totalCost (I.loadOf s.X) :=
      hc.2.2.1 _ (fun j => hinv.2.1 (.inr (.inr j)))
    have h4 := mul_le_mul h3 hcost (mul_nonneg ht.le hC)
      (by positivity : 0 ≤ 576 * B ^ 2 * (60 * B * precision R))
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * B ^ 21 by positivity)
    linarith only [h5]
  have h9 : s.st.tau * (I.objective f - I.lowerBound f (vertexPrices I s.y s.st.tau)) ≤
      I.nu + B ^ 50 * precision R := by
    have h10 : (14000000 : ℝ) ≤ B ^ 24 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB2 24
      norm_num at hh
      linarith
    have h11 := mul_le_mul_of_nonneg_right h10 (show 0 ≤ B ^ 26 * precision R by positivity)
    have h12 : B ^ 50 = B ^ 24 * B ^ 26 := by ring
    rw [h12]
    have h13 : 0 ≤ B ^ 26 * precision R := by positivity
    linarith only [hh, h1, h7, h8, h11, h13]
  have h14 : B ^ 50 * precision R ≤ δ * s.st.tau / 64 := by
    have h15 : B ^ 50 * precision R = 1 / B ^ 32 := by
      unfold precision
      change B ^ 50 * (1 / B ^ 82) = _
      field_simp
    have hτlo := (chosen_tau_bounds_at h hτ (.objective k) hp).1
    rw [← hs] at hτlo
    have hδlo : 1 / B ≤ δ := by
      have h16 := hB.inv_delta_le
      rw [← one_div, div_le_iff₀ hδ] at h16
      rw [div_le_iff₀ hb0]
      linarith
    have h17 : 1 / B ^ 8 ≤ δ * s.st.tau := by
      rw [show 1 / B ^ 8 = (1 / B) * (1 / B ^ 7) by ring]
      exact mul_le_mul hδlo hτlo (by positivity) hδ.le
    have h18 : (64 : ℝ) ≤ B ^ 24 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB2 24
      norm_num at hh
      linarith
    have h19 : 1 / B ^ 32 ≤ (1 / B ^ 8) / 64 := by
      rw [div_div]
      apply one_div_le_one_div_of_le (by positivity)
      rw [show B ^ 32 = B ^ 8 * B ^ 24 by ring]
      exact mul_le_mul_of_nonneg_left h18 (by positivity)
    rw [h15]
    exact h19.trans (div_le_div_of_nonneg_right h17 (by norm_num))
  rw [← mul_le_mul_iff_right₀ ht, mul_add, mul_div_cancel₀ _ ht.ne']
  linarith only [h9, h14]

/-- `Problem.grid_exit_correct` together with a polynomial bound on the rounded cost. -/
theorem grid_exit_facts (d : Problem I) {τ : ℝ} (hτ : StartTau I d.f0 d.L d.R τ)
    {k : ℕ} {s : IpmState I}
    (hs : ActiveInv (scheduleAt d τ) (costGrad I.totalCost) d.ε (.objective k) 0 s)
    {root : Fin I.n} (input : GridExitInput s d.R root)
    (F : Finset (Fin I.m))
    (hF : MaxSpanningForest I.G (fun e => min (I.flowOf s.X e) (I.slackOf s.X e)) F) :
    let next := input.result F
    (ExitOK (costGrad I.totalCost) d.δ s.st.tau next ∧ Margin (exitMargin d.R) next ∧
      I.objective next.flow - certificateValue I (costGrad I.totalCost) next.flow next.price ≤
        I.nu / s.st.tau + d.δ / 16) ∧
      I.totalCost (I.load next.flow) ≤ dyadicScale d.R ^ 20 := by
  set B := dyadicScale d.R with hBdef
  have hB := d.data.mono (le_dyadicScale d.R)
  rw [← hBdef] at hB
  have hB2 : 2 ≤ B := hB.two_le
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hbig : ∀ (c : ℝ) (a b : ℕ), c ≤ 2 ^ a → a ≤ b → c ≤ B ^ b := fun c a b hc hab =>
    hc.trans ((pow_le_pow_left₀ (by norm_num) hB2 a).trans (pow_le_pow_right₀ hB1 hab))
  let fbar := blend s.X
  let g : Fin I.m → ℝ := fun e => (input.blendNum e : ℝ) / input.denom
  let next := input.result F
  have hτ0 := hs.ipm.1.tau_pos
  have hbounds := chosen_schedule_bounds_at d.feasible d.curvature d.edges d.data hτ
    d.eps_pos d.eps_le d.delta_pos
  have hΓ := final_accuracy hbounds hs
  have hξ := chosen_precision_bounds d.data
  have hc : ∀ i, s.st.c i = 0 := by rw [hs.stage_eq]; exact fun _ => rfl
  obtain ⟨⟨Xs, hXs⟩, _⟩ := center_facts hs.ipm
  have hXslow : ∀ i, 1 / gridExitScale d.R ≤ Xs i := by
    have hXs' := hXs
    rw [hs.stage_eq] at hXs'
    exact chosen_center_grid_lower_at d.feasible d.curvature d.edges d.data hτ (.objective k)
      hs.valid hXs'
  obtain ⟨x, hx⟩ := exit_route_exists hXs.1 F hF
  let out : ExitResult I := candidate s x
  have hξ10 : precision d.R ≤ 1 / 10 := hξ.2.trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith [d.edges]))
  have hclose := close_of_J d.curvature s.st hτ0 hXs.2.1 hs.ipm.2.1 hξ.1.le hξ10
    ((hs.ipm.2.2.2.2.2.2 Xs hXs).trans hΓ)
  have hbal := exit_balance hXs.1 hXs.2.1 hs.ipm.2.1 hξ.1.le hξ.2 hclose F hF x hx
  have houtStrict : I.StrictlyFeasible out.flow := candidate_strict s x hbal.1 hbal.2.2
  have hflowerr : ∀ e, |out.flow e - I.lower e - I.flowOf Xs e| ≤
      6 * ((I.m : ℝ) + 1) * precision d.R * min (I.flowOf s.X e) (I.slackOf s.X e) := by
    intro e
    simpa only [out, candidate, add_sub_cancel_right] using hbal.2.1 e
  have hexact : I.objective out.flow -
      certificateValue I (costGrad I.totalCost) out.flow out.price ≤
        I.nu / s.st.tau + d.δ / 64 :=
    sharp_gap d.feasible d.curvature d.edges d.delta_pos d.data hτ k hs.valid s hs.stage_eq
      hs.ipm hΓ hXs hclose houtStrict hflowerr
  have hbalmargin := exit_balance_margin hXs.1 hXs.2.1 hs.ipm.2.1
    hξ.1.le hξ.2 hclose F hF x hx
  have hmargin : Margin (1 / (2 * gridExitScale d.R)) out := by
    intro e
    have hb := hbalmargin e
    have hlo : 1 / gridExitScale d.R ≤ I.flowOf Xs e := hXslow (.inl e)
    have hhi : 1 / gridExitScale d.R ≤ I.slackOf Xs e := hXslow (.inr (.inl e))
    unfold BlockInstance.cap at hb
    change I.lower e + 1 / (2 * gridExitScale d.R) ≤ fbar e + x e + I.lower e ∧
      fbar e + x e + I.lower e ≤ I.upper e - 1 / (2 * gridExitScale d.R)
    rw [show 1 / (2 * gridExitScale d.R) = (1 / gridExitScale d.R) / 2 by ring]
    exact ⟨by linarith only [hlo, hb.1], by linarith only [hhi, hb.2]⟩
  obtain ⟨y, hy⟩ := repair_exists_perturbed I.G hF.1 hF.2.1 (g := g) hx
  have hyNum : Routes I.G F (fun v => (input.demandNum v : ℝ) / input.denom -
      I.G.inflow (fun e => (input.blendNum e : ℝ) / input.denom) v) y := by
    simp_rw [input.demand_eq]
    exact hy
  have hgrid : ∀ e, next.flow e = g e + y e + I.lower e := by
    intro e
    change ((repairNumerator I.G F input.blendNum input.demandNum e + input.lowerNum e : ℤ) : ℝ) /
      input.denom = _
    push_cast
    rw [add_div, repairNumerator_eq I.G hF.1 input.blendNum input.demandNum _ hyNum e,
      input.lower_eq]
  have heta : 0 ≤ exitGridError d.R := by unfold exitGridError; positivity
  have hetaB : exitGridError d.R = 1 / B ^ 100 := exitGridError_eq d.R
  have hpert := repair_perturbation I.G hF.1 hx hy heta input.blend_error
  have hflowError : ∀ e, |next.flow e - out.flow e| ≤ ((I.m : ℝ) + 1) * exitGridError d.R := by
    intro e
    rw [hgrid e]
    change |g e + y e + I.lower e - (fbar e + x e + I.lower e)| ≤ _
    rw [show g e + y e + I.lower e - (fbar e + x e + I.lower e) =
      (g e + y e) - (fbar e + x e) by ring]
    exact hpert e
  have hmargNext : Margin (exitMargin d.R) next := by
    intro e
    have hroom := grid_exit_margin_room d.data
    have herr := abs_le.mp (hflowError e)
    have hmarg := hmargin e
    exact ⟨by linarith only [herr.1, hroom, hmarg.1],
      by linarith only [herr.2, hroom, hmarg.2]⟩
  have hθ : 0 < exitMargin d.R := by
    unfold exitMargin exitScale dyadicScale
    positivity
  have hstrict : I.StrictlyFeasible next.flow := by
    refine ⟨fun e => ?_, ?_⟩
    · have hh := hmargNext e
      constructor <;> linarith [hh.1, hh.2]
    · intro v
      have hfun : next.flow = g + y + I.lower := funext hgrid
      rw [hfun, I.G.inflow_add, congr_fun (repaired_inflow I.G hy) v]
      unfold BlockInstance.shiftedDemand
      ring
  have hfeas : I.Feasible next.flow := ⟨fun e => ⟨(hstrict.1 e).1.le, (hstrict.1 e).2.le⟩,
    hstrict.2⟩
  have hload : ∀ j, 0 < I.load next.flow j := fun j => liftStart_pos hstrict (.inr (.inr j))
  have hzout : I.load out.flow ∈ posOrthant :=
    fun j => liftStart_pos houtStrict (.inr (.inr j))
  have hzX : I.loadOf s.X ∈ posOrthant := fun j => hs.ipm.2.1 (.inr (.inr j))
  have hC0 : 0 ≤ I.totalCost (I.load out.flow) := d.curvature.2.2.1 _ hzout
  have hCX0 : 0 ≤ I.totalCost (I.loadOf s.X) := d.curvature.2.2.1 _ hzX
  have hCX : I.totalCost (I.loadOf s.X) ≤ 200 * B ^ 9 := by
    have h1 := current_cost s hB hs.ipm hc
    have h2 := (chosen_tau_bounds_at d.data hτ (.objective k) hs.valid).1
    rw [← hBdef, show (chosenScheduleAt I d.f0 τ d.R).stage (.objective k) = s.st from
      hs.stage_eq.symm] at h2
    have h3 := (mul_le_mul_of_nonneg_right h2 hCX0).trans h1
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (pow_pos hB0 7)] at h3
    linarith only [h3, show 200 * B ^ 2 * B ^ 7 = 200 * B ^ 9 by ring]
  set ηX := 30 * ((I.m : ℝ) + 1) * precision d.R with hηXdef
  have hηX : 0 < ηX := mul_pos (by positivity) hξ.1
  have hηXs : 24 * d.L * ηX ≤ 1 :=
    gradient_small hB2 d.edges hB.edges_le hB.curvature_le rfl
  have hrelX : ∀ j, |I.load out.flow j - I.loadOf s.X j| ≤ ηX * I.loadOf s.X j := fun j =>
    lift_relative hXs.1 hXs.2.1 hs.ipm.2.1 hξ.1.le hξ10 hclose out.flow hflowerr
      (.inr (.inr j))
  have hCout : I.totalCost (I.load out.flow) ≤ 600 * B ^ 9 := by
    have h := cost_near d.curvature hzX hηX hηXs hrelX
    linarith only [h, hCX]
  have hflowlo : ∀ e, 1 / B ^ 17 ≤ out.flow e - I.lower e := by
    intro e
    have h1 := (hmargin e).1
    have h2 : 1 / B ^ 17 ≤ 1 / (2 * gridExitScale d.R) := by
      change _ ≤ 1 / (2 * B ^ 16)
      apply one_div_le_one_div_of_le (by positivity)
      rw [show B ^ 17 = B * B ^ 16 by ring]
      exact mul_le_mul_of_nonneg_right hB2 (by positivity)
    linarith only [h1, h2]
  have hzlo : ∀ j, 1 / B ^ 18 ≤ I.load out.flow j := by
    intro j
    obtain ⟨e, he⟩ := I.group_nonempty j
    have hmem : e ∈ Finset.univ.filter (fun e => I.group e = j) := by simp [he]
    have ha : 1 / B ≤ I.coeff e := by
      have h := hB.inv_coeff_le e
      rw [← one_div, div_le_iff₀ (I.coeff_pos e)] at h
      rw [div_le_iff₀ hB0]
      linarith
    have h1 := mul_le_mul ha (hflowlo e) (by positivity) (I.coeff_pos e).le
    have h2 : (1 / B) * (1 / B ^ 17) = 1 / B ^ 18 := by field_simp
    rw [h2] at h1
    exact h1.trans (single_le_sum (f := fun e => I.coeff e * (out.flow e - I.lower e))
      (fun e' _ => mul_nonneg (I.coeff_pos e').le
        (sub_nonneg.mpr (houtStrict.1 e').1.le)) hmem)
  have hcard : (I.m : ℝ) + 1 ≤ B ^ 2 := by nlinarith [hB.edges_le]
  have hzdiff : ∀ j, |I.load next.flow j - I.load out.flow j| ≤ 1 / B ^ 96 := by
    intro j
    unfold BlockInstance.load
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ e, |I.coeff e * (next.flow e - I.lower e) -
        I.coeff e * (out.flow e - I.lower e)| ≤ B * (B ^ 2 * exitGridError d.R) := by
      intro e
      rw [show I.coeff e * (next.flow e - I.lower e) - I.coeff e * (out.flow e - I.lower e) =
        I.coeff e * (next.flow e - out.flow e) by ring, abs_mul, abs_of_pos (I.coeff_pos e)]
      exact mul_le_mul (hB.coeff_le e)
        ((hflowError e).trans (mul_le_mul_of_nonneg_right hcard heta)) (abs_nonneg _) hB0.le
    refine (sum_le_sum (fun e _ => hterm e)).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => by positivity)).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hB.edges_le (by positivity)).trans (le_of_eq ?_)
    rw [hetaB]
    field_simp
  set ηz : ℝ := 1 / B ^ 78 with hηz
  have hηz0 : 0 < ηz := by positivity
  have hηzs : 24 * d.L * ηz ≤ 1 := by
    have h1 : d.L * ηz ≤ B * ηz := mul_le_mul_of_nonneg_right hB.curvature_le hηz0.le
    have h2 : B * ηz = 1 / B ^ 77 := by rw [hηz]; field_simp
    have h3 : (24 : ℝ) ≤ B ^ 77 := hbig 24 5 77 (by norm_num) (by norm_num)
    have h4 : 24 * (1 / B ^ 77) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      exact h3
    linarith only [h1, h2, h4]
  have hrelz : ∀ j, |I.load next.flow j - I.load out.flow j| ≤ ηz * I.load out.flow j := by
    intro j
    refine (hzdiff j).trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (hzlo j) hηz0.le))
    rw [hηz]
    field_simp
  have hCnext : I.totalCost (I.load next.flow) ≤ B ^ 20 := by
    have h := cost_near d.curvature hzout hηz0 hηzs hrelz
    have h1 : (1800 : ℝ) ≤ B ^ 11 := hbig 1800 11 11 (by norm_num) le_rfl
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ B ^ 9 by positivity)
    rw [show B ^ 20 = B ^ 11 * B ^ 9 by ring]
    linarith only [h, hCout, h2]
  have hCout' : I.totalCost (I.load out.flow) ≤ B ^ 20 := by
    have h1 : (600 : ℝ) ≤ B ^ 11 := hbig 600 11 11 (by norm_num) le_rfl
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ B ^ 9 by positivity)
    rw [show B ^ 20 = B ^ 11 * B ^ 9 by ring]
    linarith only [hCout, h2]
  have hzinv : ∀ j (a t : ℝ), 0 ≤ t → I.load out.flow j * a ≤ t → 0 ≤ a → a ≤ t * B ^ 18 := by
    intro j a t ht hle ha
    have h1 := (mul_le_mul_of_nonneg_right (hzlo j) ha).trans hle
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (pow_pos hB0 18)] at h1
    exact h1
  have hgval : ∀ j, |costGrad I.totalCost (I.load out.flow) j| ≤ B ^ 42 := by
    intro j
    have h1 := l1_grad_bound d.curvature _ hzout
    have h2 : I.load out.flow j * |costGrad I.totalCost (I.load out.flow) j| ≤
        5 * B * B ^ 20 := by
      have h3 := single_le_sum (f := fun j => |I.load out.flow j *
        costGrad I.totalCost (I.load out.flow) j|) (fun _ _ => abs_nonneg _) (mem_univ j)
      rw [abs_mul, abs_of_pos (hzout j)] at h3
      refine h3.trans (h1.trans ?_)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hB.curvature_le (by norm_num)) hCout' hC0
        (by positivity)
    refine (hzinv j _ _ (by positivity) h2 (abs_nonneg _)).trans ?_
    have h4 : (5 : ℝ) ≤ B ^ 3 := hbig 5 3 3 (by norm_num) le_rfl
    have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ B ^ 39 by positivity)
    rw [show B ^ 42 = B ^ 3 * B ^ 39 by ring]
    linarith only [h5, show 5 * B * B ^ 20 * B ^ 18 = 5 * B ^ 39 by ring]
  have hgdiff : ∀ j, |costGrad I.totalCost (I.load next.flow) j -
      costGrad I.totalCost (I.load out.flow) j| ≤ 1 / B ^ 28 := by
    intro j
    have h1 := relative_gradient d.curvature hzout
      (show I.load next.flow ∈ posOrthant from hload) hηz0.le hηzs hrelz
    have h2 : I.load out.flow j * |costGrad I.totalCost (I.load next.flow) j -
        costGrad I.totalCost (I.load out.flow) j| ≤ 576 * B ^ 2 * ηz * B ^ 20 := by
      have h3 := single_le_sum (f := fun j => |I.load out.flow j *
        (costGrad I.totalCost (I.load next.flow) j -
          costGrad I.totalCost (I.load out.flow) j)|) (fun _ _ => abs_nonneg _) (mem_univ j)
      rw [abs_mul, abs_of_pos (hzout j)] at h3
      refine h3.trans (h1.trans ?_)
      have hL0 : 0 ≤ d.L := by linarith [d.curvature.1]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hL0 hB.curvature_le 2) (by norm_num)) hηz0.le) hCout' hC0
        (by positivity)
    refine (hzinv j _ _ (by positivity) h2 (abs_nonneg _)).trans ?_
    have h4 : (576 : ℝ) ≤ B ^ 10 := hbig 576 10 10 (by norm_num) le_rfl
    have h5 : 576 * B ^ 2 * ηz * B ^ 20 * B ^ 18 = 576 * (1 / B ^ 38) := by
      rw [hηz]; field_simp
    have h6 : B ^ 10 * (1 / B ^ 38) = 1 / B ^ 28 := by field_simp
    rw [h5, ← h6]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have hpgrad := active_price_gradient_bound_at d.feasible d.curvature d.edges d.eps_pos
    d.data hτ hs
  have hred : ∀ e, |reducedGrad I (costGrad I.totalCost) out.price out.flow e| ≤ B ^ 48 := by
    intro e
    unfold reducedGrad
    refine (abs_sub _ _).trans ?_
    have h1 : |I.coeff e * costGrad I.totalCost (I.load out.flow) (I.group e)| ≤ B * B ^ 42 := by
      rw [abs_mul, abs_of_pos (I.coeff_pos e)]
      exact mul_le_mul (hB.coeff_le e) (hgval _) (abs_nonneg _) hB0.le
    have h2 : |I.G.grad out.price e| ≤ B ^ 47 := hpgrad e
    have h3 : B ^ 43 ≤ B ^ 47 := pow_le_pow_right₀ hB1 (by norm_num)
    have h4 := mul_le_mul_of_nonneg_right hB2 (show 0 ≤ B ^ 47 by positivity)
    rw [show B ^ 48 = B * B ^ 47 by ring]
    linarith only [h1, h2, h3, h4, show B * B ^ 42 = B ^ 43 by ring]
  have hredchange : ∀ e, |reducedGrad I (costGrad I.totalCost) next.price next.flow e -
      reducedGrad I (costGrad I.totalCost) out.price out.flow e| ≤
        2 * exitGridError d.R + 1 / B ^ 27 := by
    intro e
    have hp : |I.G.grad next.price e - I.G.grad out.price e| ≤ 2 * exitGridError d.R := by
      have h1 := input.price_error (I.G.head e)
      have h2 := input.price_error (I.G.tail e)
      unfold Digraph.grad
      rw [show next.price (I.G.head e) - next.price (I.G.tail e) -
          (out.price (I.G.head e) - out.price (I.G.tail e)) =
          (next.price (I.G.head e) - (out.price (I.G.head e) - out.price root)) -
          (next.price (I.G.tail e) - (out.price (I.G.tail e) - out.price root)) by ring]
      refine (abs_sub _ _).trans ?_
      rw [two_mul]
      exact add_le_add h1 h2
    have hg : |I.coeff e * costGrad I.totalCost (I.load next.flow) (I.group e) -
        I.coeff e * costGrad I.totalCost (I.load out.flow) (I.group e)| ≤ 1 / B ^ 27 := by
      rw [← mul_sub, abs_mul, abs_of_pos (I.coeff_pos e)]
      refine (mul_le_mul (hB.coeff_le e) (hgdiff _) (abs_nonneg _) hB0.le).trans (le_of_eq ?_)
      field_simp
    unfold reducedGrad
    rw [show I.coeff e * costGrad I.totalCost (I.load next.flow) (I.group e) -
        I.G.grad next.price e - (I.coeff e * costGrad I.totalCost (I.load out.flow) (I.group e) -
        I.G.grad out.price e) =
        (I.coeff e * costGrad I.totalCost (I.load next.flow) (I.group e) -
          I.coeff e * costGrad I.totalCost (I.load out.flow) (I.group e)) -
        (I.G.grad next.price e - I.G.grad out.price e) by ring]
    exact (abs_sub _ _).trans (by linarith only [hg, hp])
  have hgapNew := gap_perturb (costGrad I.totalCost) out next hB.cap_le hred hredchange
    hfeas.1 hflowError
  have hgapRoom := grid_exit_gap_room d.delta_pos d.data
  rw [← hBdef] at hgapRoom
  have hextra : (I.m : ℝ) * (1 / B ^ 27 * B) ≤ d.δ / 64 := by
    have hδlo : 1 / B ≤ d.δ := by
      have h16 := hB.inv_delta_le
      rw [← one_div, div_le_iff₀ d.delta_pos] at h16
      rw [div_le_iff₀ hB0]
      linarith
    have h1 : (I.m : ℝ) * (1 / B ^ 27 * B) ≤ B * (1 / B ^ 27 * B) :=
      mul_le_mul_of_nonneg_right hB.edges_le (by positivity)
    have h2 : B * (1 / B ^ 27 * B) = 1 / B ^ 25 := by field_simp
    have h3 : (64 : ℝ) ≤ B ^ 24 := hbig 64 6 24 (by norm_num) (by norm_num)
    have h4 : 1 / B ^ 25 ≤ (1 / B) / 64 := by
      rw [div_div]
      apply one_div_le_one_div_of_le (by positivity)
      rw [show B ^ 25 = B * B ^ 24 by ring]
      exact mul_le_mul_of_nonneg_left h3 hB0.le
    exact (h1.trans_eq h2).trans (h4.trans (div_le_div_of_nonneg_right hδlo (by norm_num)))
  have htight : I.objective next.flow - certificateValue I (costGrad I.totalCost)
      next.flow next.price ≤ I.nu / s.st.tau + d.δ / 16 := by
    have hsplit : (I.m : ℝ) * ((2 * exitGridError d.R + 1 / B ^ 27) * B +
        B ^ 48 * (((I.m : ℝ) + 1) * exitGridError d.R)) =
        (I.m : ℝ) * (2 * exitGridError d.R * B +
          B ^ 48 * (((I.m : ℝ) + 1) * exitGridError d.R)) +
        (I.m : ℝ) * (1 / B ^ 27 * B) := by ring
    linarith only [hgapNew, hsplit, hgapRoom, hextra, hexact, d.delta_pos]
  exact ⟨⟨⟨hfeas, subgradient_at_positive hs.ipm.1.grad hload,
    htight.trans (by linarith [d.delta_pos])⟩, hmargNext, htight⟩, hCnext⟩

end BlockFlow.Word

/-! # The remaining statements -/

namespace BlockFlow.Word

open Engine Engine.FixedGrid Engine.GridBracket
open BlockFlow.Impl BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Settings
open BlockFlow.Ipm BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver BlockFlow.Ipm.GridTrim
open BlockFlow.Ipm.Start BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep
open BlockFlow.Ipm.Certificate
open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Gen.ForestRouting
open BlockFlow.Algo BlockFlow.Rbcd Finset

variable {I : BlockInstance}

/-- At `B ^ 240` the combined input and quotient errors are at most `B⁻²²⁷`. -/
private theorem exact_lower_error_cap {B : ℝ} (hB : 2 ≤ B) :
    1 / B ^ 240 + 2 / B ^ 240 + B ^ 11 * (2 / B ^ 240) ≤ 1 / B ^ 227 := by
  have hBpos : 0 < B := by linarith
  have h3 : 3 ≤ B ^ 11 := calc
    _ ≤ B ^ 2 := by nlinarith
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have hB2 : 3 ≤ B ^ 2 := by nlinarith
  calc
    _ = (3 + 2 * B ^ 11) / B ^ 240 := by ring
    _ ≤ 3 * B ^ 11 / B ^ 240 := div_le_div_of_nonneg_right (by linarith) (pow_nonneg hBpos.le _)
    _ ≤ B ^ 2 * B ^ 11 / B ^ 240 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB2 (pow_nonneg hBpos.le _)) (pow_nonneg hBpos.le _)
    _ = _ := by field_simp

/-! ## WP1a: rounded readout -/

/-- `refine_accepted_margin` together with the bound `G ≤ 34 m / ε` that
`refine_step_inv` proves internally. -/
theorem refine_accepted_margin34 {L ε q : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {t : IpmState I} (ht : TrimmedInv (costGrad I.totalCost) ε t)
    (hGs : ∀ Xs, Center.IsCenter I t.st Xs → I.Gval t.st Xs ≤ 20 * I.m / ε)
    (cuts : List (Finset (Fin (I.n + I.m)))) (hq : 0 ≤ q)
    (hcover : ∀ u, ({u} : Finset (Fin (I.n + I.m))) ∈ cuts)
    (hcuts : BlockFlow.Gen.CutCoords.CongestionGuarantee (splitGraph I.G)
      (splitWeights I t.X) cuts q)
    (p : RefineParameters) (hp : p.Valid I.m t.Γ L ε q (refineDimension I cuts.length))
    (hyp : Hyp I t.X cuts (costGrad I.totalCost) p.h p.alpha p.mu)
    (r : Fin (Fintype.card I.Coord) → ℝ)
    (v : Fin (Fintype.card (Fin cuts.length ⊕ Fin I.J)) → ℝ)
    (hpass : Passes (system t.X t.y t.st (costGrad I.totalCost) cuts hyp ht.stage.tau_pos.le)
      p.eta (r, v)) :
    RefineMargin (costGrad I.totalCost) ε (refineResult t cuts p r v) ∧
      I.Gval (refineResult t cuts p r v).st (refineResult t cuts p r v).X ≤ 34 * I.m / ε := by
  refine ⟨refine_accepted_margin hcurv hG hm hε0 hε1 ht hGs cuts hq hcover hcuts p hp hyp r v
    hpass, ?_⟩
  obtain ⟨hex, hprices⟩ := trimmed_center_facts ht
  exact (refine_step_inv34 hcurv hG hε0 hε1 hm rfl (card_coord_le I) t ht.stage ht.pos
    ht.gamma_pos ht.gamma_le ht.progress ht.residual ht.cost ht.stage.tau_pos ht.stage.c_nonneg
    ht.trimmed hGs hprices hex cuts hq hcover hcuts hyp hp.h_lo hp.h_hi hp.alpha_lo hp.ell_lo
    hp.log_m hp.log_dim hp.eta_pos.le hp.eta_mu hp.eta_J hp.eta_Phi hp.eta_res hp.eta_price
    r v hpass.2.2 hpass.1 hpass.2.1).2


/-- `refine_accepted_margin34` for an iterate indexed by any numbering (D78). -/
theorem refine_accepted_margin34_with {L ε q : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {t : IpmState I} (ht : TrimmedInv (costGrad I.totalCost) ε t)
    (hGs : ∀ Xs, Center.IsCenter I t.st Xs → I.Gval t.st Xs ≤ 20 * I.m / ε)
    (cuts : List (Finset (Fin (I.n + I.m)))) (hq : 0 ≤ q)
    (hcover : ∀ u, ({u} : Finset (Fin (I.n + I.m))) ∈ cuts)
    (hcuts : BlockFlow.Gen.CutCoords.CongestionGuarantee (splitGraph I.G)
      (splitWeights I t.X) cuts q)
    (p : RefineParameters) (hp : p.Valid I.m t.Γ L ε q (refineDimension I cuts.length))
    (hyp : Hyp I t.X cuts (costGrad I.totalCost) p.h p.alpha p.mu)
    {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}
    (r : Fin (Fintype.card I.Coord) → ℝ)
    (v : Fin (Fintype.card (Fin cuts.length ⊕ Fin I.J)) → ℝ)
    (hpass : Passes (systemWith t.X t.y t.st (costGrad I.totalCost) cuts eC eP eB hyp
      ht.stage.tau_pos.le) p.eta (r, v)) :
    RefineMargin (costGrad I.totalCost) ε (refineResultWith eC t cuts eP p r v) ∧
      I.Gval (refineResultWith eC t cuts eP p r v).st
        (refineResultWith eC t cuts eP p r v).X ≤ 34 * I.m / ε := by
  rw [refineResultWith_eq]
  exact refine_accepted_margin34 hcurv hG hm hε0 hε1 ht hGs cuts hq hcover hcuts p hp hyp _ _
    (passes_systemWith hpass)
/-- Nonlinear sibling of `Outer.rounded_active`. -/
theorem rounded_refine_inv (d : Problem I) {τ : ℝ} (hτ : StartTau I d.f0 d.L d.R τ)
    {phase : Phase} {r : ℕ} {s t : IpmState I}
    (hs : ActiveInv (scheduleAt d τ) (costGrad I.totalCost) d.ε phase (r + 1) s)
    (hst : t.st = s.st) (hΓ : t.Γ = s.Γ / 2)
    (ht : RefineMargin (costGrad I.totalCost) d.ε t)
    (hG34 : I.Gval t.st t.X ≤ 34 * I.m / d.ε)
    {S D : ℕ} (hS : dyadicScale d.R ^ 260 ≤ (S : ℝ))
    (hD : (D : ℝ) ≤ dyadicScale d.R ^ 8)
    (q : PointData I.n I.m I.J)
    (hx : ∀ i, q.primal S i ≤ t.X i ∧ t.X i - q.primal S i < 1 / (S : ℝ))
    (hy : ∀ i, |t.y i - q.prices S i| ≤ (2 * (D : ℝ) + 1) / S) :
    ActiveInv (scheduleAt d τ) (costGrad I.totalCost) d.ε phase r (q.model S t.st t.Γ) := by
  set B := dyadicScale d.R with hBdef
  have hB := d.data.mono (le_dyadicScale d.R)
  have hB2 : 2 ≤ B := hB.two_le
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hstage := hst.trans hs.stage_eq
  have htarget : t.Γ = (scheduleAt d τ).gamma r := by
    rw [hΓ, hs.gamma_eq, (scheduleAt d τ).gamma_refine r hs.refinements_le]
  have htinv := ht.inv
  have hX : ∀ i, 1 / B ^ 25 ≤ t.X i ∧ t.X i ≤ B ^ 10 := by
    apply scheduled_point_bounds_at d.feasible d.curvature d.edges d.data hτ phase hs.valid
      htinv.2.1
    intro Xs hXs
    rw [← hstage] at hXs ⊢
    exact (htinv.2.2.2.2.2.2 Xs hXs).trans htinv.2.2.2.1
  have hXpos := htinv.2.1
  have hΓ0 : 0 < t.Γ := htinv.2.2.1
  have hg := chosen_gamma_bounds_at (I := I) (f0 := d.f0) (τ := τ) d.data.two_le d.edges r
  rw [← hBdef, show (chosenScheduleAt I d.f0 τ d.R).gamma r = t.Γ from htarget.symm] at hg
  set Z : I.Coord → ℝ := q.primal S with hZdef
  have hS0 : (0 : ℝ) < S := (pow_pos hB0 260).trans_le hS
  set η : ℝ := 1 / B ^ 235 with hηdef
  have hη0 : 0 ≤ η := by positivity
  have hdiff : ∀ i, 0 ≤ t.X i - Z i ∧ t.X i - Z i ≤ η * t.X i := by
    intro i
    refine ⟨by linarith [(hx i).1], ?_⟩
    have h1 : 1 / (S : ℝ) ≤ 1 / B ^ 260 := one_div_le_one_div_of_le (pow_pos hB0 _) hS
    have h2 : 1 / B ^ 260 = η * (1 / B ^ 25) := by rw [hηdef]; field_simp
    have h3 := mul_le_mul_of_nonneg_left (hX i).1 hη0
    linarith [(hx i).2]
  have hηsmall : η ≤ 1 / 24 := by
    refine le_trans ?_ (show (1 : ℝ) / 1000 ≤ 1 / 24 by norm_num)
    have h3 : (1000 : ℝ) ≤ B ^ 235 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB2 10
      norm_num at hh
      exact (show (1000 : ℝ) ≤ B ^ 10 by linarith).trans (pow_le_pow_right₀ hB1 (by norm_num))
    exact one_div_le_one_div_of_le (by norm_num) h3
  have hZpos : I.Pos Z := by
    intro i
    have := mul_le_mul_of_nonneg_right hηsmall (hXpos i).le
    linarith [(hdiff i).2, hXpos i]
  have hdown : ∀ i, Z i ≤ t.X i := fun i => (hx i).1
  have hrel : ∀ i, |Z i / t.X i - 1| ≤ η := by
    intro i
    rw [show Z i / t.X i - 1 = -((t.X i - Z i) / t.X i) by
        field_simp [(hXpos i).ne']; ring,
      abs_neg, abs_of_nonneg (div_nonneg (hdiff i).1 (hXpos i).le), div_le_iff₀ (hXpos i)]
    exact (hdiff i).2
  have hlX : I.loadOf t.X ∈ posOrthant := fun j => hXpos (.inr (.inr j))
  have hlZ : I.loadOf Z ∈ posOrthant := fun j => hZpos (.inr (.inr j))
  have hclose : ∀ j, |I.loadOf Z j - I.loadOf t.X j| ≤ η * I.loadOf t.X j := by
    intro j
    have hd := hdiff (.inr (.inr j))
    change |Z (.inr (.inr j)) - t.X (.inr (.inr j))| ≤ η * t.X (.inr (.inr j))
    rw [abs_sub_comm, abs_of_nonneg hd.1]
    exact hd.2
  have a : ReadoutData d t Z B η :=
    ⟨hB, hηdef, ht, hG34, hX, hg, hZpos, hdown, hrel, hclose⟩
  have hcost := readout_cost a
  have hinv : IpmInv I (costGrad I.totalCost) d.ε ⟨Z, q.prices S, t.st, t.Γ⟩ := by
    refine ⟨htinv.1, hZpos, hΓ0, htinv.2.2.2.1, readout_residual a hS hD _ hy, ?_,
      (readout_progress a :)⟩
    refine hcost.trans ?_
    rw [mul_div_assoc, mul_div_assoc]
    linarith only [div_nonneg (Nat.cast_nonneg (α := ℝ) I.m) d.eps_pos.le]
  exact ⟨hs.valid, (Nat.le_succ r).trans hs.refinements_le, hstage, htarget, hinv,
    fun _ => hcost, hs.scale⟩

/-! ## Trim with exact loads -/

/-- `Transfer.transfer_J` for a general convex cost when the loads are unchanged. -/
theorem transfer_J_equal_loads {L : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (st : I.Stage) (hτ : 0 ≤ st.tau) {U V X : I.Coord → ℝ} (hU : I.Pos U)
    (hV : I.Pos V) (hX : I.Pos X) (hload : I.loadOf X = I.loadOf U)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hclose : ∀ i, |X i / U i - 1| ≤ δ) :
    I.Jmeas (costGrad I.totalCost) st V X ≤
      (1 + 4 * δ) * I.Jmeas (costGrad I.totalCost) st V U + 8 * δ * I.nu := by
  rw [J_eq _ _ hV hX, J_eq _ _ hV hU]
  have hsym : symCost (costGrad I.totalCost) V X = symCost (costGrad I.totalCost) V U := by
    unfold symCost
    rw [hload]
  have h0 : 0 ≤ symCost (costGrad I.totalCost) V U := by
    have h := symCost_nonneg hcurv hV hU
    exact h
  have hb := barrier_transfer st hU hV hX hδ0 hδ hclose
  rw [hsym]
  nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ 4 * δ by linarith) hτ) h0]

/-- `weightedResidual_down` for any cost gradient when the loads are unchanged. -/
theorem weightedResidual_down_equal_loads (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage)
    (y : I.Row → ℝ) {Y Z : I.Coord → ℝ} (hY : I.Pos Y) (hZ : I.Pos Z)
    (hload : I.loadOf Z = I.loadOf Y) {η : ℝ} (hdown : ∀ i, Z i ≤ Y i)
    (hclose : ∀ i, |Z i / Y i - 1| ≤ η) :
    I.weightedResidual gC st Z y ≤ I.weightedResidual gC st Y y + η * I.nu := by
  have hsame : I.weightedResidual gC st Z y =
      I.weightedResidual (fun _ => gC (I.loadOf Y)) st Z y := by
    unfold BlockInstance.weightedResidual
    refine sum_congr rfl fun i _ => ?_
    rcases i with e | e | j <;>
      simp only [BlockInstance.residual, BlockInstance.gradPsi, hload]
  have hsame' : I.weightedResidual gC st Y y =
      I.weightedResidual (fun _ => gC (I.loadOf Y)) st Y y := by
    unfold BlockInstance.weightedResidual
    refine sum_congr rfl fun i _ => ?_
    rcases i with e | e | j <;>
      simp only [BlockInstance.residual, BlockInstance.gradPsi]
  rw [hsame, hsame']
  exact weightedResidual_down _ st y hY hZ hdown hclose

/-- `G_down_linear` for any cost when the loads are unchanged. -/
theorem G_down_equal_loads (st : I.Stage) (hc : ∀ i, 0 ≤ st.c i) {Y Z : I.Coord → ℝ}
    (hload : I.loadOf Z = I.loadOf Y) (hdown : ∀ i, Z i ≤ Y i) :
    I.Gval st Z ≤ I.Gval st Y := by
  unfold BlockInstance.Gval
  rw [hload]
  exact add_le_add le_rfl (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdown i) (hc i))

/-- Sibling of `active_lower_trimmed_inv`, for any point slightly below the exact trim
with the same loads. The `23/8` load margin of the original is not needed, because
`TrimOK` already gives `P ≤ 3 · load` and the loads do not change. -/
theorem lower_trimmed_inv_equal_loads {f0 : Fin I.m → ℝ} {L ε δ R τ : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R) (hτ : StartTau I f0 L R τ)
    {p : Phase} {r : Nat} {s : IpmState I}
    (hs : ActiveInv (chosenScheduleAt I f0 τ R) (costGrad I.totalCost) ε p r s)
    (lam : Fin I.J → ℝ) (hlam : TrimOK s lam)
    (Z : I.Coord → ℝ) (hdown : ∀ i, Z i ≤ (trimState s lam).X i)
    (hrel : ∀ i, |Z i / (trimState s lam).X i - 1| ≤ 1 / dyadicScale R ^ 202)
    (hload : I.loadOf Z = I.loadOf s.X) :
    TrimmedInv (costGrad I.totalCost) ε ⟨Z, s.y, s.st, 5 * s.Γ⟩ := by
  have hB := h.mono (le_dyadicScale R)
  have hΓ := hs.ipm.2.2.1
  have hΓ9 : s.Γ ≤ 9 * I.m := by
    rw [hs.gamma_eq]
    exact (chosen_gamma_bounds_at (f0 := f0) (τ := τ) h.two_le hm r).2
  have hX := hs.ipm.2.1
  have hY : I.Pos (Trim.trimmed I s.X lam) := Trim.trimmed_pos hX hlam.1
  have hYdef : (trimState s lam).X = Trim.trimmed I s.X lam := rfl
  rw [hYdef] at hdown hrel
  set Y := Trim.trimmed I s.X lam with hYY
  set η := 1 / dyadicScale R ^ 202 with hηdef
  have hη0 : 0 ≤ η := by
    have : 0 < dyadicScale R := by linarith [hB.two_le]
    positivity
  have hη : η ≤ 1 / 24 := eta_small hB.two_le
  have hZ : I.Pos Z := by
    intro i
    have h1 := (abs_le.mp ((hrel i).trans hη)).1
    have h2 : 0 < Z i / Y i := by linarith
    exact (div_pos_iff_of_pos_right (hY i)).mp h2
  have hloadY : I.loadOf Z = I.loadOf Y := by
    rw [hload]
    funext j
    exact (Trim.trimmed_load_eq (I := I) (X := s.X) (lam := lam) j).symm
  have hΓlo : 1 / dyadicScale R ^ 169 ≤ s.Γ := by
    rw [hs.gamma_eq]
    exact (chosen_gamma_bounds_at (f0 := f0) (τ := τ) h.two_le hm r).1
  have hbudget : η * I.nu ≤ s.Γ / 32 := eta_budget hB.two_le hB.edges_le hΓlo
  refine ⟨hs.ipm.1, hZ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0 < 5 * s.Γ
    linarith
  · change 5 * s.Γ ≤ 50 * I.m
    linarith
  · intro Xs hXs
    change I.Jmeas (costGrad I.totalCost) s.st Xs Z ≤ 5 * s.Γ
    have hJ : I.Jmeas (costGrad I.totalCost) s.st Xs Y ≤ 3 * s.Γ :=
      trimmed_J_three hcurv hs.ipm hlam.1 hXs
    have ht := transfer_J_equal_loads hcurv s.st hs.ipm.1.tau_pos.le hY hXs.2.1 hZ hloadY
      hη0 (hη.trans (by norm_num)) hrel
    have hmul := mul_le_mul_of_nonneg_left hJ (by linarith : 0 ≤ 1 + 4 * η)
    have hfac : (1 + 4 * η) * (3 * s.Γ) ≤ 4 * s.Γ := by
      have hh := mul_le_mul_of_nonneg_right hη hΓ.le
      nlinarith
    linarith
  · change I.weightedResidual (costGrad I.totalCost) s.st Z s.y ≤
      12 * Real.sqrt (I.m * (5 * s.Γ))
    have hres : I.weightedResidual (costGrad I.totalCost) s.st Y s.y ≤
        19 * Real.sqrt (I.m * s.Γ) := trimmed_residual_margin hcurv hs.ipm hΓ9 hlam.1
    have ht := weightedResidual_down_equal_loads (costGrad I.totalCost) s.st s.y hY hZ hloadY
      hdown hrel
    let u := Real.sqrt (I.m * s.Γ)
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have hΓu : s.Γ ≤ 3 * u := by
      have hh : s.Γ ^ 2 ≤ 9 * (I.m * s.Γ) := by nlinarith
      have hroot := Real.sqrt_le_sqrt hh
      rw [Real.sqrt_sq hΓ.le, show (9:ℝ) * (I.m * s.Γ) = 3 ^ 2 * (I.m * s.Γ) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at hroot
      exact hroot
    have hroot : Real.sqrt (I.m * (5 * s.Γ)) = Real.sqrt 5 * u := by
      rw [show (I.m:ℝ) * (5 * s.Γ) = 5 * (I.m * s.Γ) by ring, Real.sqrt_mul (by norm_num)]
    have h5 : (2:ℝ) ≤ Real.sqrt 5 := by
      have hh := Real.sqrt_le_sqrt (show (2:ℝ) ^ 2 ≤ 5 by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at hh
    have hr := mul_le_mul_of_nonneg_right h5 hu0
    rw [hroot]
    change I.weightedResidual (costGrad I.totalCost) s.st Y s.y ≤ 19 * u at hres
    linarith
  · change I.Gval s.st Z ≤ 200 * I.m / ε
    exact (G_down_equal_loads s.st hs.ipm.1.c_nonneg hloadY hdown).trans
      ((Trim.trim_G_le s.st hs.ipm.1.c_nonneg hX hlam.1).trans hs.ipm.2.2.2.2.2.1)
  · intro j
    change I.P (I.flowOf Z) j ≤ 3 * I.loadOf Z j
    have hP : I.P (I.flowOf Z) j ≤ I.P (I.flowOf Y) j := by
      unfold BlockInstance.P
      exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hdown (.inl e)) (I.coeff_pos e).le
    rw [hload]
    exact hP.trans (hlam.2 j)


/-- With exact stored slacks and loads, `exactPoint` meets the premises of
`lower_trimmed_inv_equal_loads`. -/
theorem active_exactPoint_bounds {C : ℕ} {f0 : Fin I.m → ℝ} {L ε δ R τ : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R) (hτ : StartTau I f0 L R τ)
    {p : Phase} {r : Nat} {s : IpmState I}
    (hs : ActiveInv (chosenScheduleAt I f0 τ R) (costGrad I.totalCost) ε p r s)
    {S : ℕ} (hS : (sharpGrid R : ℝ) ≤ S)
    {x : IpmIn Nat I.n I.m I.J C I.K} (hr : Rounded I s.X x S)
    (hg : x.group = I.group)
    (hslack : ∀ e, point S (x.slack e) = I.slackOf s.X e)
    (hload : ∀ j, point S (x.load j) = I.loadOf s.X j)
    (lam : Fin I.J → ℕ) (hlam : TrimOK s (fun j => point S (lam j))) :
    let Y := (trimState s (fun j => point S (lam j))).X
    let Z := exactPoint x S lam
    (∀ i, Z i ≤ Y i ∧ |Z i / Y i - 1| ≤ 1 / dyadicScale R ^ 202) ∧
      I.loadOf Z = I.loadOf s.X := by
  intro Y Z
  set B := dyadicScale R with hBdef
  have hB := h.mono (le_dyadicScale R)
  have hBpos : 0 < B := by linarith [hB.two_le]
  have hX := hs.ipm.2.1
  have hx := active_point_bounds_at' hf0 hcurv hm h hτ hs
  have hY := trimmed_point_bounds_at hf0 hcurv hm h hτ hs hlam
  change ∀ i, 1 / B ^ 25 ≤ Y i ∧ Y i ≤ B ^ 10 at hY
  have hS' : B ^ 240 ≤ (S : ℝ) := by rw [hBdef, ← sharpGrid_cast R]; exact hS
  have hS0 : 0 < S := by
    have : (0 : ℝ) < S := (pow_pos hBpos 240).trans_le hS'
    exact_mod_cast this
  have hYpos (i : I.Coord) : 0 < Y i := (by positivity : 0 < 1 / B ^ 25).trans_le (hY i).1
  have hsame (i : I.Coord) (hi : Z i = Y i) : Z i ≤ Y i ∧ |Z i / Y i - 1| ≤ 1 / B ^ 202 := by
    refine ⟨hi.le, ?_⟩
    rw [hi, div_self (hYpos i).ne', sub_self, abs_zero]
    positivity
  refine ⟨fun i => ?_, ?_⟩
  · rcases i with e | (e | j)
    · have ha := I.coeff_pos e
      have hf : 0 ≤ I.flowOf s.X e := (hX (.inl e)).le
      have hratio : I.flowOf s.X e / I.coeff e ≤ B ^ 11 := by
        rw [div_eq_mul_inv, show B ^ 11 = B ^ 10 * B by ring]
        exact mul_le_mul (hx (.inl e)).2 (hB.inv_coeff_le e)
          (inv_nonneg.mpr ha.le) (pow_nonneg hBpos.le _)
      have hround := FixedGridTrim.Apply.lowerIndex_good S (lam (I.group e))
        hS0 (x.coeff e,x.flow e) ha hf (hr.coeff e) (hr.flow e)
      have heq : Z (.inl e) =
          point S (FixedGridTrim.Apply.lowerIndex S (lam (I.group e)) (x.coeff e,x.flow e)) := by
        simp only [Z, exactPoint, lowerIndices, hg]
      have hle : Z (.inl e) ≤ Y (.inl e) := by rw [heq]; exact hround.1
      have herr : |Z (.inl e) - Y (.inl e)| ≤ 1 / B ^ 227 := by
        rw [heq]
        refine hround.2.trans ?_
        have h1 : 1 / (S : ℝ) ≤ 1 / B ^ 240 :=
          div_le_div_of_nonneg_left zero_le_one (pow_pos hBpos _) hS'
        have h2 : 2 / (S : ℝ) ≤ 2 / B ^ 240 :=
          div_le_div_of_nonneg_left (by norm_num) (pow_pos hBpos _) hS'
        refine le_trans ?_ (exact_lower_error_cap hB.two_le)
        exact add_le_add (add_le_add h1 h2)
          (mul_le_mul hratio h2 (by positivity) (pow_nonneg hBpos.le _))
      refine ⟨hle, ?_⟩
      have hrel : |Z (.inl e) - Y (.inl e)| ≤ (1 / B ^ 202) * Y (.inl e) := by
        apply herr.trans
        rw [show 1 / B ^ 227 = (1 / B ^ 202) * (1 / B ^ 25) by field_simp]
        exact mul_le_mul_of_nonneg_left (hY _).1 (by positivity)
      rw [show Z (.inl e) / Y (.inl e) - 1 = (Z (.inl e) - Y (.inl e)) / Y (.inl e) by
          field_simp [(hYpos (.inl e)).ne'],
        abs_div, abs_of_pos (hYpos (.inl e))]
      exact (div_le_iff₀ (hYpos _)).mpr hrel
    · exact hsame _ (hslack e)
    · exact hsame _ (hload j)
  · funext j
    exact hload j

end BlockFlow.Word

/-! ## WP1c: sampling magnitudes from approximations -/

namespace BlockFlow.Rbcd.SaddleSystem.SamplingMagnitudes

variable (S : SaddleSystem)

private theorem lowered_le {a t e : ℝ} (h : |a - t| ≤ e / 2) :
    max 0 (|a| - e / 2) ≤ |t| := by
  refine max_le (abs_nonneg _) ?_
  have h' := (le_abs_self (abs a - abs t)).trans ((abs_abs_sub_abs_le_abs_sub a t).trans h)
  linarith

/-- Take absolute values, lower by `e/2` and clip at zero. -/
noncomputable def ofApprox (matrix : Fin S.N → Fin S.p → ℝ) (offset : Fin S.p → ℝ)
    (primal : Fin S.N → ℝ) (e : ℝ)
    (hmatrix : ∀ c j, |matrix c j - S.M c j| ≤ e / 2)
    (hoffset : ∀ j, |offset j - S.g j| ≤ e / 2)
    (hprimal : ∀ c, |primal c - S.F 0 c| ≤ e / 2) : SamplingMagnitudes S where
  matrix c j := max 0 (|matrix c j| - e / 2)
  offset j := max 0 (|offset j| - e / 2)
  primal c := max 0 (|primal c| - e / 2)
  matrix_nonneg _ _ := le_max_left _ _
  matrix_le c j := lowered_le (hmatrix c j)
  offset_nonneg _ := le_max_left _ _
  offset_le j := lowered_le (hoffset j)
  primal_nonneg _ := le_max_left _ _
  primal_le c := lowered_le (hprimal c)

theorem accurate_of_approx (matrix : Fin S.N → Fin S.p → ℝ) (offset : Fin S.p → ℝ)
    (primal : Fin S.N → ℝ) (e : ℝ)
    (hmatrix : ∀ c j, |matrix c j - S.M c j| ≤ e / 2)
    (hoffset : ∀ j, |offset j - S.g j| ≤ e / 2)
    (hprimal : ∀ c, |primal c - S.F 0 c| ≤ e / 2) :
    (ofApprox S matrix offset primal e hmatrix hoffset hprimal).Accurate e := by
  have key : ∀ a t : ℝ, |a - t| ≤ e / 2 → |t| - max 0 (|a| - e / 2) ≤ e := by
    intro a t h
    have h' := (le_abs_self (abs t - abs a)).trans (abs_abs_sub_abs_le_abs_sub t a)
    rw [abs_sub_comm t a] at h'
    linarith [le_max_right (0 : ℝ) (|a| - e / 2)]
  exact ⟨fun c j => key _ _ (hmatrix c j), fun j => key _ _ (hoffset j),
    fun c => key _ _ (hprimal c)⟩

end BlockFlow.Rbcd.SaddleSystem.SamplingMagnitudes

/-! ## WP1d: outward certificate test and rounded exit -/

namespace BlockFlow.Ipm.Nonlinear.Problem

open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.Certificate BlockFlow.Gen
open BlockFlow.Gen.Curvature BlockFlow.Gen.ForestRouting BlockFlow.Word

variable {I : BlockInstance} (d : Problem I)

/-- Nonlinear `LinearProblem.outward_testOK`. -/
theorem outward_testOK (hK : (I.K : ℝ) ≤ dyadicScale d.R) (out : ExitResult I) {η : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ exitGridError d.R)
    (input : OutwardCertificateInput (costGrad I.totalCost) out η) :
    OutwardTestOK (costGrad I.totalCost) d.ε d.δ out (input.upper d.ε) := by
  obtain ⟨hlo, hhi⟩ := input.bounds hη0 d.eps_pos.le d.eps_le
  refine ⟨hlo, hhi.trans (add_le_add le_rfl ?_)⟩
  let B := dyadicScale d.R
  have hB := d.data.mono (le_dyadicScale d.R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hδinv := hB.inv_delta_le
  rw [← one_div, div_le_iff₀ d.delta_pos] at hδinv
  have hδlo : 1 / B ≤ d.δ := by rw [div_le_iff₀ hB0]; linarith
  have hpow : (24 : ℝ) ≤ B ^ 98 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 5
    norm_num at hh
    exact (show (24 : ℝ) ≤ B ^ 5 by linarith only [hh]).trans
      (pow_le_pow_right₀ (by linarith [hB.two_le]) (by decide))
  rw [exitGridError_eq] at hη
  change η ≤ 1 / B ^ 100 at hη
  calc
    _ ≤ 3 * B * (1 / B ^ 100) := mul_le_mul
      (by linarith [hB.edges_le, show (I.K : ℝ) ≤ B from hK]) hη hη0 (by positivity)
    _ = 3 / B ^ 99 := by field_simp
    _ = (3 / B ^ 98) / B := by rw [div_div, pow_succ]
    _ ≤ (1 / 8) / B := div_le_div_of_nonneg_right
      (by rw [div_le_iff₀ (pow_pos hB0 _)]; linarith only [hpow]) hB0.le
    _ = (1 / B) / 8 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hδlo (by norm_num)

/-- Nonlinear `LinearProblem.grid_exit_correct`: the rounded, forest-corrected exit. -/
theorem grid_exit_correct {τ : ℝ} (hτ : StartTau I d.f0 d.L d.R τ)
    {k : ℕ} {s : IpmState I}
    (hs : ActiveInv (scheduleAt d τ) (costGrad I.totalCost) d.ε (.objective k) 0 s)
    {root : Fin I.n} (input : GridExitInput s d.R root)
    (F : Finset (Fin I.m))
    (hF : MaxSpanningForest I.G (fun e => min (I.flowOf s.X e) (I.slackOf s.X e)) F) :
    let next := input.result F
    ExitOK (costGrad I.totalCost) d.δ s.st.tau next ∧ Margin (exitMargin d.R) next ∧
      I.objective next.flow - certificateValue I (costGrad I.totalCost) next.flow next.price ≤
        I.nu / s.st.tau + d.δ / 16 := by
  exact (grid_exit_facts d hτ hs input F hF).1

/-- Evaluator errors of weighted relative size `B⁻¹⁶⁰` at the rounded exit loads give
gap terms and block costs within half of the grid allowance. -/
theorem exit_eval_error {τ : ℝ} (hτ : StartTau I d.f0 d.L d.R τ)
    {k : ℕ} {s : IpmState I}
    (hs : ActiveInv (scheduleAt d τ) (costGrad I.totalCost) d.ε (.objective k) 0 s)
    {root : Fin I.n} (input : GridExitInput s d.R root)
    (F : Finset (Fin I.m))
    (hF : MaxSpanningForest I.G (fun e => min (I.flowOf s.X e) (I.slackOf s.X e)) F)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / dyadicScale d.R ^ 160)
    (grad : Fin I.J → ℝ) (cost : Fin I.K → ℝ)
    (hgrad : ∀ j, |grad j - costGrad I.totalCost (I.load (input.result F).flow) j| *
      I.load (input.result F).flow j ≤ η * I.totalCost (I.load (input.result F).flow))
    (hcost : ∀ b, |cost b - I.cost b (I.load (input.result F).flow)| ≤
      η * I.totalCost (I.load (input.result F).flow)) :
    (∀ e, |gapTerm (fun _ => grad) (input.result F) e -
        gapTerm (costGrad I.totalCost) (input.result F) e| ≤ exitGridError d.R / 2) ∧
      ∀ b, |cost b - I.cost b (I.load (input.result F).flow)| ≤ exitGridError d.R / 2 := by
  obtain ⟨⟨_, hmarg, _⟩, hC⟩ := grid_exit_facts d hτ hs input F hF
  set next := input.result F with hnext
  set B := dyadicScale d.R with hBdef
  have hB := d.data.mono (le_dyadicScale d.R)
  rw [← hBdef] at hB
  have hB2 : 2 ≤ B := hB.two_le
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hbig : ∀ (c : ℝ) (a b : ℕ), c ≤ 2 ^ a → a ≤ b → c ≤ B ^ b := fun c a b hc hab =>
    hc.trans ((pow_le_pow_left₀ (by norm_num) hB2 a).trans (pow_le_pow_right₀ hB1 hab))
  have hflow : ∀ e, 1 / B ^ 19 ≤ next.flow e - I.lower e := by
    intro e
    have h1 := (hmarg e).1
    have h2 : 1 / B ^ 19 ≤ exitMargin d.R := by
      change _ ≤ 1 / (2 * B ^ 18)
      apply one_div_le_one_div_of_le (by positivity)
      rw [show B ^ 19 = B * B ^ 18 by ring]
      exact mul_le_mul_of_nonneg_right hB2 (by positivity)
    linarith only [h1, h2]
  have hslack : ∀ e, 0 ≤ I.upper e - next.flow e := by
    intro e
    have h1 := (hmarg e).2
    have h2 : 0 ≤ exitMargin d.R := by
      change 0 ≤ 1 / (2 * B ^ 18)
      positivity
    linarith only [h1, h2]
  have hz : ∀ j, 1 / B ^ 20 ≤ I.load next.flow j := by
    intro j
    obtain ⟨e, he⟩ := I.group_nonempty j
    have hmem : e ∈ Finset.univ.filter (fun e => I.group e = j) := by simp [he]
    have ha : 1 / B ≤ I.coeff e := by
      have h := hB.inv_coeff_le e
      rw [← one_div, div_le_iff₀ (I.coeff_pos e)] at h
      rw [div_le_iff₀ hB0]
      linarith
    have h1 := mul_le_mul ha (hflow e) (by positivity) (I.coeff_pos e).le
    have h2 : (1 / B) * (1 / B ^ 19) = 1 / B ^ 20 := by field_simp
    rw [h2] at h1
    exact h1.trans (Finset.single_le_sum (f := fun e => I.coeff e * (next.flow e - I.lower e))
      (fun e' _ => mul_nonneg (I.coeff_pos e').le
        (le_trans (by positivity) (hflow e'))) hmem)
  have hC0 : 0 ≤ I.totalCost (I.load next.flow) :=
    d.curvature.2.2.1 _ (fun j => lt_of_lt_of_le (by positivity) (hz j))
  have hηC : η * I.totalCost (I.load next.flow) ≤ 1 / B ^ 140 := by
    refine (mul_le_mul hη hC hC0 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have hhalf : ∀ a : ℕ, 101 ≤ a → 1 / B ^ a ≤ exitGridError d.R / 2 := by
    intro a ha
    rw [exitGridError_eq, ← hBdef, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    calc B ^ 100 * 2 ≤ B ^ 100 * B := mul_le_mul_of_nonneg_left hB2 (by positivity)
      _ = B ^ 101 := (pow_succ _ _).symm
      _ ≤ B ^ a := pow_le_pow_right₀ hB1 ha
  have hg : ∀ j, |grad j - costGrad I.totalCost (I.load next.flow) j| ≤ 1 / B ^ 120 := by
    intro j
    have h1 := (hgrad j).trans hηC
    have h2 := (mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)).trans h1
    rw [mul_one_div, div_le_iff₀ (pow_pos hB0 20)] at h2
    refine h2.trans (le_of_eq ?_)
    field_simp
  refine ⟨fun e => ?_, fun b => (hcost b).trans (hηC.trans (hhalf 140 (by norm_num)))⟩
  have hdr : |reducedGrad I (fun _ => grad) next.price next.flow e -
      reducedGrad I (costGrad I.totalCost) next.price next.flow e| ≤ B * (1 / B ^ 120) := by
    unfold reducedGrad
    rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos (I.coeff_pos e)]
    exact mul_le_mul (hB.coeff_le e) (hg _) (abs_nonneg _) hB0.le
  have hcap := hB.cap_le e
  unfold BlockInstance.cap at hcap
  have key : ∀ r r' a b : ℝ, 0 ≤ a → a ≤ B → 0 ≤ b → b ≤ B → |r' - r| ≤ B * (1 / B ^ 120) →
      |max (r' * a) (-(r' * b)) - max (r * a) (-(r * b))| ≤ 1 / B ^ 118 := by
    intro r r' a b ha haB hb hbB hr
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [← sub_mul, abs_mul, abs_of_nonneg ha]
      refine (mul_le_mul hr haB ha (by positivity)).trans (le_of_eq ?_)
      field_simp
    · rw [neg_sub_neg, ← sub_mul, abs_mul, abs_of_nonneg hb, abs_sub_comm]
      refine (mul_le_mul hr hbB hb (by positivity)).trans (le_of_eq ?_)
      field_simp
  have ha0 : 0 ≤ next.flow e - I.lower e := le_trans (by positivity) (hflow e)
  have hb0 := hslack e
  exact (key _ _ _ _ ha0 (by linarith only [hcap, hb0]) hb0
    (by linarith only [hcap, ha0]) hdr).trans (hhalf 118 (by norm_num))

end BlockFlow.Ipm.Nonlinear.Problem

namespace BlockFlow.Ipm.Driver

/-- The service of the outward test, from two-sided approximations within `η/2`. -/
noncomputable def OutwardCertificateInput.ofApprox {I : BlockInstance}
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (out : ExitResult I) (η : ℝ)
    (gap : Fin I.m → ℝ) (cost : Fin I.K → ℝ)
    (hgap : ∀ e, |gap e - gapTerm gC out e| ≤ η / 2)
    (hcost : ∀ j, |cost j - I.cost j (I.load out.flow)| ≤ η / 2) :
    OutwardCertificateInput gC out η where
  gapUpper e := gap e + η / 2
  costLower j := cost j - η / 2
  gap_spec e := by
    have h := abs_le.mp (hgap e)
    constructor <;> linarith [h.1, h.2]
  cost_spec j := by
    have h := abs_le.mp (hcost j)
    constructor <;> linarith [h.1, h.2]

end BlockFlow.Ipm.Driver

/-! ## Checks against the linear (max-flow) statements -/

namespace BlockFlow.Word

open BlockFlow.Impl BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Ipm
      BlockFlow.Ipm.Loop
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Start BlockFlow.Ipm.Nonlinear BlockFlow.Gen
open BlockFlow.Gen.Curvature

variable {I : BlockInstance}

/-- A linear singleton problem as a general problem. `LinearProblem` carries no size
bound, so it is an extra argument. -/
def linearToProblem (d : LinearProblem I) (hsize : (I.n + I.m : ℝ) ≤ d.R) : Problem I :=
  { d with size := hsize }

/-- The certified start at the exact cost is the existing start. -/
example (f0 : Fin I.m → ℝ) (L : ℝ) :
    startStageWith I f0 L (I.totalCost (I.load f0)) = startStage I f0 L := rfl

/-- WP1a recovers the conclusion of `Outer.rounded_active` (finer grid, sharper cost). -/
example (d : LinearProblem I) (hsize : (I.n + I.m : ℝ) ≤ d.R)
    {phase : Phase} {r : ℕ} {s t : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase (r + 1) s)
    (hst : t.st = s.st) (hΓ : t.Γ = s.Γ / 2)
    (ht : RefineMargin (costGrad I.totalCost) d.ε t)
    (hG34 : I.Gval t.st t.X ≤ 34 * I.m / d.ε)
    {S D : ℕ} (hS : dyadicScale d.R ^ 260 ≤ (S : ℝ))
    (hD : (D : ℝ) ≤ dyadicScale d.R ^ 8)
    (q : PointData I.n I.m I.J)
    (hx : ∀ i, q.primal S i ≤ t.X i ∧ t.X i - q.primal S i < 1 / (S : ℝ))
    (hy : ∀ i, |t.y i - q.prices S i| ≤ (2 * (D : ℝ) + 1) / S) :
    ActiveInv d.schedule (costGrad I.totalCost) d.ε phase r (q.model S t.st t.Γ) :=
  rounded_refine_inv (linearToProblem d hsize)
    (startTau_exact d.feasible d.curvature d.data) hs hst hΓ ht hG34 hS hD q hx hy

/-- WP1d recovers `LinearProblem.outward_testOK`. -/
example (d : LinearProblem I) (hsize : (I.n + I.m : ℝ) ≤ d.R) (out : ExitResult I)
    (input : OutwardCertificateInput (costGrad I.totalCost) out (exitGridError d.R)) :
    OutwardTestOK (costGrad I.totalCost) d.ε d.δ out (input.upper d.ε) := by
  have hKJ : I.J = I.K := by
    simpa using Fintype.card_congr (Equiv.ofBijective I.block d.singleton)
  have hJm : I.J ≤ I.m := by
    simpa using Fintype.card_le_of_surjective I.group I.group_nonempty
  have hK : (I.K : ℝ) ≤ dyadicScale d.R :=
    (Nat.cast_le.mpr (hKJ ▸ hJm)).trans (d.data.edges_le.trans (le_dyadicScale d.R))
  exact (linearToProblem d hsize).outward_testOK hK out
    (by unfold exitGridError; positivity) le_rfl input

/-- The exact-load trim specializes to the linear problem's schedule. -/
example (d : LinearProblem I) {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p r s)
    (lam : Fin I.J → ℝ) (hlam : TrimOK s lam)
    (Z : I.Coord → ℝ) (hdown : ∀ i, Z i ≤ (trimState s lam).X i)
    (hrel : ∀ i, |Z i / (trimState s lam).X i - 1| ≤ 1 / dyadicScale d.R ^ 202)
    (hload : I.loadOf Z = I.loadOf s.X) :
    TrimmedInv (costGrad I.totalCost) d.ε ⟨Z, s.y, s.st, 5 * s.Γ⟩ :=
  lower_trimmed_inv_equal_loads d.feasible d.curvature d.edges d.data
    (startTau_exact d.feasible d.curvature d.data) hs lam hlam Z hdown hrel hload

/-- WP1d recovers the contract of `LinearProblem.grid_exit_correct`. -/
example (d : LinearProblem I) (hsize : (I.n + I.m : ℝ) ≤ d.R) {k : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε (.objective k) 0 s)
    {root : Fin I.n} (input : GridExitInput s d.R root) (F : Finset (Fin I.m))
    (hF : BlockFlow.Gen.ForestRouting.MaxSpanningForest I.G
      (fun e => min (I.flowOf s.X e) (I.slackOf s.X e)) F) :
    let next := input.result F
    ExitOK (costGrad I.totalCost) d.δ s.st.tau next ∧ Margin (exitMargin d.R) next ∧
      I.objective next.flow -
        BlockFlow.Ipm.Certificate.certificateValue I (costGrad I.totalCost) next.flow
          next.price ≤ I.nu / s.st.tau + d.δ / 16 :=
  (linearToProblem d hsize).grid_exit_correct
    (startTau_exact d.feasible d.curvature d.data) hs input F hF

/-- WP1c with exact values: the true magnitudes are accurate with no error. -/
example (S : BlockFlow.Rbcd.SaddleSystem) :
    (BlockFlow.Rbcd.SaddleSystem.SamplingMagnitudes.ofApprox S S.M S.g (S.F 0) 0
      (by simp) (by simp) (by simp)).Accurate 0 :=
  BlockFlow.Rbcd.SaddleSystem.SamplingMagnitudes.accurate_of_approx S _ _ _ _ _ _ _

end BlockFlow.Word
