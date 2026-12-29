import BlockFlow.Word.Rounding

/-!
# Trim precision for an admissible start scale

The point, load and bisection bounds of the fixed-grid trim, stated for `chosenScheduleAt`
instead of the exact start of `chosenSchedule`.
-/

namespace BlockFlow.Word

open Engine Engine.FixedGrid Engine.GridBracket
open BlockFlow.Impl BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Settings
open BlockFlow.Ipm BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver BlockFlow.Ipm.GridTrim
open BlockFlow.Ipm.Start BlockFlow.Ipm.Nonlinear
open BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Algo

variable {I : BlockInstance}

section TauTrim
open Finset
variable {C : ℕ}

theorem active_point_bounds_tau {f0 : Fin I.m → ℝ} {L ε δ R τ : ℝ} (hτ : StartTau I f0 L R τ)
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv (chosenScheduleAt I f0 τ R) (costGrad I.totalCost) ε p r s) :
    ∀ i, 1 / dyadicScale R ^ 25 ≤ s.X i ∧ s.X i ≤ dyadicScale R ^ 10 := by
  apply scheduled_point_bounds_at hf0 hcurv hm h hτ p hs.valid hs.ipm.2.1
  intro Xs hXs
  rw [← hs.stage_eq] at hXs ⊢
  exact (hs.ipm.2.2.2.2.2.2 Xs hXs).trans hs.ipm.2.2.2.1

theorem active_flow_load_upper_tau {f0 : Fin I.m → ℝ} {L ε δ R τ : ℝ} (hτ : StartTau I f0 L R τ)
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv (chosenScheduleAt I f0 τ R) (costGrad I.totalCost) ε p r s)
    (j : Fin I.J) :
    I.P (I.flowOf s.X) j ≤ dyadicScale R ^ 12 := by
  let B := dyadicScale R
  have hB := h.mono (le_dyadicScale R)
  have hx := active_point_bounds_tau hτ hf0 hcurv hm h hs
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

theorem active_trimDepth_le_tau {f0 : Fin I.m → ℝ} {L ε δ R τ : ℝ} (hτ : StartTau I f0 L R τ)
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv (chosenScheduleAt I f0 τ R) (costGrad I.totalCost) ε p r s) :
    trimDepth s ≤ 75 * scaleBits R := by
  let B := dyadicScale R
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hx := active_point_bounds_tau hτ hf0 hcurv hm h hs
  have hratio (j : Fin I.J) : I.P (I.flowOf s.X) j / I.loadOf s.X j ≤ B ^ 37 := by
    have hz : 0 < I.loadOf s.X j := hs.ipm.2.1 (.inr (.inr j))
    rw [div_le_iff₀ hz]
    have hmul := mul_le_mul_of_nonneg_left (hx (.inr (.inr j))).1 (pow_nonneg hB0.le 37)
    have heq : B ^ 37 * (1 / B ^ 25) = B ^ 12 := by field_simp
    rw [heq] at hmul
    exact (active_flow_load_upper_tau hτ hf0 hcurv hm h hs j).trans hmul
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

theorem active_agreement_accuracy_tau {f0 : Fin I.m → ℝ} {L ε δ R τ : ℝ} (hτ : StartTau I f0 L R τ)
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    {p : Phase} {r : Nat} {s : IpmState I}
    (hs : ActiveInv (chosenScheduleAt I f0 τ R) (costGrad I.totalCost) ε p r s)
    {S : Nat} (hS : gridScale R ≤ S)
    {x : IpmIn Nat I.n I.m I.J C I.K} (hr : Rounded I s.X x S) :
    let B := dyadicScale R
    Agreement I s.X x S (fun _ => B ^ 12 / B ^ 52) (fun _ => B ^ 12) ∧
      Accuracy I s.X S (depth R) (fun _ => B ^ 12 / B ^ 52) (fun _ => B ^ 12) := by
  let B := dyadicScale R
  have hB := h.mono (le_dyadicScale R)
  have hx := active_point_bounds_tau hτ hf0 hcurv hm h hs
  have hX := hs.ipm.2.1
  have hz (j : Fin I.J) : 1 / B ^ 25 ≤ I.loadOf s.X j := (hx (.inr (.inr j))).1
  have hscale : B ^ 52 ≤ (S : ℝ) := by
    rw [← gridScale_cast R]
    exact_mod_cast hS
  have ha := agreement_finer hB.two_le hscale hX hB.coeff_le (fun e => (hx (.inl e)).2) hz hr
  have hnb := active_trimDepth_le_tau hτ hf0 hcurv hm h hs
  have hb (j : Fin I.J) : I.P (I.flowOf s.X) j ^ 2 * (I.groupSize j / I.loadOf s.X j) /
      2 ^ (75 * scaleBits R) ≤ I.loadOf s.X j := by
    have hp : (2:ℝ) ^ trimDepth s ≤ 2 ^ (75 * scaleBits R) := pow_le_pow_right₀ (by norm_num) hnb
    have hn : 0 ≤ I.P (I.flowOf s.X) j ^ 2 * (I.groupSize j / I.loadOf s.X j) := by
      have hzpos : 0 < I.loadOf s.X j := hX (.inr (.inr j))
      positivity
    exact (div_le_div_of_nonneg_left hn (by positivity) hp).trans (trimDepth_spec hX j)
  have hac := accuracy_of_bounds hB.two_le (gridScale_pos R) (gridScale_cast R) hX
    hB.edges_le hz (active_flow_load_upper_tau hτ hf0 hcurv hm h hs) hb
  exact ⟨ha, hac.finer hS (fun _ => by positivity)⟩

end TauTrim

end BlockFlow.Word
