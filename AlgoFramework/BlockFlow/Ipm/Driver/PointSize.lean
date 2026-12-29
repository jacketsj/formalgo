import BlockFlow.Ipm.Driver.StageSize
import BlockFlow.Ipm.Driver.TrimmedState

/-!
# L6/L5: sizes of active and trimmed IPM points

Paper §3, Lemma 3.3 and §6, "Precision". The barrier part of J
bounds both ratios of each positive coordinate to its center.
Together with the uniform scheduled center bounds, the invariant
gives polynomial upper and reciprocal bounds also on inexact
points, including the inflated invariant after trimming.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Start BlockFlow.Ipm.Loop BlockFlow.Gen.Curvature BlockFlow.Gen Finset

variable {I : BlockInstance}

/-- The barrier component controls each coordinate ratio and reciprocal
ratio in terms of the error budget. -/
-- Sketch: Each nonnegative barrier summand is ≤J. Since mult≥1,
-- j(t)=t+t⁻¹−2 is at most Γ for each ratio t.
theorem ratio_bounds_of_progress {L : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (st : I.Stage) (hτ : 0 < st.tau) {Xs X : I.Coord → ℝ}
    (hXs : I.Pos Xs) (hX : I.Pos X) {Γ : ℝ}
    (hJ : I.Jmeas (costGrad I.totalCost) st Xs X ≤ Γ) (i : I.Coord) :
    X i / Xs i ≤ Γ + 2 ∧ Xs i / X i ≤ Γ + 2 := by
  have hb := (MoveSize.barrierPart_le_J_curv hcurv st hτ hXs hX).trans hJ
  have hsum : I.mult i * Gen.Barrier.j (X i / Xs i) ≤ Γ := by
    apply le_trans _ hb
    unfold Progress.barrierPart
    exact single_le_sum (fun k _ => mul_nonneg (I.mult_pos k).le
      (Gen.Barrier.j_nonneg (div_pos (hX k) (hXs k)))) (mem_univ i)
  have ht : 0 < X i / Xs i := div_pos (hX i) (hXs i)
  have hj : Gen.Barrier.j (X i / Xs i) ≤ Γ := by
    have hh := mul_le_mul_of_nonneg_right (mult_ge_one I i) (Gen.Barrier.j_nonneg ht)
    exact (by simpa using hh : Gen.Barrier.j (X i / Xs i) ≤ _).trans hsum
  unfold Gen.Barrier.j at hj
  have hrecip : (X i / Xs i)⁻¹ = Xs i / X i := inv_div _ _
  rw [hrecip] at hj
  constructor <;> linarith [ht, div_pos (hXs i) (hX i)]

/-- At every legal scheduled stage, any positive point with J≤50m has
coordinate bounds B⁻²⁵≤X_i≤B¹⁰. -/
-- Sketch: J≤50m gives each ratio ≤50m+2≤B⁷. Center coordinates
-- lie in [B⁻¹⁸,B³] by StageSize and DataBounds.
theorem scheduled_point_bounds {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R) (p : Phase)
    (hp : (chosenSchedule I f0 L R).Valid p) {X : I.Coord → ℝ} (hX : I.Pos X)
    (hJ : ∀ Xs, Center.IsCenter I ((chosenSchedule I f0 L R).stage p) Xs →
      I.Jmeas (costGrad I.totalCost) ((chosenSchedule I f0 L R).stage p) Xs X ≤ 50 * I.m) :
    ∀ i, 1 / dyadicScale R ^ 25 ≤ X i ∧ X i ≤ dyadicScale R ^ 10 := by
  let B := dyadicScale R
  let a := chosenSchedule I f0 L R
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hok := scheduled_stageOK (a := a) hcurv hf0 rfl p
  obtain ⟨Xs, hXs, _⟩ := Center.exists_unique_center hok
  have hlo := chosen_center_lower hf0 hcurv hm h p hp hXs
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

/-- Every active state of the chosen schedule has the polynomial
coordinate bounds, independently of the particular successful refinements. -/
-- Sketch: Apply scheduled_point_bounds using the retained IpmInv.
theorem active_point_bounds {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s) :
    ∀ i, 1 / dyadicScale R ^ 25 ≤ s.X i ∧ s.X i ≤ dyadicScale R ^ 10 := by
  apply scheduled_point_bounds hf0 hcurv hm h p hs.valid hs.ipm.2.1
  intro Xs hXs
  rw [← hs.stage_eq] at hXs ⊢
  exact (hs.ipm.2.2.2.2.2.2 Xs hXs).trans hs.ipm.2.2.2.1

/-- Every successful trim at an active state obeys the same polynomial
bounds, now using the inflated progress invariant. -/
-- Sketch: The stage is unchanged; active_trim_invariant gives positivity
-- and the progress bound ≤50m on the trimmed state.
theorem trimmed_point_bounds {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s)
    {lam : Fin I.J → ℝ} (hlam : TrimOK s lam) :
    ∀ i, 1 / dyadicScale R ^ 25 ≤ (trimState s lam).X i ∧
      (trimState s lam).X i ≤ dyadicScale R ^ 10 := by
  have ht := active_trim_invariant hcurv hm hs hlam
  apply scheduled_point_bounds hf0 hcurv hm h p hs.valid ht.pos
  intro Xs hXs
  rw [← hs.stage_eq] at hXs ⊢
  exact (ht.progress Xs hXs).trans ht.gamma_le

end BlockFlow.Ipm.Driver
