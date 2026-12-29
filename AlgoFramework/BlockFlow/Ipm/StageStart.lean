import BlockFlow.Ipm.LoopState
import BlockFlow.Ipm.StageStep
import BlockFlow.Ipm.Start

/-!
# A3k: every stage starts inside the loop invariant at `Γ = 9m` (task A3k; part of C-A3)

Paper §6 "First stage" and "Changing stage", with our invariant (`IpmInv`: residual ≤ 2√(mΓ)).
The end-of-stage state satisfies `IpmInv` at `Γ ≤ ξ²` (ξ ≤ 1/100) against the old center `U`;
the new stage has center `V`. Linear cost (`costGrad = w`, the max-flow case; A3d's lemmas are
stated for a constant gradient). Per change, prices: kept (halve/drop c) or doubled (double τ).

Frozen (manager-written).
-/

namespace BlockFlow.Ipm.Loop

open BlockFlow BlockFlow.Ipm.Start

variable {I : BlockInstance}

private lemma AT_two (I : BlockInstance) (y : I.Row → ℝ) :
    I.AT (fun r => 2 * y r) = fun i => 2 * I.AT y i := by
  funext i
  rcases i with e | e | j <;> simp [BlockInstance.AT] <;> ring

private lemma AT_sub (I : BlockInstance) (y z : I.Row → ℝ) :
    I.AT (fun r => y r - z r) = fun i => I.AT y i - I.AT z i := by
  funext i
  rcases i with e | e | j <;> simp [BlockInstance.AT] <;> ring

private lemma gradPsi_halve (I : BlockInstance)
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (tau : ℝ) (c : I.Coord → ℝ) (X : I.Coord → ℝ) :
    I.gradPsi gC ⟨tau, fun i => c i / 2⟩ X
      = fun i => I.gradPsi gC ⟨tau, c⟩ X i - c i / 2 := by
  funext i
  rcases i with e | e | j <;> simp [BlockInstance.gradPsi] <;> ring

private lemma gradPsi_drop (I : BlockInstance)
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (tau : ℝ) (c : I.Coord → ℝ) (X : I.Coord → ℝ) :
    I.gradPsi gC ⟨tau, fun _ => 0⟩ X
      = fun i => I.gradPsi gC ⟨tau, c⟩ X i - c i := by
  funext i
  rcases i with e | e | j <;> simp [BlockInstance.gradPsi] <;> ring

private lemma gradPsi_double (I : BlockInstance)
    (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage) (hc : ∀ i, st.c i = 0)
    (X : I.Coord → ℝ) :
    I.gradPsi gC ⟨2 * st.tau, fun _ => 0⟩ X
      = fun i => 2 * I.gradPsi gC st X i + I.mult i / X i := by
  funext i
  rcases i with e | e | j <;> simp [BlockInstance.gradPsi, BlockInstance.mult, hc] <;> ring

private lemma start_G_le (I : BlockInstance) {L : ℝ}
    (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    {f0 : Fin I.m → ℝ} (hf0 : I.StrictlyFeasible f0) :
    I.Gval (startStage I f0 L) (liftStart I f0) ≤ 1 / 10 + I.nu := by
  have hX0pos := liftStart_pos hf0
  set z0 : Fin I.J → ℝ := I.load f0
  have hzpos : ∀ j, 0 < z0 j := fun j => hX0pos (.inr (.inr j))
  have hCnonneg : 0 ≤ I.totalCost z0 := hcurv.2.2.1 z0 hzpos
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hcurv.1
  unfold BlockInstance.Gval
  have hloadEq : I.loadOf (liftStart I f0) = z0 := rfl
  rw [hloadEq]
  have htauC : (startStage I f0 L).tau * I.totalCost z0 ≤ 1 / 10 := by
    show (1 / (10 * L * (1 + I.totalCost z0))) * I.totalCost z0 ≤ 1 / 10
    have hden : 0 < 10 * L * (1 + I.totalCost z0) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    have hmul : 0 ≤ (L - 1) * I.totalCost z0 :=
      mul_nonneg (by linarith [hcurv.1]) hCnonneg
    nlinarith [hcurv.1, hCnonneg, hmul]
  have hlin : ∑ i, (startStage I f0 L).c i * liftStart I f0 i ≤ I.nu := by
    have heq : ∑ i, (startStage I f0 L).c i * liftStart I f0 i = I.nu := by
      have hterm : ∀ i, (startStage I f0 L).c i * liftStart I f0 i = I.mult i := by
        intro i
        unfold startStage
        simp only
        have hposi : liftStart I f0 i ≠ 0 := ne_of_gt (hX0pos i)
        field_simp [hposi]
      rw [Finset.sum_congr rfl (fun i _ => hterm i), I.sum_mult]
    linarith
  linarith

-- Sketch: J ≤ ν + 1 ≤ 9m (`start_J`), residual ≤ 1/2 ≤ 2√(m·9m) (`start_residual`, y = 0),
-- G(X⁰) = τ₀C(z⁰) + Σ c⁰X⁰ ≤ 1/10 + ν ≤ 200m/ε (as in `center_G_le_start`'s proof).
theorem start_inv {L : ℝ} (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    {f0 : Fin I.m → ℝ} (hf0 : I.StrictlyFeasible f0) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hm : 1 ≤ (I.m : ℝ)) (hnu : I.nu = 3 * I.m)
    (hok : Center.StageOK I (startStage I f0 L) (Gen.Curvature.costGrad I.totalCost)) :
    IpmInv I (Gen.Curvature.costGrad I.totalCost) ε
      ⟨liftStart I f0, fun _ => 0, startStage I f0 L, 9 * I.m⟩ := by
  have hpos : I.Pos (liftStart I f0) := liftStart_pos hf0
  have hres := (start_residual hcurv hf0).2
  have hG := start_G_le I hcurv hf0
  have hm0 : 0 < (I.m : ℝ) := by linarith
  have hsqrt : Real.sqrt ((I.m : ℝ) * (9 * I.m)) = 3 * I.m := by
    rw [show (I.m : ℝ) * (9 * I.m) = (3 * I.m) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hm_div : (I.m : ℝ) ≤ I.m / ε := by
    rw [le_div_iff₀ hε0]
    nlinarith [hm, hε1]
  refine ⟨hok, hpos, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [hsqrt]
    linarith
  · change I.Gval (startStage I f0 L) (liftStart I f0) ≤ 200 * I.m / ε
    have h1 : 1 / 10 + I.nu ≤ 200 * I.m := by rw [hnu]; nlinarith
    have h2 : 200 * I.m ≤ 200 * I.m / ε := by
      rw [le_div_iff₀ hε0]
      nlinarith [hm, hε1]
    linarith [hG, h1, h2]
  · intro Xs hXs
    have hJ := start_J hcurv hf0 hok hXs
    have hnu' : I.nu = 3 * I.m := hnu
    linarith

-- Sketch: J: `stage_transfer` (J(U,X) ≤ s.Γ ≤ ξ²) + `jump_halve_c`: ≤ (1+8ξ)(2ν+1) + 16ξν ≤ 9m.
-- Residual: the new residual is the old one minus c/2 coordinatewise, so wres' ≤ wres + Σ c X/2;
-- J ≤ ξ² gives |X_i/U_i − 1| ≤ 2ξ (mult ≥ 1, j(t) = (t−1)²/t), so Σ c X ≤ (1+2ξ) cᵀU ≤
-- (1+2ξ) G(U) ≤ (1+2ξ)(2ν+1): wres' ≤ 2ξ√m + (1+2ξ)(3m + 1/2) ≤ 6m = 2√(m·9m). G decreases.
theorem halve_inv {ε ξ : ℝ} (w : Fin I.J → ℝ)
    (hlin : ∀ z, Gen.Curvature.costGrad I.totalCost z = w) (hm : 1 ≤ (I.m : ℝ))
    (hnu : I.nu = 3 * I.m) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 100)
    (s : IpmState I) (hinv : IpmInv I (Gen.Curvature.costGrad I.totalCost) ε s)
    (hΓ : s.Γ ≤ ξ ^ 2) (hc : ∀ i, 0 ≤ s.st.c i)
    {U : I.Coord → ℝ} {yU : I.Row → ℝ} (hU : Center.IsCenter I s.st U)
    (hyU : ∀ i, I.residual (Gen.Curvature.costGrad I.totalCost) s.st U yU i = 0)
    (hGU : I.Gval s.st U ≤ 2 * I.nu + 1)
    (hok' : Center.StageOK I ⟨s.st.tau, fun i => s.st.c i / 2⟩ (Gen.Curvature.costGrad I.totalCost))
    (hV : ∀ V, Center.IsCenter I ⟨s.st.tau, fun i => s.st.c i / 2⟩ V →
      (∃ yV : I.Row → ℝ, ∀ i,
        I.residual (Gen.Curvature.costGrad I.totalCost) ⟨s.st.tau, fun i => s.st.c i / 2⟩ V yV i = 0) ∧
      ∑ i, s.st.c i * V i ≤ 2 * I.nu + 1) :
    IpmInv I (Gen.Curvature.costGrad I.totalCost) ε
      ⟨s.X, s.y, ⟨s.st.tau, fun i => s.st.c i / 2⟩, 9 * I.m⟩ := by
  set gC : (Fin I.J → ℝ) → Fin I.J → ℝ := Gen.Curvature.costGrad I.totalCost with hgCdef
  set st' : I.Stage := ⟨s.st.tau, fun i => s.st.c i / 2⟩ with hst'def
  have hfun : gC = fun _ => w := by
    funext z
    exact hlin z
  rcases hinv with ⟨hok, hXpos, hΓpos, hΓ50, hwres, hGbound, hJbound⟩
  have hm0 : 0 < (I.m : ℝ) := by linarith
  have hUpos : I.Pos U := hU.2.1
  have hUslice : I.OnSlice U := hU.1
  have hJξ : I.Jmeas (fun _ => w) s.st U s.X ≤ ξ ^ 2 := by
    have h := le_trans (hJbound U hU) hΓ
    rwa [hfun] at h
  have hclose := Transfer.ratio_close w s.st hUpos hXpos hξ0 (by linarith) hJξ
  have hXle : ∀ i, s.X i ≤ (1 + 2 * ξ) * U i := by
    intro i
    have h := (abs_le.mp (hclose i)).2
    have hUposi := hUpos i
    have hdiv : s.X i / U i ≤ 1 + 2 * ξ := by linarith
    calc
      s.X i = (s.X i / U i) * U i := by field_simp [ne_of_gt hUposi]
      _ ≤ (1 + 2 * ξ) * U i := mul_le_mul_of_nonneg_right hdiv (le_of_lt hUposi)
  have hcU : ∑ i, s.st.c i * U i ≤ I.Gval s.st U := by
    unfold BlockInstance.Gval
    have hCnn : 0 ≤ I.totalCost (I.loadOf U) := by
      unfold BlockInstance.totalCost
      apply Finset.sum_nonneg
      intro B _
      exact I.cost_nonneg B (I.loadOf U) (fun j => (hUpos (.inr (.inr j))).le)
    have htauC : 0 ≤ s.st.tau * I.totalCost (I.loadOf U) :=
      mul_nonneg hok.tau_pos.le hCnn
    linarith
  have hξ_nonneg : 0 ≤ 1 + 2 * ξ := by linarith
  have hcX : ∑ i, s.st.c i * s.X i ≤ (1 + 2 * ξ) * (2 * I.nu + 1) := by
    have h1 : ∑ i, s.st.c i * s.X i ≤
        ∑ i, (1 + 2 * ξ) * (s.st.c i * U i) := by
      apply Finset.sum_le_sum
      intro i _
      have h := mul_le_mul_of_nonneg_left (hXle i) (hc i)
      calc
        s.st.c i * s.X i ≤ s.st.c i * ((1 + 2 * ξ) * U i) := h
        _ = (1 + 2 * ξ) * (s.st.c i * U i) := by ring
    have h2 : ∑ i, (1 + 2 * ξ) * (s.st.c i * U i) =
        (1 + 2 * ξ) * ∑ i, s.st.c i * U i := by rw [Finset.mul_sum]
    have h3 : ∑ i, s.st.c i * U i ≤ 2 * I.nu + 1 := le_trans hcU hGU
    have h4 : (1 + 2 * ξ) * ∑ i, s.st.c i * U i ≤ (1 + 2 * ξ) * (2 * I.nu + 1) :=
      mul_le_mul_of_nonneg_left h3 hξ_nonneg
    linarith
  have hwres_old : I.weightedResidual gC s.st s.X s.y ≤ 2 * ξ * (I.m : ℝ) := by
    have hsqrt_le : Real.sqrt ((I.m : ℝ) * s.Γ) ≤ ξ * (I.m : ℝ) := by
      have h1 : Real.sqrt ((I.m : ℝ) * s.Γ) ≤ Real.sqrt ((I.m : ℝ) * ξ ^ 2) := by
        apply Real.sqrt_le_sqrt
        exact mul_le_mul_of_nonneg_left hΓ (le_of_lt hm0)
      have h2 : Real.sqrt ((I.m : ℝ) * ξ ^ 2) = ξ * Real.sqrt (I.m : ℝ) := by
        rw [show (I.m : ℝ) * ξ ^ 2 = ξ ^ 2 * I.m by ring,
          Real.sqrt_mul (sq_nonneg ξ), Real.sqrt_sq hξ0]
      have h3 : Real.sqrt (I.m : ℝ) ≤ I.m := by
        have hsq : (I.m : ℝ) ≤ (I.m : ℝ) ^ 2 := by nlinarith [hm]
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (le_of_lt hm0)] at this
      have hξnonneg : 0 ≤ ξ := hξ0
      calc
        Real.sqrt ((I.m : ℝ) * s.Γ) ≤ Real.sqrt ((I.m : ℝ) * ξ ^ 2) := h1
        _ = ξ * Real.sqrt (I.m : ℝ) := h2
        _ ≤ ξ * I.m := mul_le_mul_of_nonneg_left h3 hξnonneg
    have h := le_trans hwres (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0:ℝ) ≤ 2))
    linarith
  have hsqrt9 : Real.sqrt ((I.m : ℝ) * (9 * I.m)) = 3 * I.m := by
    rw [show (I.m : ℝ) * (9 * I.m) = (3 * I.m) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hres_halve : ∀ i, I.residual gC st' s.X s.y i =
      I.residual gC s.st s.X s.y i - s.st.c i / 2 := by
    intro i
    unfold BlockInstance.residual
    have hg := congrFun (gradPsi_halve I gC s.st.tau s.st.c s.X) i
    rw [hg]
    ring
  have hwres_new : I.weightedResidual gC st' s.X s.y ≤
      I.weightedResidual gC s.st s.X s.y + ∑ i, s.st.c i * s.X i / 2 := by
    unfold BlockInstance.weightedResidual
    calc
      ∑ i, |s.X i * I.residual gC st' s.X s.y i|
          = ∑ i, |s.X i * (I.residual gC s.st s.X s.y i - s.st.c i / 2)| := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hres_halve i]
      _ ≤ ∑ i, (|s.X i * I.residual gC s.st s.X s.y i| +
            |s.X i * (s.st.c i / 2)|) := by
            apply Finset.sum_le_sum
            intro i _
            rw [show s.X i * (I.residual gC s.st s.X s.y i - s.st.c i / 2) =
              s.X i * I.residual gC s.st s.X s.y i - s.X i * (s.st.c i / 2) by ring]
            exact abs_sub _ _
      _ = ∑ i, |s.X i * I.residual gC s.st s.X s.y i| +
            ∑ i, s.st.c i * s.X i / 2 := by
            rw [Finset.sum_add_distrib]
            congr 1
            apply Finset.sum_congr rfl
            intro i _
            rw [show s.X i * (s.st.c i / 2) = s.X i * s.st.c i / 2 by ring]
            rw [abs_of_nonneg]
            · ring
            · exact div_nonneg (mul_nonneg (hXpos i).le (hc i)) (by norm_num)
  have hsum_cX : ∑ i, s.st.c i * s.X i / 2 = (∑ i, s.st.c i * s.X i) / 2 := by
    rw [← Finset.sum_div]
  have hcomb : 2 * ξ * (I.m : ℝ) + (1 + 2 * ξ) * (2 * I.nu + 1) / 2 ≤ 6 * I.m := by
    rw [hnu]
    have hξm : ξ * (I.m : ℝ) ≤ (1 / 100) * I.m :=
      mul_le_mul_of_nonneg_right hξ (le_of_lt hm0)
    nlinarith [hm, hξm, hξ]
  have hwdiff : ∑ i, s.st.c i * s.X i / 2 ≤ (1 + 2 * ξ) * (2 * I.nu + 1) / 2 := by
    rw [hsum_cX]
    exact div_le_div_of_nonneg_right hcX (by norm_num)
  have hwres_new_le : I.weightedResidual gC st' s.X s.y ≤ 2 * Real.sqrt (I.m * (9 * I.m)) := by
    rw [hsqrt9]
    linarith
  have hGnew : I.Gval st' s.X ≤ I.Gval s.st s.X := by
    have hsum_le : ∑ i, (s.st.c i / 2) * s.X i ≤ ∑ i, s.st.c i * s.X i := by
      apply Finset.sum_le_sum
      intro i _
      have hci := hc i
      have hXi := hXpos i
      nlinarith
    unfold BlockInstance.Gval
    linarith
  have hJold : I.Jmeas gC s.st U s.X ≤ s.Γ := hJbound U hU
  have hyUw : ∀ i, I.residual (fun _ => w) s.st U yU i = 0 := by
    intro i
    have h := hyU i
    rwa [hfun] at h
  have hξ20 : ξ ≤ 1 / 20 := by linarith
  refine ⟨hok', hXpos, by linarith, by linarith, hwres_new_le, le_trans hGnew hGbound, ?_⟩
  intro V hVc
  rw [hfun]
  obtain ⟨yV, hyV⟩ := (hV V hVc).1
  have hcV := (hV V hVc).2
  have hVpos : I.Pos V := hVc.2.1
  have hVslice : I.OnSlice V := hVc.1
  have hyVw : ∀ i, I.residual (fun _ => w) st' V yV i = 0 := by
    intro i
    have h := hyV i
    rwa [hfun] at h
  have htrans := stage_transfer w s.st st' hUpos hVpos hXpos hξ0 hξ20 hJξ
  have hjump := jump_halve_c w s.st hc hUslice hUpos hVslice hVpos hyUw hyVw hcV
  have hcoef : 0 ≤ 1 + 8 * ξ := by linarith
  have hstep : (1 + 8 * ξ) * I.Jmeas (fun _ => w) st' V U +
      16 * ξ * I.nu ≤ 9 * I.m := by
    have h1 : (1 + 8 * ξ) * I.Jmeas (fun _ => w) st' V U ≤ (1 + 8 * ξ) * (2 * I.nu + 1) :=
      mul_le_mul_of_nonneg_left hjump hcoef
    have hbound : (1 + 8 * ξ) * (2 * I.nu + 1) + 16 * ξ * I.nu ≤ 9 * I.m := by
      rw [hnu]
      have hξm : ξ * (I.m : ℝ) ≤ (1 / 100) * I.m :=
        mul_le_mul_of_nonneg_right hξ (le_of_lt hm0)
      nlinarith [hm, hξm, hξ]
    linarith
  linarith

-- Sketch: as `halve_inv` with `jump_drop_c` (J ≤ (1+8ξ)(2ν+1) + 16ξν ≤ 9m) and the drop condition
-- cᵀU ≤ 1 (paper: drop c once cᵀX ≤ 1 on the feasible set): wres' ≤ wres + (1+2ξ) ≤ 6m.
theorem drop_inv {ε ξ : ℝ} (w : Fin I.J → ℝ)
    (hlin : ∀ z, Gen.Curvature.costGrad I.totalCost z = w) (hm : 1 ≤ (I.m : ℝ))
    (hnu : I.nu = 3 * I.m) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 100)
    (s : IpmState I) (hinv : IpmInv I (Gen.Curvature.costGrad I.totalCost) ε s)
    (hΓ : s.Γ ≤ ξ ^ 2) (hc : ∀ i, 0 ≤ s.st.c i)
    {U : I.Coord → ℝ} {yU : I.Row → ℝ} (hU : Center.IsCenter I s.st U)
    (hyU : ∀ i, I.residual (Gen.Curvature.costGrad I.totalCost) s.st U yU i = 0)
    (hcU : ∑ i, s.st.c i * U i ≤ 1)
    (hok' : Center.StageOK I ⟨s.st.tau, fun _ => 0⟩ (Gen.Curvature.costGrad I.totalCost))
    (hV : ∀ V, Center.IsCenter I ⟨s.st.tau, fun _ => 0⟩ V →
      (∃ yV : I.Row → ℝ, ∀ i,
        I.residual (Gen.Curvature.costGrad I.totalCost) ⟨s.st.tau, fun _ => 0⟩ V yV i = 0) ∧
      ∑ i, s.st.c i * V i ≤ 2 * I.nu + 1) :
    IpmInv I (Gen.Curvature.costGrad I.totalCost) ε
      ⟨s.X, s.y, ⟨s.st.tau, fun _ => 0⟩, 9 * I.m⟩ := by
  set gC : (Fin I.J → ℝ) → Fin I.J → ℝ := Gen.Curvature.costGrad I.totalCost with hgCdef
  set st' : I.Stage := ⟨s.st.tau, fun _ => 0⟩ with hst'def
  have hfun : gC = fun _ => w := by
    funext z
    exact hlin z
  rcases hinv with ⟨hok, hXpos, hΓpos, hΓ50, hwres, hGbound, hJbound⟩
  have hm0 : 0 < (I.m : ℝ) := by linarith
  have hUpos : I.Pos U := hU.2.1
  have hUslice : I.OnSlice U := hU.1
  have hJξ : I.Jmeas (fun _ => w) s.st U s.X ≤ ξ ^ 2 := by
    have h := le_trans (hJbound U hU) hΓ
    rwa [hfun] at h
  have hclose := Transfer.ratio_close w s.st hUpos hXpos hξ0 (by linarith) hJξ
  have hXle : ∀ i, s.X i ≤ (1 + 2 * ξ) * U i := by
    intro i
    have h := (abs_le.mp (hclose i)).2
    have hUposi := hUpos i
    have hdiv : s.X i / U i ≤ 1 + 2 * ξ := by linarith
    calc
      s.X i = (s.X i / U i) * U i := by field_simp [ne_of_gt hUposi]
      _ ≤ (1 + 2 * ξ) * U i := mul_le_mul_of_nonneg_right hdiv (le_of_lt hUposi)
  have hξ_nonneg : 0 ≤ 1 + 2 * ξ := by linarith
  have hcX : ∑ i, s.st.c i * s.X i ≤ (1 + 2 * ξ) * 1 := by
    have h1 : ∑ i, s.st.c i * s.X i ≤
        ∑ i, (1 + 2 * ξ) * (s.st.c i * U i) := by
      apply Finset.sum_le_sum
      intro i _
      have h := mul_le_mul_of_nonneg_left (hXle i) (hc i)
      calc
        s.st.c i * s.X i ≤ s.st.c i * ((1 + 2 * ξ) * U i) := h
        _ = (1 + 2 * ξ) * (s.st.c i * U i) := by ring
    have h2 : ∑ i, (1 + 2 * ξ) * (s.st.c i * U i) =
        (1 + 2 * ξ) * ∑ i, s.st.c i * U i := by rw [Finset.mul_sum]
    have h4 : (1 + 2 * ξ) * ∑ i, s.st.c i * U i ≤ (1 + 2 * ξ) * 1 :=
      mul_le_mul_of_nonneg_left hcU hξ_nonneg
    linarith
  have hwres_old : I.weightedResidual gC s.st s.X s.y ≤ 2 * ξ * (I.m : ℝ) := by
    have hsqrt_le : Real.sqrt ((I.m : ℝ) * s.Γ) ≤ ξ * (I.m : ℝ) := by
      have h1 : Real.sqrt ((I.m : ℝ) * s.Γ) ≤ Real.sqrt ((I.m : ℝ) * ξ ^ 2) := by
        apply Real.sqrt_le_sqrt
        exact mul_le_mul_of_nonneg_left hΓ (le_of_lt hm0)
      have h2 : Real.sqrt ((I.m : ℝ) * ξ ^ 2) = ξ * Real.sqrt (I.m : ℝ) := by
        rw [show (I.m : ℝ) * ξ ^ 2 = ξ ^ 2 * I.m by ring,
          Real.sqrt_mul (sq_nonneg ξ), Real.sqrt_sq hξ0]
      have h3 : Real.sqrt (I.m : ℝ) ≤ I.m := by
        have hsq : (I.m : ℝ) ≤ (I.m : ℝ) ^ 2 := by nlinarith [hm]
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (le_of_lt hm0)] at this
      calc
        Real.sqrt ((I.m : ℝ) * s.Γ) ≤ Real.sqrt ((I.m : ℝ) * ξ ^ 2) := h1
        _ = ξ * Real.sqrt (I.m : ℝ) := h2
        _ ≤ ξ * I.m := mul_le_mul_of_nonneg_left h3 hξ0
    have h := le_trans hwres (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0:ℝ) ≤ 2))
    linarith
  have hsqrt9 : Real.sqrt ((I.m : ℝ) * (9 * I.m)) = 3 * I.m := by
    rw [show (I.m : ℝ) * (9 * I.m) = (3 * I.m) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hres_drop : ∀ i, I.residual gC st' s.X s.y i =
      I.residual gC s.st s.X s.y i - s.st.c i := by
    intro i
    unfold BlockInstance.residual
    have hg := congrFun (gradPsi_drop I gC s.st.tau s.st.c s.X) i
    rw [hg]
    ring
  have hwres_new : I.weightedResidual gC st' s.X s.y ≤
      I.weightedResidual gC s.st s.X s.y + ∑ i, s.st.c i * s.X i := by
    unfold BlockInstance.weightedResidual
    calc
      ∑ i, |s.X i * I.residual gC st' s.X s.y i|
          = ∑ i, |s.X i * (I.residual gC s.st s.X s.y i - s.st.c i)| := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hres_drop i]
      _ ≤ ∑ i, (|s.X i * I.residual gC s.st s.X s.y i| + |s.X i * s.st.c i|) := by
            apply Finset.sum_le_sum
            intro i _
            rw [show s.X i * (I.residual gC s.st s.X s.y i - s.st.c i) =
              s.X i * I.residual gC s.st s.X s.y i - s.X i * s.st.c i by ring]
            exact abs_sub _ _
      _ = ∑ i, |s.X i * I.residual gC s.st s.X s.y i| +
            ∑ i, s.st.c i * s.X i := by
            rw [Finset.sum_add_distrib]
            congr 1
            apply Finset.sum_congr rfl
            intro i _
            rw [abs_of_nonneg (mul_nonneg (hXpos i).le (hc i))]
            ring
  have hwres_new_le : I.weightedResidual gC st' s.X s.y ≤ 2 * Real.sqrt (I.m * (9 * I.m)) := by
    rw [hsqrt9]
    have hcomb : 2 * ξ * (I.m : ℝ) + (1 + 2 * ξ) * 1 ≤ 6 * I.m := by
      have hξm : ξ * (I.m : ℝ) ≤ (1 / 100) * I.m :=
        mul_le_mul_of_nonneg_right hξ (le_of_lt hm0)
      nlinarith [hm, hξm, hξ]
    linarith
  have hGnew : I.Gval st' s.X ≤ I.Gval s.st s.X := by
    have hsum_nn : 0 ≤ ∑ i, s.st.c i * s.X i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (le_of_lt (hXpos i))
    change s.st.tau * I.totalCost (I.loadOf s.X) + ∑ i, (0 : ℝ) * s.X i ≤
      s.st.tau * I.totalCost (I.loadOf s.X) + ∑ i, s.st.c i * s.X i
    simp only [zero_mul, Finset.sum_const_zero]
    linarith
  have hyUw : ∀ i, I.residual (fun _ => w) s.st U yU i = 0 := by
    intro i
    have h := hyU i
    rwa [hfun] at h
  have hξ20 : ξ ≤ 1 / 20 := by linarith
  refine ⟨hok', hXpos, by linarith, by linarith, hwres_new_le, le_trans hGnew hGbound, ?_⟩
  intro V hVc
  rw [hfun]
  obtain ⟨yV, hyV⟩ := (hV V hVc).1
  have hcV := (hV V hVc).2
  have hVpos : I.Pos V := hVc.2.1
  have hVslice : I.OnSlice V := hVc.1
  have hyVw : ∀ i, I.residual (fun _ => w) st' V yV i = 0 := by
    intro i
    have h := hyV i
    rwa [hfun] at h
  have htrans := stage_transfer w s.st st' hUpos hVpos hXpos hξ0 hξ20 hJξ
  have hjump := jump_drop_c w s.st hc hUslice hUpos hVslice hVpos hyUw hyVw hcV
  have hcoef : 0 ≤ 1 + 8 * ξ := by linarith
  have hstep : (1 + 8 * ξ) * I.Jmeas (fun _ => w) st' V U +
      16 * ξ * I.nu ≤ 9 * I.m := by
    have h1 : (1 + 8 * ξ) * I.Jmeas (fun _ => w) st' V U ≤ (1 + 8 * ξ) * (2 * I.nu + 1) :=
      mul_le_mul_of_nonneg_left hjump hcoef
    have hbound : (1 + 8 * ξ) * (2 * I.nu + 1) + 16 * ξ * I.nu ≤ 9 * I.m := by
      rw [hnu]
      have hξm : ξ * (I.m : ℝ) ≤ (1 / 100) * I.m :=
        mul_le_mul_of_nonneg_right hξ (le_of_lt hm0)
      nlinarith [hm, hξm, hξ]
    linarith
  linarith

-- Sketch: J: `stage_transfer` + `jump_double_tau` (≤ ν): ≤ (1+8ξ)ν + 16ξν ≤ 9m. Residual with
-- prices 2y: gradPsi' = 2τ w − k/X (c = 0), so residual' = 2·residual + k/X and
-- wres' ≤ 2 wres + ν ≤ 4ξ√m + 3m ≤ 6m. G' = 2τC(z) = 2G ≤ 80m/ε (hG40, from A3c's extra conjunct).
theorem double_inv {ε ξ : ℝ} (w : Fin I.J → ℝ)
    (hlin : ∀ z, Gen.Curvature.costGrad I.totalCost z = w) (hε0 : 0 < ε) (hm : 1 ≤ (I.m : ℝ))
    (hnu : I.nu = 3 * I.m) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 100)
    (s : IpmState I) (hinv : IpmInv I (Gen.Curvature.costGrad I.totalCost) ε s)
    (hΓ : s.Γ ≤ ξ ^ 2) (hc : ∀ i, s.st.c i = 0) (hG40 : I.Gval s.st s.X ≤ 40 * I.m / ε)
    {U : I.Coord → ℝ} {yU : I.Row → ℝ} (hU : Center.IsCenter I s.st U)
    (hyU : ∀ i, I.residual (Gen.Curvature.costGrad I.totalCost) s.st U yU i = 0)
    (hok' : Center.StageOK I ⟨2 * s.st.tau, fun _ => 0⟩ (Gen.Curvature.costGrad I.totalCost))
    (hV : ∀ V, Center.IsCenter I ⟨2 * s.st.tau, fun _ => 0⟩ V → ∃ yV : I.Row → ℝ, ∀ i,
      I.residual (Gen.Curvature.costGrad I.totalCost) ⟨2 * s.st.tau, fun _ => 0⟩ V yV i = 0) :
    IpmInv I (Gen.Curvature.costGrad I.totalCost) ε
      ⟨s.X, fun r => 2 * s.y r, ⟨2 * s.st.tau, fun _ => 0⟩, 9 * I.m⟩ := by
  set gC : (Fin I.J → ℝ) → Fin I.J → ℝ := Gen.Curvature.costGrad I.totalCost with hgCdef
  set st' : I.Stage := ⟨2 * s.st.tau, fun _ => 0⟩ with hst'def
  have hfun : gC = fun _ => w := by
    funext z
    exact hlin z
  rcases hinv with ⟨hok, hXpos, hΓpos, hΓ50, hwres, hGbound, hJbound⟩
  have hm0 : 0 < (I.m : ℝ) := by linarith
  have hUpos : I.Pos U := hU.2.1
  have hUslice : I.OnSlice U := hU.1
  have hJξ : I.Jmeas (fun _ => w) s.st U s.X ≤ ξ ^ 2 := by
    have h := le_trans (hJbound U hU) hΓ
    rwa [hfun] at h
  have hwres_old : I.weightedResidual gC s.st s.X s.y ≤ 2 * ξ * (I.m : ℝ) := by
    have hsqrt_le : Real.sqrt ((I.m : ℝ) * s.Γ) ≤ ξ * (I.m : ℝ) := by
      have h1 : Real.sqrt ((I.m : ℝ) * s.Γ) ≤ Real.sqrt ((I.m : ℝ) * ξ ^ 2) := by
        apply Real.sqrt_le_sqrt
        exact mul_le_mul_of_nonneg_left hΓ (le_of_lt hm0)
      have h2 : Real.sqrt ((I.m : ℝ) * ξ ^ 2) = ξ * Real.sqrt (I.m : ℝ) := by
        rw [show (I.m : ℝ) * ξ ^ 2 = ξ ^ 2 * I.m by ring,
          Real.sqrt_mul (sq_nonneg ξ), Real.sqrt_sq hξ0]
      have h3 : Real.sqrt (I.m : ℝ) ≤ I.m := by
        have hsq : (I.m : ℝ) ≤ (I.m : ℝ) ^ 2 := by nlinarith [hm]
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (le_of_lt hm0)] at this
      calc
        Real.sqrt ((I.m : ℝ) * s.Γ) ≤ Real.sqrt ((I.m : ℝ) * ξ ^ 2) := h1
        _ = ξ * Real.sqrt (I.m : ℝ) := h2
        _ ≤ ξ * I.m := mul_le_mul_of_nonneg_left h3 hξ0
    have h := le_trans hwres (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0:ℝ) ≤ 2))
    linarith
  have hsqrt9 : Real.sqrt ((I.m : ℝ) * (9 * I.m)) = 3 * I.m := by
    rw [show (I.m : ℝ) * (9 * I.m) = (3 * I.m) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hres_double : ∀ i, I.residual gC st' s.X (fun r => 2 * s.y r) i =
      2 * I.residual gC s.st s.X s.y i + I.mult i / s.X i := by
    intro i
    unfold BlockInstance.residual
    have hg := congrFun (gradPsi_double I gC s.st hc s.X) i
    have hat := congrFun (AT_two I s.y) i
    rw [hg, hat]
    ring
  have hwres_new : I.weightedResidual gC st' s.X (fun r => 2 * s.y r) ≤
      2 * I.weightedResidual gC s.st s.X s.y + I.nu := by
    unfold BlockInstance.weightedResidual
    calc
      ∑ i, |s.X i * I.residual gC st' s.X (fun r => 2 * s.y r) i|
          = ∑ i, |s.X i * (2 * I.residual gC s.st s.X s.y i + I.mult i / s.X i)| := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hres_double i]
      _ ≤ ∑ i, (|s.X i * (2 * I.residual gC s.st s.X s.y i)| +
            |s.X i * (I.mult i / s.X i)|) := by
            apply Finset.sum_le_sum
            intro i _
            rw [show s.X i * (2 * I.residual gC s.st s.X s.y i + I.mult i / s.X i) =
              s.X i * (2 * I.residual gC s.st s.X s.y i) +
                s.X i * (I.mult i / s.X i) by ring]
            exact abs_add_le _ _
      _ = ∑ i, (2 * |s.X i * I.residual gC s.st s.X s.y i| + I.mult i) := by
            apply Finset.sum_congr rfl
            intro i _
            have hXi_ne : s.X i ≠ 0 := ne_of_gt (hXpos i)
            have h1 : |s.X i * (2 * I.residual gC s.st s.X s.y i)| =
                2 * |s.X i * I.residual gC s.st s.X s.y i| := by
              rw [show s.X i * (2 * I.residual gC s.st s.X s.y i) =
                2 * (s.X i * I.residual gC s.st s.X s.y i) by ring]
              rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), mul_comm]
            have h2 : |s.X i * (I.mult i / s.X i)| = I.mult i := by
              rw [show s.X i * (I.mult i / s.X i) = I.mult i by field_simp]
              exact abs_of_pos (I.mult_pos i)
            rw [h1, h2]
      _ = 2 * ∑ i, |s.X i * I.residual gC s.st s.X s.y i| + I.nu := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, I.sum_mult]
  have hwres_new_le : I.weightedResidual gC st' s.X (fun r => 2 * s.y r) ≤
      2 * Real.sqrt (I.m * (9 * I.m)) := by
    rw [hsqrt9]
    have hcomb : 2 * (2 * ξ * (I.m : ℝ)) + I.nu ≤ 6 * I.m := by
      rw [hnu]
      have hξm : ξ * (I.m : ℝ) ≤ (1 / 100) * I.m :=
        mul_le_mul_of_nonneg_right hξ (le_of_lt hm0)
      nlinarith [hm, hξm, hξ]
    linarith
  have hG2 : I.Gval st' s.X = 2 * I.Gval s.st s.X := by
    unfold BlockInstance.Gval
    have hsum0 : ∑ i, s.st.c i * s.X i = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hc i, zero_mul]
    have hsum0' : ∑ i, (0 : ℝ) * s.X i = 0 := by simp
    rw [hsum0, hsum0']
    ring
  have hGnew_le : I.Gval st' s.X ≤ 200 * I.m / ε := by
    rw [hG2]
    have h2G : 2 * I.Gval s.st s.X ≤ 80 * I.m / ε := by
      calc
        2 * I.Gval s.st s.X ≤ 2 * (40 * I.m / ε) := by linarith [hG40]
        _ = 80 * I.m / ε := by ring
    have h80 : 80 * I.m / ε ≤ 200 * I.m / ε := by
      apply div_le_div_of_nonneg_right
      · nlinarith [hm]
      · exact le_of_lt hε0
    linarith
  have hyUw : ∀ i, I.residual (fun _ => w) s.st U yU i = 0 := by
    intro i
    have h := hyU i
    rwa [hfun] at h
  have hξ20 : ξ ≤ 1 / 20 := by linarith
  refine ⟨hok', hXpos, by linarith, by linarith, hwres_new_le, hGnew_le, ?_⟩
  intro V hVc
  rw [hfun]
  obtain ⟨yV, hyV⟩ := hV V hVc
  have hVpos : I.Pos V := hVc.2.1
  have hVslice : I.OnSlice V := hVc.1
  have hyVw : ∀ i, I.residual (fun _ => w) st' V yV i = 0 := by
    intro i
    have h := hyV i
    rwa [hfun] at h
  have htrans := stage_transfer w s.st st' hUpos hVpos hXpos hξ0 hξ20 hJξ
  have hjump' : I.Jmeas (fun _ => w) st' V U ≤ I.nu :=
    jump_double_tau w s.st hc hUslice hUpos hVslice hVpos hyUw hyVw
  have hcoef : 0 ≤ 1 + 8 * ξ := by linarith
  have hstep : (1 + 8 * ξ) * I.Jmeas (fun _ => w) st' V U +
      16 * ξ * I.nu ≤ 9 * I.m := by
    have h1 : (1 + 8 * ξ) * I.Jmeas (fun _ => w) st' V U ≤ (1 + 8 * ξ) * I.nu :=
      mul_le_mul_of_nonneg_left hjump' hcoef
    have hbound : (1 + 8 * ξ) * I.nu + 16 * ξ * I.nu ≤ 9 * I.m := by
      rw [hnu]
      have hξm : ξ * (I.m : ℝ) ≤ (1 / 100) * I.m :=
        mul_le_mul_of_nonneg_right hξ (le_of_lt hm0)
      nlinarith [hm, hξm, hξ]
    linarith
  linarith

end BlockFlow.Ipm.Loop
