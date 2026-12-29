import BlockFlow.Ipm.Nonlinear.StagePrecision
import BlockFlow.Ipm.Nonlinear.Transitions.Bounds

/-! # Nonlinear refinement invariant after each stage change

The end-of-stage precision is chosen so that the nonlinear transfer
adds at most one to its exact-center jump. The other invariant
conjuncts follow from the unchanged-point residual identities and
the old objective allowance, with no constant-gradient hypothesis.
-/
namespace BlockFlow.Ipm.Nonlinear.Transitions

open BlockFlow Finset Gen.Curvature Loop
variable {I : BlockInstance}

-- Sketch: Close coordinates transfer the old center's penalty
-- budget to X. Halving increases the residual by half that budget,
-- decreases the objective, and gives a J jump at most ν+1/2.
theorem halve_inv {L ε ξ : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 20)
    (s : IpmState I) (hinv : IpmInv I (costGrad I.totalCost) ε s) (hΓ : s.Γ ≤ ξ ^ 2)
    {U : I.Coord → ℝ} (hU : Center.IsCenter I s.st U) (hGU : I.Gval s.st U ≤ 2 * I.nu + 1)
    (hV : ∀ V, Center.IsCenter I ⟨s.st.tau, fun i => s.st.c i / 2⟩ V →
      ∑ i, s.st.c i * V i ≤ 2 * I.nu + 1)
    (hprec : ξ * precisionCoeff I L ((2 * I.nu + 1) / 2) (2 * I.nu + 1) (2 * I.nu + 1) 1 ≤ 1) :
    IpmInv I (costGrad I.totalCost) ε
      ⟨s.X, s.y, ⟨s.st.tau, fun i => s.st.c i / 2⟩, 9 * I.m⟩ := by
  let st' : I.Stage := ⟨s.st.tau, fun i => s.st.c i / 2⟩
  have hok := penalty_stageOK hinv.1 (fun i => s.st.c i / 2)
    (fun i => by positivity [hinv.1.c_nonneg i])
  have hJ := (hinv.2.2.2.2.2.2 U hU).trans hΓ
  have hclose := penalty_close hcurv s.st hinv.1.tau_pos hinv.1.c_nonneg hU.2.1 hinv.2.1 hξ0 hξ hJ
  have hcu := (penalty_le_objective hcurv s.st hinv.1.tau_pos.le hU.2.1).trans hGU
  have hcx := hclose.trans (mul_le_mul_of_nonneg_left hcu (by positivity))
  have hres := small_weightedResidual _ hm s hinv hΓ hξ0
  have hres' := halve_residual (costGrad I.totalCost) s.st hinv.2.1 s.y hinv.1.c_nonneg
  have hξm := mul_le_mul_of_nonneg_right hξ (show 0 ≤ (I.m : ℝ) by linarith)
  have hw : I.weightedResidual (costGrad I.totalCost) st' s.X s.y ≤ 6 * I.m := by
    change I.weightedResidual (costGrad I.totalCost) ⟨s.st.tau, fun i => s.st.c i / 2⟩ s.X s.y ≤ _
    unfold BlockInstance.nu at hcx
    nlinarith only [hres', hres, hcx, hm, hξm, hξ]
  have hg : I.Gval st' s.X ≤ 200 * I.m / ε :=
    (penalty_objective s.st hinv.2.1 (fun i => s.st.c i / 2)
      (fun i => by linarith [hinv.1.c_nonneg i])).trans hinv.2.2.2.2.2.1
  refine enter_inv _ ε hm st' hok hinv.2.1 s.y hw hg ?_
  apply Nonlinear.halve_J hcurv s hinv hΓ hξ0 hξ hU hGU hok hV
  have hbudget : (2 * I.nu + 1) / 2 + 1 ≤ 9 * I.m := by
    unfold BlockInstance.nu; linarith
  linarith only [hbudget, hprec]

-- Sketch: At the final penalty stage the uniform penalty budget
-- is one, at both old and new exact centers. Hence both the residual
-- increase and the exact J jump are small.
theorem drop_inv {L ε ξ : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 20)
    (s : IpmState I) (hinv : IpmInv I (costGrad I.totalCost) ε s) (hΓ : s.Γ ≤ ξ ^ 2)
    {U : I.Coord → ℝ} (hU : Center.IsCenter I s.st U) (hGU : I.Gval s.st U ≤ 2 * I.nu + 1)
    (hcU : ∑ i, s.st.c i * U i ≤ 1)
    (hV : ∀ V, Center.IsCenter I ⟨s.st.tau, fun _ => 0⟩ V → ∑ i, s.st.c i * V i ≤ 1)
    (hprec : ξ * precisionCoeff I L 1 (2 * I.nu + 1) (2 * I.nu + 1) 1 ≤ 1) :
    IpmInv I (costGrad I.totalCost) ε
      ⟨s.X, s.y, ⟨s.st.tau, fun _ => 0⟩, 9 * I.m⟩ := by
  let st' : I.Stage := ⟨s.st.tau, fun _ => 0⟩
  have hok := penalty_stageOK hinv.1 (fun _ => 0) (fun _ => le_rfl)
  have hJ := (hinv.2.2.2.2.2.2 U hU).trans hΓ
  have hclose := penalty_close hcurv s.st hinv.1.tau_pos hinv.1.c_nonneg hU.2.1 hinv.2.1 hξ0 hξ hJ
  have hcx := hclose.trans (mul_le_mul_of_nonneg_left hcU (by positivity))
  have hres := small_weightedResidual _ hm s hinv hΓ hξ0
  have hres' := drop_residual (costGrad I.totalCost) s.st hinv.2.1 s.y hinv.1.c_nonneg
  have hξm := mul_le_mul_of_nonneg_right hξ (show 0 ≤ (I.m : ℝ) by linarith)
  have hw : I.weightedResidual (costGrad I.totalCost) st' s.X s.y ≤ 6 * I.m := by
    change I.weightedResidual (costGrad I.totalCost) ⟨s.st.tau, fun _ => 0⟩ s.X s.y ≤ _
    linarith only [hres', hres, hcx, hm, hξm, hξ]
  have hg : I.Gval st' s.X ≤ 200 * I.m / ε :=
    (penalty_objective s.st hinv.2.1 (fun _ => 0) hinv.1.c_nonneg).trans hinv.2.2.2.2.2.1
  refine enter_inv _ ε hm st' hok hinv.2.1 s.y hw hg ?_
  apply Nonlinear.drop_J hcurv s hinv hΓ hξ0 hξ hU hGU hok hV
  linarith only [hprec, hm]

-- Sketch: Doubling τ and the prices increases the weighted
-- residual by at most the old residual and ν. The new objective
-- is twice the old post-refinement objective. The new J is ≤ν+1.
theorem double_inv {L ε ξ G : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (hε : 0 < ε) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 20)
    (s : IpmState I) (hinv : IpmInv I (costGrad I.totalCost) ε s) (hΓ : s.Γ ≤ ξ ^ 2)
    (hc : ∀ i, s.st.c i = 0) (hG40 : I.Gval s.st s.X ≤ 40 * I.m / ε)
    {U : I.Coord → ℝ} (hU : Center.IsCenter I s.st U) (hGU : I.Gval s.st U ≤ G)
    (hprec : ξ * precisionCoeff I L I.nu G (2 * G) 2 ≤ 1) :
    IpmInv I (costGrad I.totalCost) ε
      ⟨s.X, fun r => 2 * s.y r, ⟨2 * s.st.tau, fun _ => 0⟩, 9 * I.m⟩ := by
  let st' : I.Stage := ⟨2 * s.st.tau, fun _ => 0⟩
  have hok := double_stageOK hinv.1
  have hres := small_weightedResidual _ hm s hinv hΓ hξ0
  have hres' := double_residual (costGrad I.totalCost) s.st hc hinv.2.1 s.y
  have hξm := mul_le_mul_of_nonneg_right hξ (show 0 ≤ (I.m : ℝ) by linarith)
  have hw : I.weightedResidual (costGrad I.totalCost) st' s.X (fun r => 2 * s.y r) ≤ 6 * I.m := by
    change I.weightedResidual (costGrad I.totalCost) ⟨2 * s.st.tau, fun _ => 0⟩
      s.X (fun r => 2 * s.y r) ≤ _
    unfold BlockInstance.nu at hres'
    linarith only [hres', hres, hξm, hm]
  have hg : I.Gval st' s.X ≤ 200 * I.m / ε := by
    change I.Gval ⟨2 * s.st.tau, fun _ => 0⟩ s.X ≤ _
    rw [double_objective _ hc]
    calc
      _ ≤ 2 * (40 * (I.m : ℝ) / ε) := mul_le_mul_of_nonneg_left hG40 (by norm_num)
      _ = 80 * (I.m : ℝ) / ε := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hε.le
  refine enter_inv _ ε hm st' hok hinv.2.1 (fun r => 2 * s.y r) hw hg ?_
  apply Nonlinear.double_J hcurv s hinv hΓ hξ0 hξ hU hGU hc hok
  have hbudget : I.nu + 1 ≤ 9 * I.m := by unfold BlockInstance.nu; linarith
  linarith only [hbudget, hprec]

end BlockFlow.Ipm.Nonlinear.Transitions
