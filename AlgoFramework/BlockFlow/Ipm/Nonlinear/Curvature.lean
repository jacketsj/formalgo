import BlockFlow.Ipm.Nonlinear.StageTransfer
import BlockFlow.Ipm.MoveSize

/-! # Curvature control of the stage-transfer error

The weighted gradient difference in paper Lemma 3.2 is applied
at the old center. Both Bregman terms occur in J, so its bound
controls the change even when the approximate point is off-slice.
-/
namespace BlockFlow.Ipm.Nonlinear

open BlockFlow Finset Gen.Curvature

variable {I : BlockInstance}

-- Sketch: Convexity on the positive orthant makes both Bregman
-- divergences nonnegative.
theorem symCost_nonneg {L : ℝ} (hcurv : CurvatureBound L I.totalCost)
    {U X : I.Coord → ℝ} (hU : I.Pos U) (hX : I.Pos X) :
    0 ≤ symCost (costGrad I.totalCost) U X := by
  rw [← symCost_eq]
  exact add_nonneg (bregman_nonneg hcurv _ _ (fun j => hX _) (fun j => hU _))
    (bregman_nonneg hcurv _ _ (fun j => hU _) (fun j => hX _))

-- Sketch: Reversing both differences in each J summand preserves it.
theorem J_symm (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage)
    (U X : I.Coord → ℝ) : I.Jmeas gC st U X = I.Jmeas gC st X U := by
  unfold BlockInstance.Jmeas
  exact sum_congr rfl fun i _ => by ring

-- Sketch: The symmetrized J includes D_C(z_U,z_X). Scale the
-- weighted gradient-difference estimate by τ, bound τD by Γ
-- and τC(z_U) by the objective bound G, and combine the square roots.
theorem gradError_scaled {L : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (st : I.Stage) (hτ : 0 < st.tau) (hc : ∀ i, 0 ≤ st.c i)
    {U X : I.Coord → ℝ} (hU : I.Pos U) (hX : I.Pos X) {Γ G : ℝ}
    (hJ : I.Jmeas (costGrad I.totalCost) st U X ≤ Γ) (hG : I.Gval st U ≤ G) :
    st.tau * gradError (costGrad I.totalCost) U X ≤ 12 * L * (Real.sqrt (G * Γ) + Γ) := by
  let C := I.totalCost (I.loadOf U)
  let D := bregman I.totalCost (I.loadOf U) (I.loadOf X)
  have hzU : I.loadOf U ∈ posOrthant := fun j => hU _
  have hzX : I.loadOf X ∈ posOrthant := fun j => hX _
  have hC : 0 ≤ C := hcurv.2.2.1 _ hzU
  have hD : 0 ≤ D := bregman_nonneg hcurv _ _ hzU hzX
  have hD' := bregman_nonneg hcurv _ _ hzX hzU
  have hb := Progress.barrierPart_nonneg hU hX
  have hj := Progress.J_eq (costGrad I.totalCost) st hU hX
  change I.Jmeas (costGrad I.totalCost) st U X =
    Progress.barrierPart I U X + st.tau * (bregman I.totalCost (I.loadOf X) (I.loadOf U) + D) at hj
  have htD : st.tau * D ≤ Γ := by
    rw [hj] at hJ
    linarith [mul_nonneg hτ.le hD']
  have htC : st.tau * C ≤ G := by
    have hsum : 0 ≤ ∑ i, st.c i * U i := sum_nonneg fun i _ => mul_nonneg (hc i) (hU i).le
    change st.tau * C + ∑ i, st.c i * U i ≤ G at hG
    linarith
  have hG0 := (mul_nonneg hτ.le hC).trans htC
  have hprod : (st.tau * C) * (st.tau * D) ≤ G * Γ :=
    mul_le_mul htC htD (mul_nonneg hτ.le hD) hG0
  have hsqrt : st.tau * Real.sqrt (C * D) ≤ Real.sqrt (G * Γ) := by
    have heq : (st.tau * C) * (st.tau * D) = st.tau ^ 2 * (C * D) := by ring
    have hs := Real.sqrt_le_sqrt hprod
    rwa [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hτ.le] at hs
  have he := l1_grad_diff_bound hcurv (I.loadOf U) (I.loadOf X) hzU hzX
  change gradError (costGrad I.totalCost) U X ≤ 12 * L * (Real.sqrt (C * D) + D) at he
  calc
    _ ≤ st.tau * (12 * L * (Real.sqrt (C * D) + D)) := mul_le_mul_of_nonneg_left he hτ.le
    _ = 12 * L * (st.tau * Real.sqrt (C * D) + st.tau * D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hsqrt htD) (by linarith [hcurv.1])

-- Sketch: Control the old error and the exact-center gradient
-- change by their respective J and objective bounds. The ratio of
-- stage multipliers accounts for measuring both in the new stage.
theorem stage_transfer_curv {L : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (st st' : I.Stage) {U V X : I.Coord → ℝ} (hU : I.Pos U) (hV : I.Pos V) (hX : I.Pos X)
    (hτ : 0 < st.tau) (hτ' : 0 < st'.tau) (hc : ∀ i, 0 ≤ st.c i) (hc' : ∀ i, 0 ≤ st'.c i)
    {ξ M G G' : ℝ} (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 20)
    (hJ : I.Jmeas (costGrad I.totalCost) st U X ≤ ξ ^ 2)
    (hjump : I.Jmeas (costGrad I.totalCost) st' V U ≤ M)
    (hG : I.Gval st U ≤ G) (hG' : I.Gval st' U ≤ G') :
    I.Jmeas (costGrad I.totalCost) st' V X ≤ (1 + 8 * ξ) * M + 16 * ξ * I.nu +
      (M + 4) * (st'.tau / st.tau) * (12 * L * (Real.sqrt (G * ξ ^ 2) + ξ ^ 2)) +
      2 * ξ * (12 * L * (Real.sqrt (G' * M) + M)) := by
  have hu := gradError_scaled hcurv st hτ hc hU hX hJ hG
  have hv := gradError_scaled hcurv st' hτ' hc' hU hV
    ((J_symm _ _ U V).le.trans hjump) hG'
  have hh := stage_transfer (costGrad I.totalCost) st st' hU hV hX hτ.le hτ'.le
    (symCost_nonneg hcurv hU hX) (symCost_nonneg hcurv hV hU) hξ0 hξ hJ hjump
  have hM : 0 ≤ M := (Progress.barrierPart_nonneg hV hU).trans
    ((MoveSize.barrierPart_le_J_curv hcurv st' hτ' hV hU).trans hjump)
  have hscale : st'.tau * gradError (costGrad I.totalCost) U X ≤
      (st'.tau / st.tau) * (12 * L * (Real.sqrt (G * ξ ^ 2) + ξ ^ 2)) := by
    have h := mul_le_mul_of_nonneg_left hu (div_nonneg hτ'.le hτ.le)
    have he : (st'.tau / st.tau) * (st.tau * gradError (costGrad I.totalCost) U X) =
        st'.tau * gradError (costGrad I.totalCost) U X := by field_simp [ne_of_gt hτ]
    rwa [he] at h
  have h1 := mul_le_mul_of_nonneg_left hscale (show 0 ≤ M + 4 by linarith)
  have h2 := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2 * ξ by linarith)
  nlinarith only [hh, h1, h2]

end BlockFlow.Ipm.Nonlinear
