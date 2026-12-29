import BlockFlow.Ipm.Nonlinear.Curvature
import BlockFlow.Ipm.LoopState

/-! # An explicit precision budget for stage invariants

On ξ ≤ 1/20 the curvature remainder is at most a fixed
coefficient times ξ. The coefficient uses only the objective
envelopes, stage multiplier ratio, jump budget and curvature.
Thus sufficiently small old J preserves a chosen new J margin.
-/
namespace BlockFlow.Ipm.Nonlinear

open BlockFlow Finset Gen.Curvature

variable {I : BlockInstance}

/-- Coefficient of the old relative accuracy in the new J bound. -/
noncomputable def precisionCoeff (I : BlockInstance) (L M G G' ratio : ℝ) : ℝ :=
  8 * M + 16 * I.nu + (M + 4) * ratio * 12 * L * (Real.sqrt G + 1) +
    24 * L * (Real.sqrt (G' * M) + M)

-- Sketch: Pull ξ out of the old error's square root and use
-- ξ² ≤ ξ. Every other factor is independent of ξ.
theorem stage_transfer_linear {L : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (st st' : I.Stage) {U V X : I.Coord → ℝ} (hU : I.Pos U) (hV : I.Pos V) (hX : I.Pos X)
    (hτ : 0 < st.tau) (hτ' : 0 < st'.tau) (hc : ∀ i, 0 ≤ st.c i) (hc' : ∀ i, 0 ≤ st'.c i)
    {ξ M G G' : ℝ} (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 20)
    (hJ : I.Jmeas (costGrad I.totalCost) st U X ≤ ξ ^ 2)
    (hjump : I.Jmeas (costGrad I.totalCost) st' V U ≤ M)
    (hG : I.Gval st U ≤ G) (hG' : I.Gval st' U ≤ G') :
    I.Jmeas (costGrad I.totalCost) st' V X ≤
      M + ξ * precisionCoeff I L M G G' (st'.tau / st.tau) := by
  have h := stage_transfer_curv hcurv st st' hU hV hX hτ hτ' hc hc' hξ0 hξ hJ hjump hG hG'
  have hM : 0 ≤ M := (Progress.barrierPart_nonneg hV hU).trans
    ((MoveSize.barrierPart_le_J_curv hcurv st' hτ' hV hU).trans hjump)
  have hG0 : 0 ≤ G := by
    have hg : 0 ≤ I.Gval st U := by
      unfold BlockInstance.Gval
      exact add_nonneg (mul_nonneg hτ.le (hcurv.2.2.1 _ (fun j => hU _)))
        (sum_nonneg fun i _ => mul_nonneg (hc i) (hU i).le)
    exact hg.trans hG
  have hsmall : Real.sqrt (G * ξ ^ 2) + ξ ^ 2 ≤ ξ * (Real.sqrt G + 1) := by
    rw [Real.sqrt_mul hG0, Real.sqrt_sq hξ0]
    nlinarith [mul_nonneg hξ0 (show 0 ≤ 1 - ξ by linarith)]
  have hcoef : 0 ≤ (M + 4) * (st'.tau / st.tau) * 12 * L := by
    have := hcurv.1
    positivity
  have hb := mul_le_mul_of_nonneg_left hsmall hcoef
  unfold precisionCoeff
  nlinarith only [h, hb]

-- Sketch: Use the old loop invariant at its center, then apply
-- the explicit precision estimate uniformly to every new center.
theorem stage_J_bound {L ε ξ M G G' Γ : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (s : Loop.IpmState I) (hinv : Loop.IpmInv I (costGrad I.totalCost) ε s)
    (hΓ : s.Γ ≤ ξ ^ 2) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 20)
    {U : I.Coord → ℝ} (hU : Center.IsCenter I s.st U) (st' : I.Stage)
    (hok' : Center.StageOK I st' (costGrad I.totalCost))
    (hjump : ∀ V, Center.IsCenter I st' V → I.Jmeas (costGrad I.totalCost) st' V U ≤ M)
    (hG : I.Gval s.st U ≤ G) (hG' : I.Gval st' U ≤ G')
    (hprec : M + ξ * precisionCoeff I L M G G' (st'.tau / s.st.tau) ≤ Γ) :
    ∀ V, Center.IsCenter I st' V → I.Jmeas (costGrad I.totalCost) st' V s.X ≤ Γ := by
  obtain ⟨hok, hX, _, _, _, _, hJ⟩ := hinv
  intro V hV
  exact (stage_transfer_linear hcurv s.st st' hU.2.1 hV.2.1 hX hok.tau_pos hok'.tau_pos
    hok.c_nonneg hok'.c_nonneg hξ0 hξ ((hJ U hU).trans hΓ) (hjump V hV) hG hG').trans hprec

end BlockFlow.Ipm.Nonlinear
