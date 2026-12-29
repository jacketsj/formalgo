import BlockFlow.Ipm.Nonlinear.Precision
import BlockFlow.Ipm.Nonlinear.Transitions.Residual

/-! # End-of-stage residual and penalty budgets

The old J bound gives componentwise relative accuracy using the
nonlinear barrier inequality. A small old error also bounds the
weighted residual by 2ξm. These are the uniform estimates needed
to restart the refinement invariant at Γ = 9m.
-/
namespace BlockFlow.Ipm.Nonlinear.Transitions

open BlockFlow Finset Gen.Curvature Loop
variable {I : BlockInstance}

-- Sketch: Bound the square root by ξ√m, then use √m ≤ m for m≥1.
theorem small_weightedResidual (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) {ε ξ : ℝ}
    (hm : 1 ≤ (I.m : ℝ)) (s : IpmState I) (hinv : IpmInv I gC ε s)
    (hΓ : s.Γ ≤ ξ ^ 2) (hξ0 : 0 ≤ ξ) :
    I.weightedResidual gC s.st s.X s.y ≤ 2 * ξ * I.m := by
  have hm0 : 0 ≤ (I.m : ℝ) := by linarith
  have hs : Real.sqrt ((I.m : ℝ) * s.Γ) ≤ Real.sqrt ((I.m : ℝ) * ξ ^ 2) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hΓ hm0)
  have he : Real.sqrt ((I.m : ℝ) * ξ ^ 2) = ξ * Real.sqrt (I.m : ℝ) := by
    rw [mul_comm, Real.sqrt_mul (sq_nonneg ξ), Real.sqrt_sq hξ0]
  have hr : Real.sqrt (I.m : ℝ) ≤ I.m := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨hm0, by nlinarith [mul_nonneg hm0 (show 0 ≤ (I.m : ℝ) - 1 by linarith)]⟩
  have hs' : Real.sqrt ((I.m : ℝ) * s.Γ) ≤ ξ * I.m :=
    hs.trans (he.le.trans (mul_le_mul_of_nonneg_left hr hξ0))
  have h := hinv.2.2.2.2.1
  linarith

-- Sketch: Transfer the old center's barrier precision to a
-- coordinatewise upper bound and multiply by each nonnegative c_i.
theorem penalty_close {L ξ : ℝ} (hcurv : CurvatureBound L I.totalCost) (st : I.Stage)
    (hτ : 0 < st.tau) (hc : ∀ i, 0 ≤ st.c i) {U X : I.Coord → ℝ}
    (hU : I.Pos U) (hX : I.Pos X) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 20)
    (hJ : I.Jmeas (costGrad I.totalCost) st U X ≤ ξ ^ 2) :
    ∑ i, st.c i * X i ≤ (1 + 2 * ξ) * ∑ i, st.c i * U i := by
  have hb := (MoveSize.barrierPart_le_J_curv hcurv st hτ hU hX).trans hJ
  have hclose := Nonlinear.ratio_close st hU hX hξ0 (by linarith) hb
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hd := (abs_le.mp (Nonlinear.displacement_bound hU hclose i)).2
  have hle : X i ≤ (1 + 2 * ξ) * U i := by linarith
  calc
    _ ≤ st.c i * ((1 + 2 * ξ) * U i) := mul_le_mul_of_nonneg_left hle (hc i)
    _ = _ := by ring

-- Sketch: The nonlinear cost term is nonnegative at positive loads.
theorem penalty_le_objective {L : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (st : I.Stage) (hτ : 0 ≤ st.tau) {U : I.Coord → ℝ} (hU : I.Pos U) :
    ∑ i, st.c i * U i ≤ I.Gval st U := by
  unfold BlockInstance.Gval
  have hC := hcurv.2.2.1 (I.loadOf U) (fun j => hU (.inr (.inr j)))
  linarith [mul_nonneg hτ hC]

-- Sketch: Admissibility of a stage depends on its positive multiplier,
-- nonnegative penalty and the unchanged gradient/strict feasible point.
theorem penalty_stageOK {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} {st : I.Stage}
    (hok : Center.StageOK I st gC) (c' : I.Coord → ℝ) (hc' : ∀ i, 0 ≤ c' i) :
    Center.StageOK I ⟨st.tau, c'⟩ gC := ⟨hok.tau_pos, hc', hok.grad, hok.strict⟩

-- Sketch: Doubling a positive multiplier preserves admissibility.
theorem double_stageOK {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} {st : I.Stage}
    (hok : Center.StageOK I st gC) :
    Center.StageOK I ⟨2 * st.tau, fun _ => 0⟩ gC :=
  ⟨by linarith [hok.tau_pos], fun _ => le_rfl, hok.grad, hok.strict⟩

-- Sketch: The restarted budget is positive and at most 50m;
-- its residual threshold is exactly 6m.
theorem enter_inv (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (ε : ℝ)
    (hm : 1 ≤ (I.m : ℝ)) (st : I.Stage) (hok : Center.StageOK I st gC)
    {X : I.Coord → ℝ} (hX : I.Pos X) (y : I.Row → ℝ)
    (hres : I.weightedResidual gC st X y ≤ 6 * I.m)
    (hG : I.Gval st X ≤ 200 * I.m / ε)
    (hJ : ∀ V, Center.IsCenter I st V → I.Jmeas gC st V X ≤ 9 * I.m) :
    IpmInv I gC ε ⟨X, y, st, 9 * I.m⟩ := by
  refine ⟨hok, hX, by linarith, by linarith, ?_, hG, hJ⟩
  change I.weightedResidual gC st X y ≤ 2 * Real.sqrt ((I.m : ℝ) * (9 * I.m))
  rw [show (I.m : ℝ) * (9 * I.m) = (3 * I.m) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  linarith

end BlockFlow.Ipm.Nonlinear.Transitions
