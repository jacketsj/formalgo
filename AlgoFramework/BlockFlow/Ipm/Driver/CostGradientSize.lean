import BlockFlow.Ipm.Driver.PriceSize

/-!
# L6: uniform linear cost and reduced-gradient magnitude

Paper §8. At the strictly feasible starting loads, the curvature
gradient bound controls the constant gradient. Since each load
is at least B⁻², every coefficient w_j has magnitude at most B⁷.
The corresponding reduced edge gradient at an active state,
after eliminating the vertex price term, is bounded by B⁴⁸.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Ipm.Loop BlockFlow.Ipm.Start
open BlockFlow.Ipm.CenterGap BlockFlow.Ipm.Certificate Finset

variable {I : BlockInstance}

/-- Constant cost gradients have magnitude at most B⁷. -/
-- Sketch: The weighted gradient sum at the starting loads is ≤5LC(z₀)
-- ≤5B²≤B⁵. Divide a single summand by z₀_j≥B⁻².
theorem linear_weight_bound {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    (h : DataBounds I f0 L ε δ R) : ∀ j, |w j| ≤ dyadicScale R ^ 7 := by
  let B := dyadicScale R
  let z := I.load f0
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hpos : z ∈ posOrthant := fun j => liftStart_pos hf0 (.inr (.inr j))
  have hload : ∀ j, 1 / B ^ 2 ≤ z j := fun j => liftStart_lower hf0 hB (.inr (.inr j))
  have hgrad := l1_grad_bound hcurv z hpos
  rw [hlin z] at hgrad
  have hC0 : 0 ≤ I.totalCost z := I.objective_nonneg (fun e => (hf0.1 e).1.le)
  have hC : I.totalCost z ≤ B := hB.cost_le
  have h5 : (5 : ℝ) ≤ B ^ 3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB.two_le 3
    norm_num at hh
    linarith
  have hsum : ∑ j, |z j * w j| ≤ B ^ 5 := calc
    _ ≤ 5 * L * I.totalCost z := hgrad
    _ ≤ 5 * B ^ 2 := by
      have hh := mul_le_mul hB.curvature_le hC hC0 hB0.le
      nlinarith only [hh]
    _ ≤ B ^ 3 * B ^ 2 := mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
    _ = _ := by ring
  intro j
  have hterm := (single_le_sum (fun i _ => abs_nonneg (z i * w i)) (mem_univ j)).trans hsum
  rw [abs_mul, abs_of_pos (hpos j)] at hterm
  have hmul : (1 / B ^ 2) * |w j| ≤ B ^ 5 :=
    (mul_le_mul_of_nonneg_right (hload j) (abs_nonneg _)).trans hterm
  calc
    |w j| = (1 / B ^ 2 * |w j|) * B ^ 2 := by field_simp
    _ ≤ B ^ 5 * B ^ 2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
    _ = _ := by ring

/-- The reduced gradient in the linear certificate with active
vertex prices has magnitude at most B⁴⁸. -/
-- Sketch: The constant weighted edge cost is bounded by B⁸ and
-- the active vertex-price difference by B⁴⁷.
theorem active_reducedGradient_bound {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    (hm : 1 ≤ (I.m : ℝ)) (hε : 0 < ε)
    (h : DataBounds I f0 L ε δ R) {phase : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε phase r s)
    (f : Fin I.m → ℝ) : ∀ e,
    |reducedGrad I (costGrad I.totalCost) (vertexPrices I s.y s.st.tau) f e| ≤
      dyadicScale R ^ 48 := by
  let B := dyadicScale R
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 ≤ B := by linarith [hB.two_le]
  have hw := linear_weight_bound hf0 hcurv w hlin h
  have hp := active_price_gradient_bound hf0 hcurv hm hε h hs
  intro e
  unfold reducedGrad
  rw [hlin]
  calc
    _ ≤ |I.coeff e * w (I.group e)| +
        |I.G.grad (vertexPrices I s.y s.st.tau) e| := abs_sub _ _
    _ ≤ B * B ^ 7 + B ^ 47 := by
      rw [abs_mul]
      have hc : |I.coeff e| ≤ B := by rw [abs_of_pos (I.coeff_pos e)]; exact hB.coeff_le e
      exact add_le_add (mul_le_mul hc (hw _) (abs_nonneg _) hB0) (hp e)
    _ ≤ B ^ 47 + B ^ 47 := by
      have hh : B ^ 8 ≤ B ^ 47 := pow_le_pow_right₀
        (show 1 ≤ B by linarith [hB.two_le]) (show (8 : ℕ) ≤ 47 by decide)
      rw [← pow_succ']
      exact add_le_add hh le_rfl
    _ ≤ B * B ^ 47 := by
      simpa [two_mul] using mul_le_mul_of_nonneg_right hB.two_le (pow_nonneg hB0 47)
    _ = _ := by ring

end BlockFlow.Ipm.Driver
