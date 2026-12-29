import BlockFlow.Ipm.Driver.PointSize
import BlockFlow.Ipm.ResParams
import BlockFlow.Ipm.ExitPrices
import BlockFlow.Ipm.Driver.ForestPotential

/-!
# L6: gauge-independent magnitude of prices and cost derivatives

Paper §§5, 6 and 8. The weighted price norm is bounded by
the actual objective and residual invariant. Dividing by the
coordinate lower bound controls Aᵀy. The edge price differences
are combinations of three such entries, and division by τ
controls the differences of exit prices. Anchoring the prices
at one vertex gives polynomial-sized numbers on a connected
graph, without a bound on the arbitrary absolute gauge.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Ipm.Loop BlockFlow.Ipm.Start
open BlockFlow.Ipm.PriceRep BlockFlow.Ipm.Saddle BlockFlow.Ipm.CenterGap
open BlockFlow.Ipm.Certificate Finset

variable {I : BlockInstance}

/-- The weighted price norm at every active state is at most B¹³. -/
-- Sketch: Γ≤9m implies weighted residual≤6m. Use G≤200m/ε,
-- L≤B and 1/ε≤B in wnorm_le; the sum is at most 1009B³≤B¹³.
theorem active_wnorm_bound {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hcurv : CurvatureBound L I.totalCost) (hε : 0 < ε)
    (h : DataBounds I f0 L ε δ R) {phase : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε phase r s) :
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

/-- Each entry of Aᵀy has magnitude at most B³⁸. -/
-- Sketch: Each term in wnorm is ≤B¹³, and X_i≥B⁻²⁵.
theorem active_AT_bound {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (hε : 0 < ε)
    (h : DataBounds I f0 L ε δ R) {phase : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε phase r s) :
    ∀ i, |I.AT s.y i| ≤ dyadicScale R ^ 38 := by
  let B := dyadicScale R
  have hB0 : 0 < B := by linarith [h.two_le.trans (le_dyadicScale R)]
  have hw := active_wnorm_bound hcurv hε h hs
  have hx := active_point_bounds hf0 hcurv hm h hs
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

/-- Edge differences of the exit vertex price are bounded by B⁴⁷. -/
-- Sketch: grad_bal_eq gives a combination of the three AT components
-- with coefficient ≤B; divide the resulting B⁴⁰ bound by τ≥B⁻⁷.
theorem active_price_gradient_bound {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (hε : 0 < ε)
    (h : DataBounds I f0 L ε δ R) {phase : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε phase r s) :
    ∀ e, |I.G.grad (vertexPrices I s.y s.st.tau) e| ≤ dyadicScale R ^ 47 := by
  let B := dyadicScale R
  have hB := h.mono (le_dyadicScale R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hAT := active_AT_bound hf0 hcurv hm hε h hs
  have hτ := (chosen_tau_bounds hf0 hcurv h phase hs.valid).1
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

/-- Anchor the price at any vertex of the connected graph. All
resulting prices are bounded by B⁴⁸, independently of the original gauge. -/
-- Sketch: Apply connected_potential_span to the edge difference bound and m≤B.
theorem active_anchored_price_bound {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ)) (hε : 0 < ε)
    (h : DataBounds I f0 L ε δ R) {phase : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε phase r s)
    (u v : Fin I.n) :
    |vertexPrices I s.y s.st.tau v - vertexPrices I s.y s.st.tau u| ≤
      dyadicScale R ^ 48 := by
  let B := dyadicScale R
  have hpos : 0 ≤ B := by linarith [h.two_le.trans (le_dyadicScale R)]
  have hgrad := active_price_gradient_bound hf0 hcurv hm hε h hs
  calc
    _ ≤ (I.m : ℝ) * B ^ 47 :=
      connected_potential_span I.G hG _ (pow_nonneg hpos _) hgrad u v
    _ ≤ B * B ^ 47 := mul_le_mul_of_nonneg_right
      (h.edges_le.trans (le_dyadicScale R)) (pow_nonneg hpos _)
    _ = _ := by ring

end BlockFlow.Ipm.Driver
