import BlockFlow.Ipm.Nonlinear.Exit.Budget

/-! # The balanced candidate at the scheduled precision

All objective stages use the same precision as the linear driver.
No exact center or optimizing competitor appears in the output.
-/
namespace BlockFlow.Ipm.Nonlinear.Exit

open Gen.Curvature Finset Loop Driver CenterGap Certificate Start

variable {I : BlockInstance}

open Gen Gen.ForestRouting BlockFlow.Ipm.Exit

variable {f₀ : Fin I.m → ℝ} {L ε δ R : ℝ}

/-- Only the actual point, prices and the computed correction are needed. -/
noncomputable def candidate (s : IpmState I) (x : Fin I.m → ℝ) : ExitResult I where
  flow e := blend s.X e + x e + I.lower e
  price := vertexPrices I s.y s.st.tau

-- Sketch: Restore the lower bounds in the corrected balance equation.
theorem candidate_strict (s : IpmState I) (x : Fin I.m → ℝ)
    (hb : ∀ v, I.G.inflow (fun e => blend s.X e + x e) v = I.shiftedDemand v)
    (hi : ∀ e, 0 < blend s.X e + x e ∧ blend s.X e + x e < I.cap e) :
    I.StrictlyFeasible (candidate s x).flow := by
  constructor
  · intro e
    have he := hi e
    unfold BlockInstance.cap at he
    simp only [candidate]
    constructor <;> linarith [he.1, he.2]
  · intro v
    change I.G.inflow ((fun e => blend s.X e + x e) + I.lower) v = _
    rw [Digraph.inflow_add, hb, BlockInstance.shiftedDemand, sub_add_cancel]

-- Sketch: When the penalty vanishes the invariant directly bounds the scaled cost.
theorem current_cost (s : IpmState I) (h : DataBounds I f₀ L ε δ R)
    (hinv : IpmInv I (costGrad I.totalCost) ε s) (hz : ∀ i, s.st.c i = 0) :
    s.st.tau * I.totalCost (I.loadOf s.X) ≤ 200 * R ^ 2 := by
  have hg := hinv.2.2.2.2.2.1
  simp only [BlockInstance.Gval, hz, zero_mul, sum_const_zero, add_zero] at hg
  apply hg.trans
  rw [div_eq_mul_inv, sq, ← mul_assoc]
  have hr : 0 ≤ R := by linarith [h.two_le]
  apply (mul_le_mul_of_nonneg_left h.inv_eps_le (by positivity : 0 ≤ 200 * (I.m : ℝ))).trans
  gcongr
  exact h.edges_le

-- Sketch: Plug the lift, box and objective estimates into direct_gap.
-- The existing schedule's price allowance absorbs all three errors.
theorem scheduled_gap (hf₀ : I.StrictlyFeasible f₀) (hc : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (hδ : 0 < δ) (h : DataBounds I f₀ L ε δ R)
    (k : ℕ) (hk : k ≤ (chosenSchedule I f₀ L R).doublings) (s : IpmState I)
    (hs : s.st = (chosenSchedule I f₀ L R).stage (.objective k))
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
  have hB : DataBounds I f₀ L ε δ B := h.mono (le_dyadicScale R)
  have hp : (chosenSchedule I f₀ L R).Valid (.objective k) := hk
  have hz : ∀ i, s.st.c i = 0 := by rw [hs]; exact fun _ => rfl
  have ht := hinv.1.tau_pos
  have hξ := chosen_precision_bounds h
  have hξ10 : precision R ≤ 1 / 10 := hξ.2.trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hlow : ∀ i, 1 / B ^ 18 ≤ U i := by
    rw [hs] at hu
    exact chosen_center_lower hf₀ hc hm h (.objective k) hp hu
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
    exact chosen_gap_precision hf₀ hc hδ h (.objective k) hp
  have hl := (hh.trans hbound).trans (add_le_add_right hgap _)
  rw [← mul_le_mul_iff_right₀ ht, mul_add, mul_div_cancel₀ _ ht.ne']
  unfold BlockInstance.nu
  linarith only [hl]

end BlockFlow.Ipm.Nonlinear.Exit
