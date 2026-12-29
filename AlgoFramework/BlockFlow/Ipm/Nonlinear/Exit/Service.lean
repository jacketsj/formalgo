import BlockFlow.Ipm.Nonlinear.Exit.Scheduled
import BlockFlow.Ipm.Driver.MarginActions

/-! # Nonlinear exit service for the IPM driver

Every maximum spanning forest and every valid routing on that forest
give the exit gap and the prescribed distance from both bounds.
-/
namespace BlockFlow.Ipm.Nonlinear.Exit

open Gen.Curvature Finset Loop Driver CenterGap Certificate Start

variable {I : BlockInstance}

open Gen.ForestRouting BlockFlow.Ipm.Exit

variable {f₀ : Fin I.m → ℝ} {L ε δ R : ℝ}

-- Sketch: The balanced candidate is strictly feasible. Use the nonlinear
-- gap estimate on that same candidate and the forest's quantitative margin.
theorem candidate_ok (hf₀ : I.StrictlyFeasible f₀) (hc : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (hδ : 0 < δ) (h : DataBounds I f₀ L ε δ R)
    (k : ℕ) (hk : k ≤ (chosenSchedule I f₀ L R).doublings) (s : IpmState I)
    (hs : s.st = (chosenSchedule I f₀ L R).stage (.objective k))
    (hinv : IpmInv I (costGrad I.totalCost) ε s) (hΓ : s.Γ ≤ precision R ^ 2)
    (F : Finset (Fin I.m))
    (hF : MaxSpanningForest I.G (fun e => min (I.flowOf s.X e) (I.slackOf s.X e)) F)
    (x : Fin I.m → ℝ)
    (hx : Routes I.G F (fun v => I.shiftedDemand v - I.G.inflow (blend s.X) v) x) :
    ExitOK (costGrad I.totalCost) δ s.st.tau (candidate s x) ∧
      Margin (exitMargin R) (candidate s x) := by
  obtain ⟨U,hu⟩ := (Center.exists_unique_center hinv.1).exists
  have hξ := chosen_precision_bounds h
  have hξ10 : precision R ≤ 1 / 10 := hξ.2.trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hclose := close_of_J hc s.st hinv.1.tau_pos hu.2.1 hinv.2.1 hξ.1.le hξ10
    ((hinv.2.2.2.2.2.2 U hu).trans hΓ)
  have hb := exit_balance hu.1 hu.2.1 hinv.2.1 hξ.1.le hξ.2 hclose F hF x hx
  have hf := candidate_strict s x hb.1 hb.2.2
  refine ⟨⟨hf.feasible, subgradient_at_positive hinv.1.grad hf.positive, ?_⟩, ?_⟩
  · apply scheduled_gap hf₀ hc hm hδ h k hk s hs hinv hΓ hu hclose hf
    intro e
    simpa only [candidate, add_sub_cancel_right] using hb.2.1 e
  · intro e
    have hmarg := exit_balance_margin hu.1 hu.2.1 hinv.2.1 hξ.1.le hξ.2 hclose F hF x hx e
    have hlow : ∀ i, 1 / exitScale R ≤ U i := by
      rw [hs] at hu
      exact chosen_center_lower hf₀ hc hm h (.objective k) hk hu
    have hl : 1 / exitScale R ≤ I.flowOf U e := hlow (.inl e)
    have hh : 1 / exitScale R ≤ I.slackOf U e := hlow (.inr (.inl e))
    unfold BlockInstance.cap at hmarg
    simp only [candidate, exitMargin, show 1 / (2 * exitScale R) = (1 / exitScale R) / 2 by ring]
    constructor <;> linarith only [hl, hh, hmarg.1, hmarg.2]

-- Sketch: Existence of a maximum spanning forest and routing discharges
-- the driver's service. The theorem above also covers a concrete implementation.
theorem margin_service (hf₀ : I.StrictlyFeasible f₀) (hc : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (hδ : 0 < δ) (h : DataBounds I f₀ L ε δ R) :
    MarginService (chosenSchedule I f₀ L R) (costGrad I.totalCost)
      ε δ (precision R) (exitMargin R) := by
  intro k s hk hs hinv hΓ
  obtain ⟨U,hu⟩ := (Center.exists_unique_center hinv.1).exists
  obtain ⟨F,hF⟩ := exists_maxSpanningForest I.G
    (fun e => min (I.flowOf s.X e) (I.slackOf s.X e))
  obtain ⟨x,hx⟩ := exit_route_exists hu.1 F hF
  exact ⟨candidate s x, candidate_ok hf₀ hc hm hδ h k hk s hs hinv hΓ F hF x hx⟩

end BlockFlow.Ipm.Nonlinear.Exit
