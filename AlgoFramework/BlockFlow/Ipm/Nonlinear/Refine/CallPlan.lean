import BlockFlow.Ipm.Nonlinear.Refine.Progress
import BlockFlow.Ipm.Nonlinear.Refine.Chosen
import BlockFlow.Ipm.Nonlinear.Local.Smooth
import BlockFlow.Ipm.Nonlinear.Call

/-!
# Choose the nonlinear refinement trial from a live call

Paper §5.2. The initial budget controls the moved solution through
gradient progress. The trimmed invariant bounds the baseline cost.
Together these supply explicit radius and Lipschitz constants
without computing the solution.
-/

namespace BlockFlow.Ipm.Nonlinear.Refine

open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Ipm.Saddle
open BlockFlow.Gen.Curvature

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap)

noncomputable def initialBound : ℝ :=
  refinementU I c.cuts.length c.params (2 * overlap + 1)

noncomputable def progressBound : ℝ :=
  c.params.alpha * c.params.h^2 * (3 * (initialBound c)^2)

noncomputable def baseCost (_c : Call d q overlap) : ℝ := 200 * I.m / d.ε

noncomputable def callRadius : ℝ := Local.radius c.params.h d.L (progressBound c)

noncomputable def callLip : ℝ := Local.lip I c.params.alpha d.L (progressBound c) (baseCost c)

/-- Fully specified trial settings, depending only on the live input. -/
noncomputable def callPlan (k : ℕ) : Plan :=
  plan c.saddle (initialBound c) (2 * overlap + 1) k
    (priceBound (initialBound c)) (callRadius c) (callLip c)
    c.params.eta (k * (2 * overlap + 1))

/-- Exact mathematical response on this numbered saddle system. -/
noncomputable def callResponse : Response c.saddle :=
  systemResponse c.s.y c.s.st c.cuts d.curvature c.hyp
    c.active.ipm.1.tau_pos.le c.active.ipm.1.c_nonneg

-- Sketch: Apply the exact local block equation theorem.
theorem callResponse_spec :
    ∀ r v, c.saddle.Dom r → ∀ i, c.saddle.IsBlockResponse r v i (callResponse c r v i) :=
  systemResponse_spec_with c.s.y c.s.st c.cuts d.curvature c.hyp
    c.active.ipm.1.tau_pos.le c.active.ipm.1.c_nonneg

-- Sketch: The reachable-state invariant gives the trimmed state
-- and its sparse initial budget directly.
theorem call_initial :
    ∃ rs vs, c.saddle.IsSolution rs vs ∧ Initial c.saddle rs vs (initialBound c) :=
  sparse_initial_budget_with d.curvature d.connected d.edges d.eps_pos d.eps_le
    c.trimmedInv
    c.cuts c.quality c.reply.property c.params c.valid c.hyp _ _ _

-- Sketch: The trim cost comprises nonnegative cost and linear parts.
theorem baseCost_le :
    c.s.st.tau * I.totalCost (I.loadOf c.trimmed.X) ≤ baseCost c := by
  have ht := c.trimmedInv
  have hnn : 0 ≤ ∑ i, c.s.st.c i * c.trimmed.X i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (ht.stage.c_nonneg i) (ht.pos i).le
  have hg := ht.cost
  unfold BlockInstance.Gval at hg
  change c.s.st.tau * I.totalCost (I.loadOf c.trimmed.X) +
    ∑ i, c.s.st.c i * c.trimmed.X i ≤ 200 * I.m / d.ε at hg
  unfold baseCost
  linarith only [hg, hnn]

-- Sketch: All factors in the inverse radius are positive.
theorem callRadius_pos : 0 < callRadius c := by
  have hh := c.hyp.h_pos
  have hα := c.hyp.α_pos
  have hL := zero_lt_one.trans_le d.curvature.1
  unfold callRadius Local.radius progressBound
  positivity

-- Sketch: The relative gradient modulus and baseline cost are nonnegative.
theorem callLip_nonneg : 0 ≤ callLip c := by
  have hα := c.hyp.α_pos
  have hL := zero_lt_one.trans_le d.curvature.1
  have he := d.eps_pos
  unfold callLip Local.lip Local.modulus Local.growth progressBound baseCost
  positivity

-- Sketch: The cost growth and coordinate ratios follow from the pairing
-- estimate for the exact regularized saddle solution.
theorem call_local {rs vs} (hsol : c.saddle.IsSolution rs vs)
    (hu : Initial c.saddle rs vs (initialBound c))
    (r : Fin c.saddle.N → ℝ) (hr : c.saddle.Dom r)
    (hclose : ∀ j, |r j - rs j| ≤ callRadius c) (δ : ℝ)
    (hd : ∀ j, |r j - rs j| ≤ δ) (j : Fin c.saddle.N) :
    |c.saddle.F r j - c.saddle.F rs j| ≤ callLip c * δ := by
  have hp := solution_progress_with c.s.y c.s.st c.cuts c.hyp c.active.ipm.1.tau_pos.le hsol hu
  have hα := c.hyp.α_pos
  have hb : 0 ≤ progressBound c := by unfold progressBound; positivity
  have hε := d.eps_pos
  have hg : 0 ≤ baseCost c := by unfold baseCost; positivity
  exact Local.F_local_with d.curvature c.active.ipm.1.tau_pos c.hyp hb hg (baseCost_le c)
    hsol.1 hp r hr hclose δ hd j

-- Sketch: The solution budget supplies nonnegativity of the common cap.
theorem initialBound_one : 1 ≤ initialBound c := by
  obtain ⟨_, _, _, h⟩ := call_initial c
  exact h.one_le

-- Sketch: Apply the generic chosen precision law to the current call.
theorem callPlan_budget (k : ℕ) :
    TrialBudget c.saddle (initialBound c) (2 * overlap + 1) k (priceBound (initialBound c))
      (callRadius c) (callLip c) c.params.eta (callPlan c k).gap (callPlan c k).error
      (k * (2 * overlap + 1)) (callPlan c k).D (callPlan c k).K := by
  have hU : 0 ≤ initialBound c := by linarith [initialBound_one c]
  have hY : 0 ≤ priceBound (initialBound c) := by unfold priceBound responseBound cutoff; positivity
  exact plan_budget c.saddle _ hY (callRadius_pos c) c.valid.eta_pos (callLip_nonneg c) (by positivity)

end BlockFlow.Ipm.Nonlinear.Refine
