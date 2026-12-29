import BlockFlow.Ipm.Driver.LinearCall
import BlockFlow.Ipm.Driver.LeadingWork

/-!
# L5/L6: sizes of the actual prepared linear call

Paper §5.2 and §6. At every reachable active state, the scheduled
Γ and sparse cut oracle discharge the numerical size hypotheses.
The actual chosen parameter, sysE dimensions and scalar plan
then satisfy the logarithmic cap bounds and the near-linear
leading K estimate. The caller supplies a fixed polynomial
exponent for the oracle's quality and overlap.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle
open BlockFlow.Ipm.PriceRep BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Impl BlockFlow.Algo

variable {I : BlockInstance}

/-- The actual input scale dominates the total graph size. -/
-- Sketch: Select the graph-size arm of the defining maxima.
theorem input_graphSize_le_R (I : BlockInstance) (f0 : Fin I.m → ℝ) (L ε δ : ℝ) :
    (I.n + I.m : ℝ) ≤ max 2 (I.R f0 L ε δ) := by
  unfold BlockInstance.R
  exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _)))

/-- A prepared linear solve has logarithmic local caps and the explicit
near-linear leading iteration bound. -/
-- Sketch: Use the active Γ and DataBounds to instantiate ParameterSizes;
-- bound the dimension using cut overlap. Since the load blocks are
-- singleton, the additional sampler dimension is also ≤U. The scalar
-- data on sysE have exactly the chosen h and μ. Apply TrialCaps and
-- combine the sharp leading K estimate with LeadingWork.
theorem linearPlan_size_bounds {f0 : Fin I.m → ℝ} {L ε δ R q : ℝ} {k overlap : ℕ}
    (hcurv : CurvatureBound L I.totalCost) (hm : 1 ≤ (I.m : ℝ))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (h : DataBounds I f0 L ε δ R) (hsize : (I.n + I.m : ℝ) ≤ R)
    (w : Fin I.J → ℝ) (hb : Function.Bijective I.block)
    {phase : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε phase r s)
    (lam : Fin I.J → ℝ) (cuts : List (Finset (Fin (I.n + I.m)))) (hq : 0 ≤ q)
    (hcuts : Gen.CutCoords.SparseGuarantee (splitGraph I.G)
      (splitWeights I (trimState s lam).X) cuts q overlap)
    (hqB : q ≤ dyadicScale R ^ k) (hOB : (overlap : ℝ) ≤ dyadicScale R ^ k)
    (p : RefineParameters)
    (hchosen : p = chosenRefineParameters I.m (trimState s lam).Γ L ε q
      (refineDimension I cuts.length))
    (hyp : Hyp I (trimState s lam).X cuts (fun _ => w) p.h p.alpha p.mu) :
    let plan := linearPlan (trimState s lam) w cuts p overlap hyp hs.ipm.1.tau_pos.le
    TrialCaps plan R k ∧
      (plan.K : ℝ) ≤ iterationConstant k * (I.n + I.m) * ((overlap : ℝ) + 1) ^ 2 *
        (q + 1) * (L / Real.sqrt ε) * (scaleBits R : ℝ) ^ 5 := by
  let B := dyadicScale R
  let t := trimState s lam
  let N := refineDimension I cuts.length
  let mass : ℕ := 2 * overlap + 1
  let U := refinementU I cuts.length p (2 * overlap + 1)
  let S := sysE I t.X t.y t.st w cuts hyp hs.ipm.1.tau_pos.le
  let a : ScalarData S := scalarData_num t.X t.y t.st w cuts hyp hs.ipm.1.tau_pos.le
  have hB : 2 ≤ B := h.two_le.trans (le_dyadicScale R)
  have hB0 : 0 < B := by linarith
  have hData := h.mono (le_dyadicScale R)
  have hΓ := active_trimmed_gamma_bounds h.two_le hm hs lam
  have hN0 : 0 ≤ N := by unfold N refineDimension; positivity
  have hNB : N ≤ B ^ (k + 4) :=
    refineDimension_power h.two_le hsize hOB cuts hcuts.overlap hcuts.nonempty
  have hp : ParameterSizes p B k := by
    rw [hchosen]
    exact chosen_parameter_sizes h.two_le hm hData.edges_le hΓ.1 hΓ.2 hcurv.1 hData.curvature_le
      hε0 hε1 hData.inv_eps_le hq hqB hN0 hNB
  have hpValid : p.Valid I.m t.Γ L ε q N := by
    rw [hchosen]
    exact chosen_refine_parameters_valid (by linarith) (by
      exact lt_of_lt_of_le (by positivity : 0 < 1 / B ^ 169) hΓ.1) hcurv.1 hε0 hq hN0
  have hell0 : 0 ≤ p.ell := by linarith [hp.ell_lower]
  have hellLog : p.ell ≤ ((k : ℝ) + 115) * scaleBits R := by
    rw [hchosen]
    change (refinementLog I.m N : ℝ) ≤ _
    exact_mod_cast refinementLog_le_scale h.two_le hData.edges_le hNB
  have hU : 1 ≤ U := refinementU_ge_one I hm cuts.length hell0 (by positivity)
  have hUB : U ≤ B ^ (k + 20) :=
    refinementU_power h.two_le hsize hOB cuts hcuts.overlap hcuts.nonempty p hell0 hp.ell_upper
  have hUN : N ≤ U := by
    unfold U refinementU
    change N ≤ N + 1200 * I.m * p.ell + 9 * I.m * (2 * (overlap : ℝ) + 1) + 12 * I.m
    have h1 : 0 ≤ 1200 * I.m * p.ell := by positivity
    have h2 : 0 ≤ 9 * I.m * (2 * (overlap : ℝ) + 1) := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) I.m]
  have hdimEq : (S.N : ℝ) + S.p = N := by
    rw [show N = 2 * (I.m : ℝ) + 2 * I.J + cuts.length from refineDimension_eq _ _]
    change ((I.m + (I.m + I.J) : ℕ) : ℝ) + ((cuts.length + I.J : ℕ) : ℝ) = _
    push_cast
    ring
  have hdim : (S.N : ℝ) + S.p ≤ U := hdimEq.le.trans hUN
  have hBlocks : I.J = I.K := by simpa using Fintype.card_congr (Equiv.ofBijective I.block hb)
  have hQdim : S.q = S.N := by
    change I.m + (I.m + I.K) = I.m + (I.m + I.J)
    rw [hBlocks]
  have hdrawdim : (S.p : ℝ) + S.q ≤ U := by rw [hQdim, add_comm]; exact hdim
  have hmass : (mass : ℝ) ≤ B ^ (k + 2) := by
    unfold mass
    push_cast
    exact sparse_rowMass_power hB hOB
  have hCaps := scalarPlan_caps a h.two_le (Nat.cast_nonneg I.m) hData.edges_le hU hUB
    hdim hdrawdim hmass hp rfl rfl
  have hK := scalarPlan_K_le a h.two_le (Nat.cast_nonneg I.m) hData.edges_le hU hUB
    hdim hmass hp rfl rfl
  have hUsharp : U ≤ (19 * (overlap : ℝ) + 1200 * p.ell + 25) * (I.n + I.m) :=
    refinementU_le_size cuts hcuts.overlap hcuts.nonempty p hell0
  have haUpper : p.alpha ≤ 8 * (q + 1) * (L / Real.sqrt ε) := hpValid.alpha_hi.trans_eq (by ring)
  have hK' : ((linearPlan t w cuts p overlap hyp hs.ipm.1.tau_pos.le).K : ℝ) ≤
      20000 * rate U (2 * (overlap : ℝ) + 1) * p.alpha * p.ell ^ 3 *
        ((24 * k + 1106) * scaleBits R : ℕ) := by
    change ((scalarPlan a U mass p.eta (1 / (p.alpha * p.h))
      ((I.m + 1) / (p.alpha * p.h))).K : ℝ) ≤ _
    unfold mass at hK
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hK
  exact ⟨hCaps, leading_iteration_nearlinear (by linarith : 0 ≤ U)
    (by positivity) (Nat.cast_nonneg overlap) hq (by linarith [hcurv.1]) hε0
    (by linarith [hp.ell_lower]) hellLog hUsharp (by linarith [hp.alpha_lower]) haUpper hK'⟩

/-- The actual mathematical input constructor of the linear refinement
selects a plan satisfying the preceding size estimates. -/
-- Sketch: Its parameters are definitionally the chosenRefineParameters;
-- apply linearPlan_size_bounds.
theorem preparedLinearCall_size_bounds {f0 : Fin I.m → ℝ} {L ε δ R q : ℝ} {k overlap : ℕ}
    (hcurv : CurvatureBound L I.totalCost) (hm : 1 ≤ (I.m : ℝ))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (h : DataBounds I f0 L ε δ R) (hsize : (I.n + I.m : ℝ) ≤ R)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w) (hb : Function.Bijective I.block)
    {phase : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε phase r s)
    {lam : Fin I.J → ℝ} (hlam : TrimOK s lam)
    (cuts : List (Finset (Fin (I.n + I.m)))) (hq : 0 ≤ q)
    (hcuts : Gen.CutCoords.SparseGuarantee (splitGraph I.G)
      (splitWeights I (trimState s lam).X) cuts q overlap)
    (hqB : q ≤ dyadicScale R ^ k) (hOB : (overlap : ℝ) ≤ dyadicScale R ^ k) :
    let c := prepareLinearCall hcurv hm hε0 hε1 w hlin hb hs hlam cuts hq hcuts
    TrialCaps c.plan R k ∧
      (c.plan.K : ℝ) ≤ iterationConstant k * (I.n + I.m) * ((overlap : ℝ) + 1) ^ 2 *
        (q + 1) * (L / Real.sqrt ε) * (scaleBits R : ℝ) ^ 5 := by
  let c := prepareLinearCall hcurv hm hε0 hε1 w hlin hb hs hlam cuts hq hcuts
  exact linearPlan_size_bounds hcurv hm hε0 hε1 h hsize w hb hs lam cuts hq hcuts hqB hOB
    c.params rfl c.hyp

end BlockFlow.Ipm.Driver
