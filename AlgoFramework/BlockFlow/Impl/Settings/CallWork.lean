import BlockFlow.Impl.Settings.Prepared
import BlockFlow.Ipm.Driver.LinearCallWork

/-!
# Work bounds for represented valid refinement parameters

The leading iteration estimate depends on the A3c size bounds
and the unchanged logarithmic conditioning factor. Establish the
trial-cap and solver-fee estimates for a prepared call with any
such parameters, sharing the sparse dimension estimates.
-/

namespace BlockFlow.Impl.Settings

open Engine BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle
open BlockFlow.Gen.Curvature BlockFlow.Ipm.PriceRep BlockFlow.Rbcd BlockFlow.Rbcd.Budget
open BlockFlow.Impl BlockFlow.Algo

variable {I : BlockInstance}

/-- A valid prepared call with the standard size and logarithm estimates
has the same trial caps and scalar allowance as the old chosen call. -/
-- Sketch: Bound the sparse primal and price dimensions by U, then apply
-- the general scalar plan-cap and leading iteration estimates. The shared
-- sharp linear bound on U also pays the represented solver scans.
theorem call_work {f0 : Fin I.m → ℝ} {L ε δ R : ℝ} {k : ℕ}
    (hcurv : CurvatureBound L I.totalCost) (hm : 1 ≤ (I.m : ℝ))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (h : DataBounds I f0 L ε δ R) (hsize : (I.n + I.m : ℝ) ≤ R)
    {s : IpmState I} {w : Fin I.J → ℝ} {hτ : 0 ≤ s.st.tau}
    (c : LinearCallInput s w L ε hτ)
    (hoB : (c.overlap : ℝ) ≤ dyadicScale R ^ k)
    (hp : ParameterSizes c.params (dyadicScale R) k)
    (he : c.params.ell = refinementLog I.m (refineDimension I c.cuts.length))
    (retries hCost : ℕ) :
    TrialCaps c.plan R k ∧
      (c.solveCost retries hCost : ℝ) ≤
        solveCostConstant k * retries * ((hCost : ℝ) + 1) * (I.n + I.m) *
          ((c.overlap : ℝ) + 1) ^ 3 * (c.quality + 1) * (L / Real.sqrt ε) *
          (scaleBits R : ℝ) ^ 6 := by
  let B := dyadicScale R
  let p := c.params
  let N := refineDimension I c.cuts.length
  let mass := 2 * c.overlap + 1
  let t := trimState s c.lam
  let U := refinementU I c.cuts.length p (2 * c.overlap + 1)
  let S := c.saddle
  let a : ScalarData S := scalarData_num t.X t.y t.st w c.cuts c.hyp hτ
  have hB : 2 ≤ B := h.two_le.trans (le_dyadicScale R)
  have hData := h.mono (le_dyadicScale R)
  have hNB : N ≤ B ^ (k + 4) := refineDimension_power h.two_le hsize hoB
    c.cuts c.sparse.overlap c.sparse.nonempty
  have hell0 : 0 ≤ p.ell := by linarith [hp.ell_lower]
  have hell1 : 1 ≤ p.ell := by linarith [hp.ell_lower]
  have hellLog : p.ell ≤ ((k : ℝ) + 115) * scaleBits R := by
    change c.params.ell ≤ _
    rw [he]
    exact_mod_cast refinementLog_le_scale h.two_le hData.edges_le hNB
  have hU : 1 ≤ U := refinementU_ge_one I hm c.cuts.length hell0 (by positivity)
  have hUB : U ≤ B ^ (k + 20) := refinementU_power h.two_le hsize hoB
    c.cuts c.sparse.overlap c.sparse.nonempty p hell0 hp.ell_upper
  have hUN : N ≤ U := by
    unfold U refinementU
    change N ≤ N + 1200 * I.m * p.ell + 9 * I.m * (2 * (c.overlap : ℝ) + 1) + 12 * I.m
    have h₁ : 0 ≤ 1200 * I.m * p.ell := by positivity
    have h₂ : 0 ≤ 9 * I.m * (2 * (c.overlap : ℝ) + 1) := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) I.m]
  have hdimEq : (S.N : ℝ) + S.p = N := by
    rw [show N = 2 * (I.m : ℝ) + 2 * I.J + c.cuts.length from refineDimension_eq _ _]
    change ((I.m + (I.m + I.J) : ℕ) : ℝ) + ((c.cuts.length + I.J : ℕ) : ℝ) = _
    push_cast
    ring
  have hdim := hdimEq.le.trans hUN
  have hQ : S.q = S.N := represented_block_count c.data_rep
  have hdrawdim : (S.p : ℝ) + S.q ≤ U := by rw [hQ, add_comm]; exact hdim
  have hmass : (mass : ℝ) ≤ B ^ (k + 2) := by
    unfold mass
    push_cast
    exact sparse_rowMass_power hB hoB
  have hCaps := scalarPlan_caps a h.two_le (Nat.cast_nonneg I.m) hData.edges_le hU hUB
    hdim hdrawdim hmass hp rfl rfl
  have hK := scalarPlan_K_le a h.two_le (Nat.cast_nonneg I.m) hData.edges_le hU hUB
    hdim hmass hp rfl rfl
  have hUsharp : U ≤ (19 * (c.overlap : ℝ) + 1200 * p.ell + 25) * (I.n + I.m) :=
    refinementU_le_size c.cuts c.sparse.overlap c.sparse.nonempty p hell0
  have haUpper : p.alpha ≤ 8 * (c.quality + 1) * (L / Real.sqrt ε) :=
    c.params_valid.alpha_hi.trans_eq (by ring)
  have hK' : (c.plan.K : ℝ) ≤
      20000 * rate U (2 * (c.overlap : ℝ) + 1) * p.alpha * p.ell ^ 3 *
        ((24 * k + 1106) * scaleBits R : ℕ) := by
    change ((scalarPlan a U mass p.eta (1 / (p.alpha * p.h))
      ((I.m + 1) / (p.alpha * p.h))).K : ℝ) ≤ _
    unfold mass at hK
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hK
  have hleading := leading_iteration_nearlinear (by linarith : 0 ≤ U)
    (by positivity) (Nat.cast_nonneg c.overlap) c.quality_nonneg
    (by linarith [hcurv.1]) hε0 (by linarith [hp.ell_lower]) hellLog hUsharp
    (by linarith [hp.alpha_lower]) haUpper hK'
  have hcoef : 19 * (c.overlap : ℝ) + 1200 * p.ell + 25 ≤
      1244 * ((c.overlap : ℝ) + 1) * p.ell := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c.overlap) (sub_nonneg.mpr hell1)]
  have hUleading : U ≤ 1244 * (I.n + I.m) * ((c.overlap : ℝ) + 1) *
      ((k : ℝ) + 115) * scaleBits R := calc
    _ ≤ (19 * (c.overlap : ℝ) + 1200 * p.ell + 25) * (I.n + I.m) := hUsharp
    _ ≤ (1244 * ((c.overlap : ℝ) + 1) * p.ell) * (I.n + I.m) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = 1244 * (I.n + I.m) * ((c.overlap : ℝ) + 1) * p.ell := by ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hellLog
        (show 0 ≤ 1244 * (I.n + I.m : ℝ) * ((c.overlap : ℝ) + 1) by positivity)
      nlinarith only [hh]
  refine ⟨hCaps, ?_⟩
  change (sparseSolveCost S c.plan retries hCost mass : ℝ) ≤ _
  exact sparseSolveCost_nearlinear h.two_le hU hUB hdim hdrawdim hQ.le hCaps
    (by linarith [Nat.cast_nonneg (α := ℝ) I.n]) c.quality_nonneg hcurv.1 hε0 hε1
    hUleading hleading

end BlockFlow.Impl.Settings
