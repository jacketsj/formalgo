import BlockFlow.Impl.Finite.TrimmedCall
import BlockFlow.Impl.Finite.WorkEnvelope

/-!
# Size of a prepared finite solve after trimming

Use the true sparse dimension in the leading term. The coarse
dyadic estimates are used only for the logarithmic search counts.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle
open BlockFlow.Gen.Curvature BlockFlow.Ipm.PriceRep BlockFlow.Impl BlockFlow.Rbcd
open BlockFlow.Rbcd.Budget BlockFlow.Algo BlockFlow.Approx.Level

variable {I : BlockInstance} (d : LinearProblem I) {t : IpmState I} {hτ : 0 ≤ t.st.tau}
variable (c : TrimmedCallInput t d.w d.L d.ε hτ)

-- Sketch: Count the numbered primal and price coordinates.
theorem trimmed_dimension :
    (c.saddle.N : ℝ) + c.saddle.p = refineDimension I c.cuts.length := by
  rw [refineDimension_eq]
  change ((I.m + (I.m + I.J) : ℕ) : ℝ) + ((c.cuts.length + I.J : ℕ) : ℝ) = _
  push_cast
  ring

-- Sketch: The size contract supplies U and the mass estimate.
-- The leading bound retains the actual overlap and condition number.
theorem trimmed_iterations {k : ℕ} (hs : (trimmedProgram d c k).Sized)
    (hp : ParameterSizes c.params (dyadicScale d.R) k)
    (he : c.params.ell = refinementLog I.m (refineDimension I c.cuts.length))
    (sz : (I.n + I.m : ℝ) ≤ d.R) (ho : (c.overlap : ℝ) ≤ dyadicScale d.R ^ k) :
    TrialCaps c.plan d.R k ∧
    (c.plan.K : ℝ) ≤ iterationConstant k * (I.n + I.m) *
      ((c.overlap : ℝ) + 1) ^ 2 * (c.quality + 1) *
        (d.L / Real.sqrt d.ε) * (scaleBits d.R : ℝ) ^ 5 := by
  let p := c.params
  let mass := 2 * c.overlap + 1
  let U := refinementU I c.cuts.length p (2 * c.overlap + 1)
  let a : ScalarData c.saddle := scalarData_num t.X t.y t.st d.w c.cuts c.hyp hτ
  have hR := d.data.two_le
  have hm := d.data.edges_le.trans (le_dyadicScale d.R)
  have hU : 1 ≤ U := hs.positive
  have hu : U ≤ dyadicScale d.R ^ (k + 20) := hs.upper
  have hn : (c.saddle.N : ℝ) + c.saddle.p ≤ U := hs.dimension
  have hq : (c.saddle.p : ℝ) + c.saddle.q ≤ U := by
    rw [show c.saddle.q = c.saddle.N from represented_block_count c.data_rep, add_comm]
    exact hn
  have hmass : (mass : ℝ) ≤ dyadicScale d.R ^ (k + 2) := hs.sparse
  refine ⟨scalarPlan_caps a hR (Nat.cast_nonneg _) hm hU hu hn hq hmass hp rfl rfl, ?_⟩
  have hN := refineDimension_power hR sz ho c.cuts c.sparse.overlap c.sparse.nonempty
  have hell : 1 ≤ p.ell := by unfold p; linarith [hp.ell_lower]
  have hellLog : p.ell ≤ ((k : ℝ) + 115) * scaleBits d.R := by
    unfold p
    rw [he]
    exact_mod_cast refinementLog_le_scale hR hm hN
  have hUsharp : U ≤ (19 * (c.overlap : ℝ) + 1200 * p.ell + 25) * (I.n + I.m) :=
    refinementU_le_size c.cuts c.sparse.overlap c.sparse.nonempty p (by linarith)
  have hα : p.alpha ≤ 8 * (c.quality + 1) * (d.L / Real.sqrt d.ε) :=
    c.params_valid.alpha_hi.trans_eq (by ring)
  refine leading_iteration_nearlinear (by linarith : 0 ≤ U) (by positivity)
    (Nat.cast_nonneg _) c.quality_nonneg (by linarith [d.curvature.1])
    d.eps_pos hell hellLog hUsharp (by unfold p; linarith [hp.alpha_lower]) hα ?_
  have hK := scalarPlan_K_le a hR (Nat.cast_nonneg _) hm hU hu hn hmass hp rfl rfl
  change ((scalarPlan a U mass p.eta (1 / (p.alpha * p.h))
    ((I.m + 1) / (p.alpha * p.h))).K : ℝ) ≤ _
  unfold mass at hK
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hK

end BlockFlow.Impl.Finite
