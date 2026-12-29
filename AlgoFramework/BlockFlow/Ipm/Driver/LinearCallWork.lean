import BlockFlow.Ipm.Driver.LinearCallSize
import BlockFlow.Ipm.Driver.SolveCostSize

/-!
# L5: work of the actual prepared linear solver call

Paper §5.2. The prepared input carries the verified builder
representation and cut support. These certify the true sparse
row and column scan bounds used by solveM_within. Its numerical
bound is near-linear after the instance-specific plan sizing.
The scalar fee parameter hCost remains abstract for the compiler.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle
open BlockFlow.Ipm.PriceRep BlockFlow.Rbcd BlockFlow.Impl BlockFlow.Algo BlockFlow.Spec Engine

variable {I : BlockInstance}

/-- Solver-only charged budget of a prepared linear call. -/
noncomputable def LinearCallInput.solveCost {s : IpmState I} {w : Fin I.J → ℝ} {L ε : ℝ}
    {hτ : 0 ≤ s.st.tau} (c : LinearCallInput s w L ε hτ) (retries hCost : ℕ) : ℕ :=
  sparseSolveCost c.saddle c.plan retries hCost (2 * c.overlap + 1)

/-- Each supported tape of a prepared call fits its solver-only
charged budget. -/
-- Sketch: The cut support bound transfers to the explicitly numbered
-- system. Use the representation and exact tape length in solveM_tape_within.
theorem linearCall_solve_within {s : IpmState I} {w : Fin I.J → ℝ} {L ε : ℝ}
    {hτ : 0 ≤ s.st.tau} (c : LinearCallInput s w L ε hτ)
    (cf : FCoefs ℝ c.saddle.N) (retries hCost : ℕ)
    {gs : List c.plan.Trial} (hgs : gs ∈ (c.plan.tape retries).support) :
    (solveM c.saddle c.data cf c.params.h c.plan.η c.plan.B' c.plan.Bcut c.plan.D
      c.plan.nUp c.plan.nDown c.plan.nBis c.plan.K gs).Within (opFee hCost)
      (c.solveCost retries hCost) := by
  have hrow := system_rowSupport s.y s.st c.hyp hτ c.sparse.overlap
  have he : c.saddle.RowSupport (2 * c.overlap + 1) := hrow.reindexE
    ((Fintype.equivFin I.Coord).symm.trans (numC I))
    ((Fintype.equivFin (Fin c.cuts.length ⊕ Fin I.J)).symm.trans (numP I c.cuts.length))
    ((Fintype.equivFin (Fin I.m ⊕ Fin I.m ⊕ Fin I.K)).symm.trans (numB I))
  exact solveM_tape_within c.saddle c.data c.data_rep he cf c.params.h c.plan retries hCost hgs

/-- The actual prepared call's verified solver budget satisfies
the explicit near-linear operation estimate for the entire retry tape. -/
-- Sketch: Reuse the exact plan caps, leading K bound and sparse U
-- estimate. The represented singleton blocks give the sampler
-- dimension bound. Apply sparseSolveCost_nearlinear.
theorem preparedLinearCall_cost_le {f0 : Fin I.m → ℝ} {L ε δ R q : ℝ} {k overlap : ℕ}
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
    (hqB : q ≤ dyadicScale R ^ k) (hOB : (overlap : ℝ) ≤ dyadicScale R ^ k)
    (retries hCost : ℕ) :
    let c := prepareLinearCall hcurv hm hε0 hε1 w hlin hb hs hlam cuts hq hcuts
    (c.solveCost retries hCost : ℝ) ≤
      solveCostConstant k * retries * ((hCost : ℝ) + 1) * (I.n + I.m) *
        ((overlap : ℝ) + 1) ^ 3 * (q + 1) * (L / Real.sqrt ε) *
        (scaleBits R : ℝ) ^ 6 := by
  let c := prepareLinearCall hcurv hm hε0 hε1 w hlin hb hs hlam cuts hq hcuts
  let S := c.saddle
  let B := dyadicScale R
  let N := refineDimension I cuts.length
  let U := refinementU I cuts.length c.params (2 * overlap + 1)
  have hB : 2 ≤ B := h.two_le.trans (le_dyadicScale R)
  have hB0 : 0 < B := by linarith
  have hmB := h.edges_le.trans (le_dyadicScale R)
  have hNB : N ≤ B ^ (k + 4) :=
    refineDimension_power h.two_le hsize hOB cuts hcuts.overlap hcuts.nonempty
  have hN0 : 0 ≤ N := by unfold N refineDimension; positivity
  have hellLog : c.params.ell ≤ ((k : ℝ) + 115) * scaleBits R := by
    change (refinementLog I.m N : ℝ) ≤ _
    exact_mod_cast refinementLog_le_scale h.two_le hmB hNB
  have hellB : c.params.ell ≤ B ^ (k + 8) := refinementLog_power h.two_le hmB hNB
  have hell0 : 0 ≤ c.params.ell := by change 0 ≤ (refinementLog I.m N : ℝ); positivity
  have hell1 : 1 ≤ c.params.ell := by
    change 1 ≤ (refinementLog I.m N : ℝ)
    linarith [(refinementLog_bounds (Nat.cast_nonneg I.m) hN0).1]
  have hU : 1 ≤ U := refinementU_ge_one I hm cuts.length hell0 (by positivity)
  have hUB : U ≤ B ^ (k + 20) :=
    refinementU_power h.two_le hsize hOB cuts hcuts.overlap hcuts.nonempty c.params hell0 hellB
  have hUN : N ≤ U := by
    unfold U refinementU
    change N ≤ N + 1200 * I.m * c.params.ell + 9 * I.m * (2 * (overlap : ℝ) + 1) + 12 * I.m
    have h1 : 0 ≤ 1200 * I.m * c.params.ell := by positivity
    have h2 : 0 ≤ 9 * I.m * (2 * (overlap : ℝ) + 1) := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) I.m]
  have hdim : (S.N : ℝ) + S.p ≤ U := by
    suffices he : (S.N : ℝ) + S.p = N from he.le.trans hUN
    rw [show N = 2 * (I.m : ℝ) + 2 * I.J + cuts.length from refineDimension_eq _ _]
    change ((I.m + (I.m + I.J) : ℕ) : ℝ) + ((cuts.length + I.J : ℕ) : ℝ) = _
    push_cast
    ring
  have hQ : S.q = S.N := represented_block_count c.data_rep
  have hdrawdim : (S.p : ℝ) + S.q ≤ U := by rw [hQ, add_comm]; exact hdim
  have hU0 := refinementU_le_size cuts hcuts.overlap hcuts.nonempty c.params hell0
  have hcoef : 19 * (overlap : ℝ) + 1200 * c.params.ell + 25 ≤
      1244 * ((overlap : ℝ) + 1) * c.params.ell := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) overlap) (sub_nonneg.mpr hell1)]
  have hUsharp : U ≤ 1244 * (I.n + I.m) * ((overlap : ℝ) + 1) *
      ((k : ℝ) + 115) * scaleBits R := calc
    _ ≤ (19 * (overlap : ℝ) + 1200 * c.params.ell + 25) * (I.n + I.m) := hU0
    _ ≤ (1244 * ((overlap : ℝ) + 1) * c.params.ell) * (I.n + I.m) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = 1244 * (I.n + I.m) * ((overlap : ℝ) + 1) * c.params.ell := by ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hellLog
        (show 0 ≤ 1244 * (I.n + I.m : ℝ) * ((overlap : ℝ) + 1) by positivity)
      nlinarith only [hh]
  have hPlan := preparedLinearCall_size_bounds hcurv hm hε0 hε1 h hsize w hlin hb hs hlam
    cuts hq hcuts hqB hOB
  change (sparseSolveCost S c.plan retries hCost (2 * overlap + 1) : ℝ) ≤ _
  exact sparseSolveCost_nearlinear h.two_le hU hUB hdim hdrawdim hQ.le hPlan.1
    (by linarith [Nat.cast_nonneg (α := ℝ) I.n]) hq hcurv.1 hε0 hε1 hUsharp hPlan.2

end BlockFlow.Ipm.Driver
