import BlockFlow.Ipm.Driver.RefineWork
import BlockFlow.Ipm.Driver.HierarchyWork

/-!
# Building and updating throughout the changing-weight IPM

The overlap at each call adds one logarithm to the linear input
scan. Thus all scalar fees of these two components across an IPM
path need only a third power of the logarithm.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle
  BlockFlow.Ipm.PriceRep BlockFlow.Algo

variable {I : BlockInstance}

-- Sketch: There are at most m nonempty groups, and the block map
-- is a bijection. Absorb the fixed initialization charge into m.
theorem frameCost_le (hm : 1 ≤ (I.m : ℝ)) (hb : Function.Bijective I.block)
    (d : ℕ) : 2 * frameCost I d ≤ 1000 * (I.n + I.m) * (d + 1) := by
  have hj : I.J ≤ I.m := by simpa using Fintype.card_le_of_surjective I.group I.group_nonempty
  have hk : I.J = I.K := by simpa using Fintype.card_congr (Equiv.ofBijective I.block hb)
  have hm' : 1 ≤ I.m := by exact_mod_cast hm
  unfold frameCost
  nlinarith [Nat.zero_le (d * I.n), Nat.zero_le (d * I.m)]

/-- The per-action scalar budget for trim, construction,
all solver trials and the final update. -/
noncomputable def LinearProblem.refinementAllowance (d : LinearProblem I) (a hCost : ℕ) : ℝ :=
  coreActionBudget d.R (cutQuality d.R a) d.L d.ε (cutOverlap d.R) hCost a
    (cutDegree a) I + 2 * frameCost I (cutOverlap d.R)

-- Sketch: The chosen call uses precisely the stated overlap. Add the
-- two deterministic frame charges to the existing trim and solver bound.
theorem LinearProblem.prepared_refinement_le (d : LinearProblem I)
    (hsize : (I.n + I.m : ℝ) ≤ d.R) (a hCost : ℕ)
    {phase : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase r s)
    {lam : Fin I.J → ℝ} (hlam : TrimOK s lam)
    (cuts : List (Finset (Fin (I.n + I.m))))
    (hcuts : Gen.CutCoords.SparseGuarantee (splitGraph I.G)
      (splitWeights I (trimState s lam).X) cuts (cutQuality d.R a) (cutOverlap d.R)) :
    let c := prepareLinearCall d.curvature d.edges d.eps_pos d.eps_le d.w d.linear
      d.singleton hs hlam cuts (by linarith [cutQuality_one d.R a]) hcuts
    3120 * (I.m : ℝ) * scaleBits d.R + (c.refineCost (chosenRetries d.R a) hCost : ℝ) ≤
      d.refinementAllowance a hCost := by
  intro c
  have hh := d.prepared_hierarchy_core_le hsize a hCost hs hlam cuts hcuts
  have ho : c.overlap = cutOverlap d.R := rfl
  rw [LinearCallInput.refineCost, ho, refinementAllowance]
  push_cast
  rw [add_comm (2 * _), ← add_assoc]
  exact add_le_add hh le_rfl

-- Sketch: Each frame costs a linear scan times overlap. Multiply by
-- the uniform schedule bound and collect the three logarithms.
theorem LinearProblem.frames_le (d : LinearProblem I) :
    (actionLimit d.schedule : ℝ) * (2 * frameCost I (cutOverlap d.R)) ≤
      452000000 * (I.n + (I.m : ℝ)) * (scaleBits d.R : ℝ) ^ 3 := by
  have ho : (cutOverlap d.R : ℝ) + 1 ≤ 113 * (scaleBits d.R : ℝ) := by
    exact_mod_cast (show cutOverlap d.R + 1 ≤ 113 * scaleBits d.R by
      have := cutOverlap_le d.data.two_le
      have := scaleBits_pos d.data.two_le
      omega)
  have hf : 2 * (frameCost I (cutOverlap d.R) : ℝ) ≤
      1000 * (I.n + (I.m : ℝ)) * ((cutOverlap d.R : ℝ) + 1) := by
    exact_mod_cast frameCost_le d.edges d.singleton (cutOverlap d.R)
  have ha : (actionLimit d.schedule : ℝ) ≤ 4000 * (scaleBits d.R : ℝ) ^ 2 :=
    actionLimit_logSquare d.data.two_le
  refine (mul_le_mul ha (hf.trans (mul_le_mul_of_nonneg_left ho (by positivity)))
    (by positivity) (by positivity)).trans_eq ?_
  ring

end BlockFlow.Ipm.Driver
