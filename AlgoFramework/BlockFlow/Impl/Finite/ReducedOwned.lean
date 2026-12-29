import BlockFlow.Impl.Finite.OwnedAnswers
import BlockFlow.Impl.Finite.TrimmedKernel
import BlockFlow.Impl.Finite.ReducedWork

/-!
# The owned numerical solver on the post-trim data

The same natural-flag program has a near-linear traversal bound,
the public fair-tape length, and the progress and residual margins
required for the represented point update.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Ipm.Driver
open BlockFlow.Ipm.Driver.LinearProblem BlockFlow.Ipm.Loop BlockFlow.Ipm.PriceRep
open BlockFlow.Approx.Level BlockFlow.Impl.Settings BlockFlow.Impl.Online
open BlockFlow.Algo

variable {I : BlockInstance} (d : LinearProblem I)
variable {phase : Phase} {r : ℕ} {s t : IpmState I}
variable (hJ : I.J = I.m) (hL : d.L = 1) (hε : d.ε = 1)
variable (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase r s)
variable (ht : TrimmedInv (costGrad I.totalCost) d.ε t) (hΓ : t.Γ = 5*s.Γ)
variable (cuts : List (Finset (Fin (I.n + I.m)))) (a : ℕ)
variable (hc : CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I t.X)
  cuts (cutQuality d.R a) (cutOverlap d.R))

include hs hΓ

-- Sketch: Active stage bounds give the center cost, while the
-- trimmed state supplies the linear system and its budget.
theorem reduced_owned (hst : t.st = s.st) (sz : (I.n + I.m : ℝ) ≤ d.R) :
    let c := reducedTrimmedCall d hJ hL hε hs ht hΓ cuts a hc
    (trimmedProgram d c (cutDegree a)).Answers (chosenRetries d.R a)
      (trimmedRefines d c (cutDegree a))
      (4 * (solverCoeff a * (I.n + I.m) * (scaleBits d.R : ℝ) ^ 27)) := by
  intro c
  obtain ⟨_, _, _, _, hf⟩ := reducedTrimmed_funded d hJ hL hε hs ht hΓ cuts a hc sz
  have hcenter : ∀ Xs, BlockFlow.Ipm.Center.IsCenter I t.st Xs →
      I.Gval t.st Xs ≤ 20 * I.m / d.ε := by
    rw [hst, hs.stage_eq]
    exact d.facts.center_cost phase hs.valid hs.scale
  apply AttemptSpec.answers _ hf _ _ (reducedTrimmed_allowance d hJ hL hε hs ht hΓ cuts a hc sz)
  exact fun z hz => trimmed_accepted_margin c d.curvature d.connected d.edges d.eps_pos
    d.eps_le d.linear ht hcenter _ hz

end BlockFlow.Impl.Finite
