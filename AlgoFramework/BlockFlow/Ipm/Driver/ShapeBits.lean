import BlockFlow.Ipm.Driver.BinaryAllowance

/-!
# Shape-only form of the binary allowance

Erase the proof-carrying call from the bit estimate. The expression
tested at runtime uses the cut count and the current countdown.
-/

namespace BlockFlow.Ipm.Driver.LinearProblem

open Engine BlockFlow.Spec BlockFlow.Ipm.Loop BlockFlow.Ipm.Start
  BlockFlow.Gen.Curvature BlockFlow.Impl BlockFlow.Impl.Stage
open scoped ENNReal

variable {I : BlockInstance} (d : LinearProblem I) {T A : Type}

open BlockFlow.Ipm.PriceRep BlockFlow.Gen

/-- The numerical trial plan chosen from an observed cut count. -/
noncomputable def shapePlan (a r count : ℕ) :=
  let x := RefineShape.ofProblem I count
  let p := x.params (5 * d.schedule.gamma r) d.L d.ε (cutQuality d.R a)
  x.plan p (cutOverlap d.R)

-- Sketch: Identify the numerical shape plan before using the
-- proved bound on the certified call.
theorem shape_bits_le (sz : (I.n + I.m : ℝ) ≤ d.R) {a hCost budget : ℕ}
    (hb : d.refinementAllowance a hCost ≤ (budget : ℝ))
    {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p r s)
    (cuts : List (Finset (Fin (I.n + I.m))))
    (hc : CutCoords.SparseGuarantee (splitGraph I.G)
      (splitWeights I (trimState s (d.multipliers s)).X) cuts (cutQuality d.R a) (cutOverlap d.R)) :
    trialBits (d.shapePlan a r cuts.length) (chosenRetries d.R a) ≤
      budget * pairBits a (scaleBits d.R) := by
  let c := prepareLinearCall d.curvature d.edges d.eps_pos d.eps_le d.w d.linear
    d.singleton hs (d.multipliers_ok hs) cuts (by linarith [cutQuality_one d.R a]) hc
  have he : d.shapePlan a r cuts.length = c.plan := by
    rw [shapePlan, RefineShape.params_eq, ← hs.gamma_eq]
    exact RefineShape.plan_eq c
  rw [he]
  exact d.prepared_bits_le sz hb hs cuts hc

end BlockFlow.Ipm.Driver.LinearProblem
