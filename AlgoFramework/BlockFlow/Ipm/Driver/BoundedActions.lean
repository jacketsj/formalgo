import BlockFlow.Ipm.Driver.LinearProblem

/-!
# L6: refinement at the reachable cut-oracle inputs

Paper §§5–6. Package each mathematical step with its conditional
failure guarantee. The range argument uses the actual trim chosen
at that action. No guarantee outside the reachable coordinate range
is needed for the oracle.
-/

namespace BlockFlow.Ipm.Driver.LinearProblem

open Engine BlockFlow.Ipm.Loop BlockFlow.Gen.Curvature
open scoped ENNReal

variable {I : BlockInstance} (d : LinearProblem I)
    {q : ℝ} {L : ℕ} {δ : ℝ≥0∞} (oracle : BoundedOracle I d.R q L δ) (t : ℕ)

/-- Conditional law of one refinement, together with the sum of
the cut-provider and solver retry risks. -/
noncomputable def boundedStep {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p r s) :
    {law : PMF (RefinementReply (costGrad I.totalCost) d.ε s) //
      Almost law (fun out => out ≠ none) (δ + ENNReal.ofReal ((1 / 4 : ℝ) ^ t))} := by
  let lam := chooseTrim s hs.ipm.2.1 d.w d.singleton
  let X := (trimState s lam.val).X
  have hx : InRange I d.R X := d.inRange hs lam.property
  let next (reply : SparseCutReply I X q L) :=
    let c := prepareLinearCall d.curvature d.edges d.eps_pos d.eps_le d.w d.linear
      d.singleton hs lam.property reply.val oracle.quality_nonneg reply.property
    linearCallLaw d.curvature d.connected d.edges d.eps_pos d.eps_le d.w d.linear
      d.facts hs c t
  have hn : ∀ reply, Almost (next reply) (fun out => out ≠ none)
      (ENNReal.ofReal ((1 / 4 : ℝ) ^ t)) := by
    intro reply
    exact linearCallLaw_almost d.curvature d.connected d.edges d.eps_pos d.eps_le
      d.w d.linear d.facts hs _ t
  exact ⟨_, refinement_with_preparation (gC := costGrad I.totalCost) (ε := d.ε)
    (s := s) (oracle.draw X hx) (oracle.almost X hx) next hn⟩

/-- The driver actions use conditional sparse replies at bounded points. -/
noncomputable def boundedActions :
    DriverActions d.schedule (costGrad I.totalCost) d.ε d.δ
      (δ + ENNReal.ofReal ((1 / 4 : ℝ) ^ t)) :=
  DriverActions.ofRefinement d.bounds d.facts
    (fun _ _ _ hs => (d.boundedStep oracle t hs).val)
    (fun _ _ _ hs => (d.boundedStep oracle t hs).property)

end BlockFlow.Ipm.Driver.LinearProblem
