import BlockFlow.Ipm.Nonlinear.Parameters.Rounded
import BlockFlow.Ipm.Nonlinear.Problem
import BlockFlow.Ipm.Driver.RefineAccepted
import BlockFlow.Ipm.Transport
import BlockFlow.Ipm.Driver.StepSize

/-! # Preparing a nonlinear refinement call

All data here are fixed before sampling the first coordinate. The saddle
system uses the original group and block indices, including for the
acceptance test and the update of the IPM state. Paper §§5–6.
-/
namespace BlockFlow.Ipm.Nonlinear

open Driver Loop Saddle Gen Gen.Curvature Algo Rbcd Spec

variable {I : BlockInstance} (d : Problem I) (q : ℝ) (overlap : ℕ)

/-- The reachable inputs to the saddle solver: a trimmed state with the facts
that the trial stack uses, and a sparse cut reply at its point. Nothing here
refers to the schedule or to the multipliers which produced the state. -/
structure Call where
  t : IpmState I
  trimmedInv : TrimmedInv (costGrad I.totalCost) d.ε t
  centerCost : ∀ Xs, Center.IsCenter I t.st Xs → I.Gval t.st Xs ≤ 20 * I.m / d.ε
  range : InRange I d.R t.X
  gammaLower : 1 / dyadicScale d.R ^ 169 ≤ t.Γ
  quality : 0 ≤ q
  reply : SparseCutReply I t.X q overlap

namespace Call

variable {q overlap} in
/-- The call built from a live state of the exact-start schedule by the exact
grouped trim. -/
noncomputable def ofActive {phase : Phase} {steps : ℕ} {s : IpmState I}
    (active : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase steps s)
    (quality : 0 ≤ q)
    (reply : SparseCutReply I (trimState s (multipliers d.R s)).X q overlap) :
    Call d q overlap where
  t := trimState s (multipliers d.R s)
  trimmedInv := active_trim_invariant d.curvature d.edges active (d.trim active)
  centerCost Xs hXs := ((active_center_facts d.facts active).2 Xs hXs).2
  range := d.inRange active (d.trim active)
  gammaLower :=
    (active_trimmed_gamma_bounds d.data.two_le d.edges active (multipliers d.R s)).1
  quality := quality
  reply := reply

variable {d q overlap} (c : Call d q overlap)

noncomputable abbrev trimmed := c.t

/-- The call's state, for its prices `c.s.y` and stage `c.s.st`. This is the
trimmed state: its point and budget are those of `c.trimmed`. -/
noncomputable abbrev s := c.t

/-- The part of the state invariant which the saddle map needs. -/
structure StageFact (P : Prop) : Prop where
  ipm : P ∧ True

theorem active : StageFact (Center.StageOK I c.s.st (costGrad I.totalCost)) :=
  ⟨c.trimmedInv.stage, trivial⟩

abbrev cuts := c.reply.val

noncomputable def params :=
  Parameters.roundedRefineParameters I.m c.trimmed.Γ d.L d.ε q (refineDimension I c.cuts.length)

-- Sketch: The trimmed invariant supplies the positive budget.
theorem valid : c.params.Valid I.m c.trimmed.Γ d.L d.ε q (refineDimension I c.cuts.length) :=
  Parameters.rounded_refine_parameters_valid (zero_lt_one.trans_le d.edges)
    c.trimmedInv.gamma_pos
    d.curvature.1 d.eps_pos c.quality (by unfold refineDimension; positivity)

-- Sketch: Invoke the general parameter estimates on the trimmed state.
theorem hyp : Hyp I c.trimmed.X c.cuts (costGrad I.totalCost)
    c.params.h c.params.alpha c.params.mu :=
  refinement_hyp d.curvature (zero_lt_one.trans_le d.edges) d.eps_pos d.eps_le
    c.quality c.trimmedInv
    c.cuts c.params c.valid

noncomputable def saddle : SaddleSystem :=
  systemWith c.trimmed.X c.s.y c.s.st (costGrad I.totalCost)
    c.cuts (coordNum I) (cutNum I c.cuts.length) (blockNum I) c.hyp c.active.ipm.1.tau_pos.le

/-- A valid reply is an iterate passing the actual residual test. -/
abbrev Accepted := {z : Iter c.saddle // Passes c.saddle c.params.eta z}

/-- The budget before the trim's fivefold inflation: refinement is measured
against it. -/
noncomputable abbrev source : IpmState I := { c.t with Γ := c.t.Γ / 5 }

/-- Update the prices, flow and refinement budget after a successful trial. -/
noncomputable def update (z : c.Accepted) :
    {s' : IpmState I // RefineOK (costGrad I.totalCost) d.ε c.source s'} :=
  ⟨refineResultNum c.trimmed c.cuts c.params z.val.1 z.val.2, by
    obtain ⟨hinv, hcost⟩ := refine_accepted_with d.curvature d.connected d.edges d.eps_pos
      d.eps_le c.trimmedInv c.centerCost c.cuts c.quality c.reply.property.cover
      c.reply.property.quality c.params c.valid c.hyp z.val.1 z.val.2 z.property
    refine ⟨rfl, ?_, hinv, hcost⟩
    change c.t.Γ / 10 = c.t.Γ / 5 / 2
    ring⟩

/-- On an exact-trim call the refinement is relative to the untrimmed state. -/
theorem ofActive_refineOK {phase : Phase} {steps : ℕ} {s s' : IpmState I}
    {active : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase steps s}
    {quality : 0 ≤ q}
    {reply : SparseCutReply I (trimState s (multipliers d.R s)).X q overlap}
    (h : RefineOK (costGrad I.totalCost) d.ε
      (ofActive d active quality reply).source s') :
    RefineOK (costGrad I.totalCost) d.ε s s' := by
  refine ⟨h.1, h.2.1.trans ?_, h.2.2⟩
  change 5 * s.Γ / 5 / 2 = s.Γ / 2
  ring

end Call

/-- A call of the exact-start, exact-trim driver: it remembers the untrimmed
live state. The raw controller and the cost records work with this form. -/
structure ActiveCall (d : Problem I) (q : ℝ) (overlap : ℕ) where
  phase : Phase
  steps : ℕ
  s : IpmState I
  active : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase steps s
  quality : 0 ≤ q
  reply : SparseCutReply I (trimState s (multipliers d.R s)).X q overlap

namespace ActiveCall

variable {d q overlap} (c : ActiveCall d q overlap)

noncomputable abbrev toCall : Call d q overlap := Call.ofActive d c.active c.quality c.reply

abbrev cuts := c.reply.val

/-- The update of a successful trial, relative to the untrimmed state. -/
noncomputable def update (z : c.toCall.Accepted) :
    {s' : IpmState I // RefineOK (costGrad I.totalCost) d.ε c.s s'} :=
  ⟨(c.toCall.update z).val, Call.ofActive_refineOK (c.toCall.update z).property⟩

end ActiveCall
end BlockFlow.Ipm.Nonlinear
