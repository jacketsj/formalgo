import BlockFlow.Block.Capped

/-! # Recording adaptive saddle calls

Each driver action contributes at most one call. A failed hierarchy
draw contributes none. We retain the call even if all saddle attempts
fail. Erasing the record recovers exactly the original distribution.
-/
namespace BlockFlow.Ipm.Nonlinear.Work

open Driver Gen.Curvature Loop

variable {I : BlockInstance} (d : Problem I) (a : ℕ)

noncomputable abbrev Job := Call d (cutQuality d.R a) (cutOverlap d.R)
/-- A job of the exact-start driver. -/
noncomputable abbrev ActiveJob := ActiveCall d (cutQuality d.R a) (cutOverlap d.R)
abbrev Live := ValidState d.schedule (costGrad I.totalCost) d.ε d.δ

noncomputable def actions :=
  Concrete.actions d (Block.Capped.backend d a)

noncomputable def record {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p (r + 1) s) :
    PMF (Option (Job d a) × RefinementReply (costGrad I.totalCost) d.ε s) :=
  let o := hierarchyOracle d.data.two_le d.size a
  let X := (trimState s (multipliers d.R s)).X
  (o.draw X (d.inRange hs (d.trim hs))).bind fun
    | none => PMF.pure (none,none)
    | some cuts =>
      let c : ActiveJob d a := ⟨p,r+1,s,hs,o.quality_nonneg,cuts⟩
      ((Block.Capped.backend d a).draw c.toCall).map (fun z => (some c.toCall, z.map c.update))

-- Sketch: Project the dependent call from each branch of the cut draw.
theorem record_eq {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p (r + 1) s) :
    (record d a hs).map Prod.snd = (actions d a).refine p r s hs := by
  unfold record
  rw [PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext cuts
  cases cuts with
  | none => exact PMF.pure_map _ _
  | some c => exact PMF.map_comp _ _ _

noncomputable def recordedStep : Live d → PMF (Option (Job d a) × Option (Live d))
  | ⟨.finished out,h⟩ => PMF.pure (none, some ⟨.finished out,h⟩)
  | ⟨.active p 0 s,hs⟩ =>
    let t := (actions d a).stageEnd p s hs
    PMF.pure (none, some ⟨t.val, inv_step d.bounds d.facts hs t.property⟩)
  | ⟨.active p (r + 1) s,hs⟩ =>
    (record d a hs).map (fun pair => (pair.1, match pair.2 with
      | none => none
      | some t => some ⟨.active p r t.val,
        inv_step d.bounds d.facts hs (.refine p r s t.val t.property)⟩))

-- Sketch: Only the refinement case makes a saddle request.
theorem recordedStep_eq (s : Live d) :
    (recordedStep d a s).map Prod.snd = advance d.bounds d.facts (actions d a) s := by
  rcases s with ⟨s,h⟩
  cases s with
  | finished => exact PMF.pure_map _ _
  | active p r s =>
    cases r with
    | zero => exact PMF.pure_map _ _
    | succ r =>
      rw [recordedStep, advance, ← record_eq, PMF.map_comp, PMF.map_comp]
      congr 1
      funext ⟨_,o⟩
      cases o <;> rfl

end BlockFlow.Ipm.Nonlinear.Work
