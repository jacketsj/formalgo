import BlockFlow.Ipm.Nonlinear.Tape.Installed.Packed.Raw
import BlockFlow.Ipm.Nonlinear.Tape.Installed.Packed.Reference
import BlockFlow.Ipm.Nonlinear.Tape.Installed.Refinement

/-! # The refinement method using packed numerical trials

Keep the same reliable binary cut draw and numeric guards.
The accepted stored trial contributes the refinement's candidate
state directly. A marked good reference job agrees on both
the packed program and the actual allocated trial-table law. -/
namespace BlockFlow.Ipm.Nonlinear.Tape.Installed.Packed

open Engine BlockFlow.Gen BinaryReplay Driver Loop Gen.Curvature Raw Saddle
open BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup
open BlockFlow.Ipm.Nonlinear.Refine

variable {I : BlockInstance} {d : Problem I} {a : Nat} {hk : BlockWidth I (width I)}
  {f : Family d a hk} (p : Programs f) (src : CutSource d a)

noncomputable def refineM (s : IpmState I) : Method Ret (Option (IpmState I)) := by
  classical
  exact if h : Ready d s then do
    let cs ← src.draw (point d s).X h.range
    fundedTrialM p h cs
  else pure none

-- Sketch: use the existing cut bound followed by the same numerical
-- allowance on every raw cut list, including unsuccessful trials.
theorem refineM_within (s : IpmState I) :
    (refineM p src s).Within (fun _=>1) (refinementBudget src) := by
  unfold refineM refinementBudget
  split
  · exact (src.work _ _).bind (fun cs=>fundedTrialM_within p _ cs)
  · exact Method.within_pure _ _

-- Sketch: on an unmarked reply the reference has no successful
-- continuation. On a marked good reply, the old numeric guard passes
-- and the actual packed program has the family's conditional law.
theorem covers_refine {phase r} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase (r+1) s) :
    Covers Subtype.val ((referenceActions src f.solver).refine phase r s hs)
      ((refineM p src s).interpret fair) := by
  let h := ready d hs
  let o := src.oracle
  let mk (reply : SparseCutReply I (point d s).X (cutQuality d.R a) (cutOverlap d.R)) :
      Work.ActiveJob d a := ⟨phase,r+1,s,hs,o.quality_nonneg,reply⟩
  let mark := BoundedOracle.mark I (point d s).X (cutQuality d.R a) (cutOverlap d.R)
  let next : Option (SparseCutReply I (point d s).X (cutQuality d.R a) (cutOverlap d.R)) →
      PMF (RefinementReply (costGrad I.totalCost) d.ε s) := Covers.resume
    (fun x => (f.solver.draw (mk x).toCall).map (Option.map (mk x).update))
  change Covers Subtype.val ((((src.draw _ h.range).interpret fair).map mark).bind next) _
  rw [PMF.bind_map,refineM,dif_pos h,Method.interpret_bind]
  apply Covers.mixture
  intro cs
  simp only [Function.comp_apply,next]
  cases he : mark cs with
  | none => exact Covers.reject _ _
  | some x =>
    have hx : x.val=cs := by
      unfold mark BoundedOracle.mark at he
      split at he
      · cases he; rfl
      · contradiction
    let c := mk x
    have heq : (fundedTrialM p h cs).interpret fair =
      (f.solver.draw c.toCall).map (Option.map fun z=>(c.update z).val) := by
      rw [← hx]
      exact fundedTrialM_good_law p c
    rw [heq]
    intro T
    exact Covers.map (Covers.self (f.solver.draw c.toCall)) c.update
      (fun z=>(c.update z).val) (fun _=>rfl)

end BlockFlow.Ipm.Nonlinear.Tape.Installed.Packed
