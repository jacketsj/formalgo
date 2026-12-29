import BlockFlow.Ipm.Nonlinear.Tape.Installed.Reference
import BlockFlow.Ipm.Nonlinear.Tape.TrialRaw

/-! # Guarded refinement with any reliable binary cut source

Draw the cut family from the supplied source. The original
numerical trial guards are evaluated on that family. Its marked
reference law has the same source draw, and good marked replies
pass the numerical bit guard.
-/
namespace BlockFlow.Ipm.Nonlinear.Tape.Installed

open Engine BlockFlow.Gen BinaryReplay Driver Loop Gen.Curvature Raw

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (src : CutSource d a)

noncomputable def refinementBudget : ℕ := src.budget + numericalBudget d a

noncomputable def refineM (s : IpmState I) : Method Ret (Option (IpmState I)) := by
  classical
  exact if h : Ready d s then do
    let cs ← src.draw (point d s).X h.range
    fundedTrialM d a h cs
  else pure none

noncomputable def refineLaw (s : IpmState I) : PMF (Option (IpmState I)) := by
  classical
  exact if h : Ready d s then
    ((src.draw (point d s).X h.range).interpret fair).bind (fundedTrial d a h)
  else PMF.pure none

theorem refineM_law (s : IpmState I) : (refineM src s).interpret fair = refineLaw src s := by
  unfold refineM refineLaw
  split
  · rw [Method.interpret_bind]
    congr 1
    funext cs
    exact fundedTrialM_law d a _ cs
  · rfl

theorem refineM_within (s : IpmState I) :
    (refineM src s).Within (fun _ => 1) (refinementBudget src) := by
  unfold refineM refinementBudget
  split
  · exact (src.work _ _).bind (fun cs => fundedTrialM_within d a _ cs)
  · exact Method.within_pure _ _

-- Sketch: The reference marks the same sampled cuts. A good
-- reply creates a genuine Call and therefore satisfies fits_good.
theorem covers_refine {p r} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p (r+1) s) :
    Covers Subtype.val ((referenceActions src).refine p r s hs) (refineLaw src s) := by
  let h := ready d hs
  let o := src.oracle
  let mk (reply : SparseCutReply I (point d s).X (cutQuality d.R a) (cutOverlap d.R)) :
      Work.ActiveJob d a := ⟨p,r+1,s,hs,o.quality_nonneg,reply⟩
  let mark := BoundedOracle.mark I (point d s).X (cutQuality d.R a) (cutOverlap d.R)
  let next : Option (SparseCutReply I (point d s).X (cutQuality d.R a) (cutOverlap d.R)) →
      PMF (RefinementReply (costGrad I.totalCost) d.ε s) := Covers.resume
    (fun x => ((Block.Capped.backend d a).draw (mk x).toCall).map (Option.map (mk x).update))
  change Covers Subtype.val ((((src.draw _ h.range).interpret fair).map mark).bind next) _
  rw [PMF.bind_map,refineLaw,dif_pos h]
  apply Covers.mixture
  intro cs
  simp only [Function.comp_apply,next]
  cases he : mark cs with
  | none => exact Covers.reject _ _
  | some x =>
    have hx : x.val = cs := by
      unfold mark BoundedOracle.mark at he
      split at he
      · cases he; rfl
      · contradiction
    let c := mk x
    have heq : fundedTrial d a h cs =
        ((Block.Capped.backend d a).draw c.toCall).map (Option.map fun z => (c.update z).val) := by
      rw [← hx]
      have hf : Funded d a h x.val := fits_good d a c
      rw [fundedTrial, if_pos hf]
      exact trial_eq d c (max 1 I.arity) (chosenRetries d.R a)
    rw [heq]
    intro T
    exact Covers.map (Covers.self ((Block.Capped.backend d a).draw c.toCall)) c.update
      (fun z => (c.update z).val) (fun _ => rfl)

end BlockFlow.Ipm.Nonlinear.Tape.Installed
