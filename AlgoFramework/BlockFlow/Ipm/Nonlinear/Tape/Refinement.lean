import BlockFlow.Ipm.Nonlinear.Tape.HierarchyRaw
import BlockFlow.Ipm.Nonlinear.Tape.TrialRaw

/-! # Adaptive reference refinement on one bit source

The reference hierarchy first samples its cuts. The numerical
guard then decides whether the selected saddle trial fits its
prepaid bit allowance. Every good reference job passes this new
guard, so the direct sampler covers the same successful reference
branches, even with an explicit all-path bit limit.
-/
namespace BlockFlow.Ipm.Nonlinear.Tape

open Engine BlockFlow.Gen BinaryReplay Driver Loop Gen.Curvature Raw

variable {I : BlockInstance} (d : Problem I) (a : ℕ)

noncomputable def refinementBudget : ℕ := hierarchyBudget d a + numericalBudget d a

noncomputable def refineM (s : IpmState I) : Method Ret (Option (IpmState I)) := by
  classical
  exact if h : Ready d s then do
    let cs ← sampleM d a h
    fundedTrialM d a h cs
  else pure none

noncomputable def refineLaw (s : IpmState I) : PMF (Option (IpmState I)) := by
  classical
  exact if h : Ready d s then (Raw.sample d a h).bind (fundedTrial d a h)
    else PMF.pure none

theorem refineM_law (s : IpmState I) : (refineM d a s).interpret fair = refineLaw d a s := by
  unfold refineM refineLaw
  split
  · rw [Method.interpret_bind,sampleM_law]
    congr 1
    funext cs
    exact fundedTrialM_law d a _ cs
  · rfl

theorem refineM_within (s : IpmState I) : (refineM d a s).Within (fun _ => 1) (refinementBudget d a) := by
  unfold refineM refinementBudget
  split
  · exact (sampleM_within d a _).bind (fun cs => fundedTrialM_within d a _ cs)
  · exact Method.within_pure _ _

-- Sketch: Keep the reference marker solely in the comparison
-- proof. A rejected reference reply costs one already. On a good
-- reply both numerical guards hold and the trial law is unchanged.
theorem covers_refine {p r} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p (r + 1) s) :
    Covers Subtype.val ((Work.actions d a).refine p r s hs) (refineLaw d a s) := by
  let h := ready d hs
  let o := hierarchyOracle d.data.two_le d.size a
  let mk (reply : SparseCutReply I (point d s).X (cutQuality d.R a) (cutOverlap d.R)) :
      Work.ActiveJob d a := ⟨p, r+1, s, hs, o.quality_nonneg, reply⟩
  let mark := BoundedOracle.mark I (point d s).X (cutQuality d.R a) (cutOverlap d.R)
  let next : Option (SparseCutReply I (point d s).X (cutQuality d.R a) (cutOverlap d.R)) →
      PMF (RefinementReply (costGrad I.totalCost) d.ε s) := Covers.resume
    (fun x => ((Block.Capped.backend d a).draw (mk x).toCall).map (Option.map (mk x).update))
  change Covers Subtype.val (((Raw.sample d a h).map mark).bind next) _
  rw [PMF.bind_map, refineLaw, dif_pos h]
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

end BlockFlow.Ipm.Nonlinear.Tape
