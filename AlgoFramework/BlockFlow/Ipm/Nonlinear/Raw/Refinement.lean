import BlockFlow.Ipm.Nonlinear.Raw.Budget
import BlockFlow.Ipm.Nonlinear.Work.Record
import Engine.Covers

/-! # Direct hierarchy sampling at a refinement

The actual sampler passes the complete list to the trial. The marker
in the comparison proof is never evaluated by the direct sampler.
-/
namespace BlockFlow.Ipm.Nonlinear.Raw

open Driver Loop Gen.Curvature Engine Approx.Level PriceRep

variable {I : BlockInstance} (d : Problem I) (a : ℕ)

noncomputable def sample {s : IpmState I} (h : Ready d s) : PMF (Cuts I) :=
  oracleLaw (splitGraph I.G) (h.range.envelope d.data.two_le d.size) (a + 1)

noncomputable def runTrial {s : IpmState I} (h : Ready d s) (cs : Cuts I) :
    PMF (Option (IpmState I)) := by
  classical
  exact if Fits d a h cs then
    trial d h (qualityCert d a) cs (cutOverlap d.R) (width I) (chosenRetries d.R a)
  else PMF.pure none

noncomputable def refine (s : IpmState I) : PMF (Option (IpmState I)) := by
  classical
  exact if h : Ready d s then (sample d a h).bind (runTrial d a h)
    else PMF.pure none

-- Sketch: For a marked failure the reference has no success left
-- to cover. On every other branch the numerical trial agrees exactly.
theorem covers_refine {p r} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p (r + 1) s) :
    Covers Subtype.val ((Work.actions d a).refine p r s hs) (refine d a s) := by
  let h := ready d hs
  let o := hierarchyOracle d.data.two_le d.size a
  let mk (reply : SparseCutReply I (point d s).X (cutQuality d.R a) (cutOverlap d.R)) :
      Work.ActiveJob d a := ⟨p, r+1, s, hs, o.quality_nonneg, reply⟩
  let mark := BoundedOracle.mark I (point d s).X (cutQuality d.R a) (cutOverlap d.R)
  let next : Option (SparseCutReply I (point d s).X (cutQuality d.R a) (cutOverlap d.R)) →
      PMF (RefinementReply (costGrad I.totalCost) d.ε s) := Covers.resume
    (fun x => ((Block.Capped.backend d a).draw (mk x).toCall).map (Option.map (mk x).update))
  change Covers Subtype.val (((sample d a h).map mark).bind next) _
  rw [PMF.bind_map, refine, dif_pos h]
  apply Covers.mixture
  intro cs
  simp only [Function.comp_apply, next]
  cases he : mark cs with
  | none => exact Covers.reject _ _
  | some x =>
    have hx : x.val = cs := by
      unfold mark BoundedOracle.mark at he
      split at he
      · cases he; rfl
      · contradiction
    let c := mk x
    have heq : runTrial d a h cs =
        ((Block.Capped.backend d a).draw c.toCall).map (Option.map fun z => (c.update z).val) := by
      rw [← hx]
      have hf : Fits d a h x.val := fits d a c
      rw [runTrial, if_pos hf]
      exact trial_eq d c (max 1 I.arity) (chosenRetries d.R a)
    rw [heq]
    intro T
    exact Covers.map (Covers.self ((Block.Capped.backend d a).draw c.toCall)) c.update
      (fun z => (c.update z).val) (fun _ => rfl)

end BlockFlow.Ipm.Nonlinear.Raw
