import BlockFlow.Impl.Finite.Serialization.Geometry

/-!
# Settings for a concrete represented call

Identify the charged settings with every field used by the retry
kernel. The trial model is inspected only by projection. All numerical
information other than the sparse payload comes from the public shape.
-/

namespace BlockFlow.Impl.Finite.Serialization

open BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Impl.Settings
open BlockFlow.Impl.Online BlockFlow.Approx.Level BlockFlow.Ipm.Loop
open BlockFlow.Gen.Curvature BlockFlow.Ipm.PriceRep BlockFlow.Ipm.Driver.LinearProblem

variable {I : BlockInstance} (d : LinearProblem I)
variable {t : IpmState I} {hτ : 0 ≤ t.st.tau}

private theorem of_records (c : TrimmedCallInput t d.w d.L d.ε hτ)
    (hJ : I.J = I.m) (hK : I.K = I.m) (k : ℕ) (z : SettingsData)
    (hparam : z.param.model = c.params)
    (hmu : z.param.mu.model = c.params.mu)
    (hg : z.geom = (geometryPlan I.m c.cuts.length c.overlap z.param).value)
    (htr : z.trial.model z.geom z.param = c.plan) :
    Matches (trimmedProgram d c k) z := by
  have hc := geometry_matches d c hJ hK z.param hparam
  rw [← hg] at hc
  obtain ⟨hN, hP, hQ, hU, hM, hLo, hHi⟩ := hc
  exact ⟨hmu, congrArg RefineParameters.h hparam, congrArg RefineParameters.eta hparam,
    hN, hP, hQ, hU, hM, hLo, hHi, congrArg (fun v => v.nUp) htr,
    congrArg (fun v => v.nDown) htr, congrArg (fun v => v.bits) htr,
    congrArg (fun v => v.K) htr⟩

-- Sketch: Read the counts from the projected trial plan, the
-- step from the parameters, and the dimensions from the geometry.
theorem call_matches (c : TrimmedCallInput t d.w d.L d.ε hτ)
    (hJ : I.J = I.m) (hK : I.K = I.m) (a k r : ℕ)
    (ho : c.overlap = cutOverlap d.R)
    (hp : c.params = shapeParams a (reducedShape d r c.cuts.length))
    (ht : c.plan = Settings.shapePlan a (reducedShape d r c.cuts.length)) :
    Matches (trimmedProgram d c k) (settingsPlan a (reducedShape d r c.cuts.length)).value := by
  let sh := reducedShape d r c.cuts.length
  let z := (settingsPlan a sh).value
  obtain ⟨hpar, hgeom, htrial⟩ := settings_parts a sh
  have hparam : z.param.model = c.params := hpar.trans hp.symm
  have hmu : z.param.mu.model = (shapeParams a sh).mu :=
    congrArg (fun v => v.mu) (settingsPlan_model a sh)
  have hg : z.geom = (geometryPlan I.m c.cuts.length c.overlap z.param).value := by
    rw [ho]
    exact hgeom
  exact of_records d c hJ hK k z hparam (hmu.trans (congrArg RefineParameters.mu hp.symm))
    hg (htrial.trans ht.symm)

end BlockFlow.Impl.Finite.Serialization
