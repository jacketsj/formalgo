import BlockFlow.Ipm.Nonlinear.Tape.Installed.Source
import BlockFlow.Ipm.Nonlinear.Raw.Solve

/-! # Reference driver for an arbitrary reliable cut source

Only the conditional cut oracle changes. The saddle solver
and concrete stage actions are the original capped backend
and exact exit check, so the established risk composition and
margin invariant apply to this reference driver.
-/
namespace BlockFlow.Ipm.Nonlinear.Tape.Installed

open Engine BlockFlow.Gen Driver Loop Gen.Curvature

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (src : CutSource d a)

noncomputable def referenceActions : DriverActions d.schedule (costGrad I.totalCost) d.ε d.δ
    (cutRisk d.R a + ENNReal.ofReal ((1/4 : ℝ)^chosenRetries d.R a)) where
  refine := fun _ _ _ hs => (d.boundedStep src.oracle (Block.Capped.backend d a) hs).val
  refine_almost := fun _ _ _ hs => (d.boundedStep src.oracle (Block.Capped.backend d a) hs).property
  stageEnd := (Work.actions d a).stageEnd

noncomputable def referenceLaw : PMF (Option (ExitResult I)) :=
  startLaw d.bounds d.facts (referenceActions src)

theorem reference_margin (p : Phase) (s : IpmState I)
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p 0 s) :
    StateMargin (exitMargin d.R) ((referenceActions src).stageEnd p s hs).val :=
  Concrete.stageEnd_margin d (Block.Capped.backend d a) p s hs

-- Sketch: Support propagation follows the unchanged concrete
-- stage action. The original exit margin enforces strict bounds.
theorem reference_certified {out : ExitResult I}
    (ho : some out ∈ (referenceLaw src).support) :
    I.Certified d.ε d.δ out.flow out.price := by
  let s : Work.Live d := Work.initial d
  have hsol := runLaw_sound d.bounds d.facts (referenceActions src) s ho
  have hm := runLaw_preserves d.bounds d.facts (referenceActions src)
    (StateMargin (exitMargin d.R)) (fun _ _ _ => trivial)
    (reference_margin src) s trivial ho
  have hθ : 0 < exitMargin d.R := by unfold exitMargin exitScale dyadicScale; positivity
  have hflow : I.StrictlyFeasible out.flow := by
    refine ⟨?_,hsol.1.2⟩
    intro e
    obtain ⟨hl,hh⟩ := hm e
    constructor <;> linarith
  exact ⟨hflow,startLaw_passes d.bounds d.facts (referenceActions src) ho⟩

theorem reference_almost :
    Almost (referenceLaw src)
      (fun out => ∃ sol, out = some sol ∧ Solved d.ε d.δ sol ∧ Margin (exitMargin d.R) sol)
      (ENNReal.ofReal (1 / d.R ^ a)) := by
  have h := startLaw_preserves_almost d.bounds d.facts (referenceActions src)
    (StateMargin (exitMargin d.R)) (fun _ _ _ => trivial) (reference_margin src)
  have he := cutRisk_total (f0 := d.f0) (L := d.L) d.data.two_le a
  have hr := chosenRetries_failure_ennreal (f0 := d.f0) (L := d.L) d.data.two_le a
  have hR : 0 < d.R := zero_lt_two.trans_le d.data.two_le
  apply h.trans
  rw [mul_add]
  apply (add_le_add he hr).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

theorem reference_failure : referenceLaw src none ≤ ENNReal.ofReal (1 / d.R ^ a) := by
  rw [← PMF.toOuterMeasure_apply_singleton]
  refine le_trans ((referenceLaw src).toOuterMeasure.mono ?_) (reference_almost src)
  rintro x (rfl : x = none)
  simp

theorem reference_checked : (referenceLaw src).map (Raw.check d) = referenceLaw src := by
  let p := referenceLaw src
  calc
    _ = p.map id := by
      ext x
      rw [PMF.map_apply, PMF.map_apply]
      apply tsum_congr
      intro o
      by_cases h : o ∈ p.support
      · have he : Raw.check d o = o := by
          cases o with
          | none => rfl
          | some out => exact Raw.check_ok d (reference_certified src h)
        simp only [id_eq,p]
        rw [he]
        rfl
      · have hz := (p.apply_eq_zero_iff o).mpr h
        unfold p at hz ⊢
        simp [hz]
    _ = _ := PMF.map_id _

end BlockFlow.Ipm.Nonlinear.Tape.Installed
