import BlockFlow.Ipm.Nonlinear.Tape.Installed.Source
import BlockFlow.Ipm.Nonlinear.Raw.Solve

/-! # Reference driver for an arbitrary reliable cut source

The conditional reference accepts any certified nonlinear backend.
The cut source and the exact stage controller are unchanged. The
existing transition, margin and probability composition theorems
therefore apply to the packed trial family as well.
-/
namespace BlockFlow.Ipm.Nonlinear.Tape.Installed.Packed

open Engine BlockFlow.Gen Driver Loop Gen.Curvature

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (src : CutSource d a) (b : d.Backend a)

noncomputable def referenceActions : DriverActions d.schedule (costGrad I.totalCost) d.ε d.δ
    (cutRisk d.R a + ENNReal.ofReal ((1/4 : ℝ)^chosenRetries d.R a)) where
  refine := fun _ _ _ hs => (d.boundedStep src.oracle b hs).val
  refine_almost := fun _ _ _ hs => (d.boundedStep src.oracle b hs).property
  stageEnd := (Work.actions d a).stageEnd

noncomputable def referenceLaw : PMF (Option (ExitResult I)) :=
  startLaw d.bounds d.facts (referenceActions src b)

theorem reference_margin (p : Phase) (s : IpmState I)
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p 0 s) :
    StateMargin (exitMargin d.R) ((referenceActions src b).stageEnd p s hs).val :=
  Concrete.stageEnd_margin d b p s hs

-- Sketch: Support propagation follows the unchanged concrete
-- stage action. The original exit margin enforces strict bounds.
theorem reference_certified {out : ExitResult I}
    (ho : some out ∈ (referenceLaw src b).support) :
    I.Certified d.ε d.δ out.flow out.price := by
  let s : Work.Live d := Work.initial d
  have hsol := runLaw_sound d.bounds d.facts (referenceActions src b) s ho
  have hm := runLaw_preserves d.bounds d.facts (referenceActions src b)
    (StateMargin (exitMargin d.R)) (fun _ _ _ => trivial)
    (reference_margin src b) s trivial ho
  have hθ : 0 < exitMargin d.R := by unfold exitMargin exitScale dyadicScale; positivity
  have hflow : I.StrictlyFeasible out.flow := by
    refine ⟨?_,hsol.1.2⟩
    intro e
    obtain ⟨hl,hh⟩ := hm e
    constructor <;> linarith
  exact ⟨hflow,startLaw_passes d.bounds d.facts (referenceActions src b) ho⟩

theorem reference_almost :
    Almost (referenceLaw src b)
      (fun out => ∃ sol, out = some sol ∧ Solved d.ε d.δ sol ∧ Margin (exitMargin d.R) sol)
      (ENNReal.ofReal (1 / d.R ^ a)) := by
  have h := startLaw_preserves_almost d.bounds d.facts (referenceActions src b)
    (StateMargin (exitMargin d.R)) (fun _ _ _ => trivial) (reference_margin src b)
  have he := cutRisk_total (f0 := d.f0) (L := d.L) d.data.two_le a
  have hr := chosenRetries_failure_ennreal (f0 := d.f0) (L := d.L) d.data.two_le a
  have hR : 0 < d.R := zero_lt_two.trans_le d.data.two_le
  apply h.trans
  rw [mul_add]
  apply (add_le_add he hr).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

theorem reference_failure : referenceLaw src b none ≤ ENNReal.ofReal (1 / d.R ^ a) := by
  rw [← PMF.toOuterMeasure_apply_singleton]
  refine le_trans ((referenceLaw src b).toOuterMeasure.mono ?_) (reference_almost src b)
  rintro x (rfl : x = none)
  simp

theorem reference_checked : (referenceLaw src b).map (Raw.check d) = referenceLaw src b := by
  let p := referenceLaw src b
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
          | some out => exact Raw.check_ok d (reference_certified src b h)
        simp only [id_eq,p]
        rw [he]
        rfl
      · have hz := (p.apply_eq_zero_iff o).mpr h
        unfold p at hz ⊢
        simp [hz]
    _ = _ := PMF.map_id _

end BlockFlow.Ipm.Nonlinear.Tape.Installed.Packed
