import BlockFlow.Impl.Finite.StageWords.Controller.NumericalRegion
import Engine.FixedGridRetryWord

/-! Install the already verified actual fixed-grid retry in the
complete numerical controller. The sole separately supplied
compiled service is the raw sparse graph hierarchy. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.NumericalController
open Engine Engine.FixedGrid.Storage MachineKit.Control

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

/-- The actual owned retry has a verified raw word program and
its exact metered controller charge. -/
noncomputable def retryCode : VerifiedRegion Retry.flagResult :=
  VerifiedRegion.ofBound Retry.ownedPlan Retry.code Retry.controllerWork (fun _=>le_rfl)

-- Sketch: The retained actual retry code is charged at its
-- exact original controller price.
theorem retryCode_cost (x : Retry.Input) : retryCode.plan.cost x=Retry.controllerWork x := rfl

/-- Fully assembled numerical controller over the one verified
graph callback. No source settings, builder data, solver state
or readout are supplied by that caller. -/
noncomputable def installedRegion (call : Refine.GraphCall) (p : VerifiedRegion call) (D d : ℕ) :
    VerifiedRegion (output call D d) := region call p retryCode D d

-- Sketch: The actual installed step's mobile metric growth
-- yields its fixed public guard constants.
theorem installedMetric_exists (call : Refine.GraphCall) (p : VerifiedRegion call) :
    ∃ D d, StepMetric (Refine.output call) D d := stepMetric_exists call p retryCode

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.NumericalController
