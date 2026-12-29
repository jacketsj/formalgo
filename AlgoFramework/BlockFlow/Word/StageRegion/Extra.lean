import BlockFlow.Word.Eval
import Engine.ClonePlan
import Engine.RawMetricPlan
import MachineKit.VerifiedMoving

/-! Concrete copy and metric-scan `VerifiedRegion`s for `ℕ × Eval.CircuitStore` (WP2c Phase B). -/

set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

namespace BlockFlow.Word.StageRegion.Impl.Extra

open Engine MachineKit.Control Formalgo Formalgo.Lib.IR BlockFlow.Word.Eval

set_option maxHeartbeats 8000000 in
-- Compiling the concrete ClonePlan over CircuitStore's nested product/list layout.
set_option synthInstance.maxHeartbeats 2000000 in
noncomputable def copyCode :=
  compile_moving_region((ClonePlan.plan (ℕ × CircuitStore)).kernel)

noncomputable def copyRegion : VerifiedRegion (fun z : ℕ × CircuitStore => (z, z)) :=
  VerifiedRegion.ofBound (ClonePlan.plan (ℕ × CircuitStore)) copyCode
    (ClonePlan.work (A := ℕ × CircuitStore)) (fun _ => le_rfl)

set_option maxHeartbeats 8000000 in
-- Compiling the concrete RawMetricPlan over CircuitStore's nested product/list layout.
set_option synthInstance.maxHeartbeats 2000000 in
noncomputable def measureCode :=
  compile_invariant_region(InvariantProgram.infer (RawMetricPlan.plan (ℕ × CircuitStore)).kernel)

noncomputable def measureRegion :
    VerifiedRegion (fun z : ℕ × CircuitStore => (z, RawMetricPlan.measure z)) :=
  VerifiedRegion.ofBound (RawMetricPlan.plan (ℕ × CircuitStore)) measureCode
    (RawMetricPlan.work (A := ℕ × CircuitStore)) (fun _ => le_rfl)

theorem circuitStore_extra :
    ∃ (copyExtra : VerifiedRegion (fun z : ℕ × CircuitStore => (z, z)))
      (measureExtra : VerifiedRegion (fun z : ℕ × CircuitStore =>
        (z, RawMetricPlan.measure z))),
      (∀ z, copyExtra.plan.cost z ≤ ClonePlan.work z + 4) ∧
      (∀ z, measureExtra.plan.cost z ≤ RawMetricPlan.work z + 4) := by
  refine ⟨copyRegion, measureRegion, fun z => ?_, fun z => ?_⟩
  · change (ClonePlan.plan (ℕ × CircuitStore)).cost z ≤ ClonePlan.work z + 4
    change ClonePlan.work z ≤ ClonePlan.work z + 4
    omega
  · change (RawMetricPlan.plan (ℕ × CircuitStore)).cost z ≤ RawMetricPlan.work z + 4
    change RawMetricPlan.work z ≤ RawMetricPlan.work z + 4
    omega

end BlockFlow.Word.StageRegion.Impl.Extra
