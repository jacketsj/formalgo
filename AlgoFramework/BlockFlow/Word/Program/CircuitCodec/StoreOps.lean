import BlockFlow.Word.Eval
import Engine.ClonePlan
import Engine.RawMetricPlan
import MachineKit.VerifiedMoving

/-! Compiled copy and metric-scan `VerifiedRegion`s for `Eval.CircuitStore`
(linear in gate count). -/

set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.CircuitCodecOps

open Engine MachineKit.Control Formalgo Formalgo.Lib.IR BlockFlow.Word.Eval

set_option maxHeartbeats 8000000 in
-- Compiling the concrete ClonePlan over CircuitStore's nested product/list layout.
set_option synthInstance.maxHeartbeats 2000000 in
noncomputable def copyCode :=
  compile_moving_region((ClonePlan.plan CircuitStore).kernel)

noncomputable def copyRegion : VerifiedRegion (fun s : CircuitStore => (s, s)) :=
  VerifiedRegion.ofBound (ClonePlan.plan CircuitStore) copyCode
    (ClonePlan.work (A := CircuitStore)) (fun _ => le_rfl)

set_option maxHeartbeats 8000000 in
-- Compiling the concrete RawMetricPlan over CircuitStore's nested product/list layout.
set_option synthInstance.maxHeartbeats 2000000 in
noncomputable def measureCode :=
  compile_invariant_region(InvariantProgram.infer (RawMetricPlan.plan CircuitStore).kernel)

noncomputable def measureRegion :
    VerifiedRegion (fun s : CircuitStore => (s, RawMetricPlan.measure s)) :=
  VerifiedRegion.ofBound (RawMetricPlan.plan CircuitStore) measureCode
    (RawMetricPlan.work (A := CircuitStore)) (fun _ => le_rfl)

theorem copy_cost_le (s : CircuitStore) :
    copyRegion.plan.cost s ≤ 12 * (s.2.1.length + s.2.2.length + 1) := by
  change ClonePlan.work s ≤ _
  simp only [ClonePlan.work_prod, ClonePlan.work_nat, ClonePlan.work_list]
  omega

theorem measure_cost_le (s : CircuitStore) :
    measureRegion.plan.cost s ≤ 12 * (s.2.1.length + s.2.2.length + 1) := by
  change RawMetricPlan.work s ≤ _
  simp only [RawMetricPlan.work_prod, RawMetricPlan.work_nat, RawMetricPlan.work_list]
  omega

end BlockFlow.Word.Program.CircuitCodecOps
