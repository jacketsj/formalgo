import Engine.RationalSparseMaxQuotient
import Engine.RationalSegmentSumsWord
import Engine.RationalMaxQuotientWord
import MachineKit.Retain
import MachineKit.MobileSecond

/-! The two independent reductions share the guarded arithmetic controller. -/

namespace Engine.RationalWords.SparseMaxQuotient
open MachineKit.Control

attribute [charge_atom] work
set_option synthInstance.maxSize 8192 in
instance : Growth work := by
  haveI : Growth (fun x : Input => SegmentSums.work x.1.1) :=
    Growth.comp SegmentSums.work (fun x : Input => x.1.1)
      (inferInstance : Growth.MetricPath (fun x : Input => x.1.1)).le
  haveI : Growth (fun x : Input => SegmentSums.work x.1.2) :=
    Growth.comp SegmentSums.work (fun x : Input => x.1.2)
      (inferInstance : Growth.MetricPath (fun x : Input => x.1.2)).le
  unfold work MaxQuotient.work Guard.work Guard.cap
  dsimp only
  infer_instance

noncomputable def bothTree : InvariantProgram bothPlan.kernel :=
  .thenDo (InvariantProgram.retain SegmentSums.code SegmentSums.tree SegmentSums.Env)
    (InvariantProgram.retainSecond SegmentSums.code SegmentSums.tree SegmentSums.Input)

private noncomputable def bothCode :=
  (SegmentSums.code.first SegmentSums.Env).thenDo (SegmentSums.code.second SegmentSums.Input)

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (InvariantProgram.retain bothCode bothTree Words)
    (.thenDo (.infer _) (InvariantProgram.retain MaxQuotient.code MaxQuotient.tree Sources))

set_option maxHeartbeats 8000000 in
-- Compose the retained segment-sum and max-quotient regions.
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 16384 in
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end Engine.RationalWords.SparseMaxQuotient
