import BlockFlow.Impl.Finite.StageWords.Controller.Action
import MachineKit.PackedInvariantRegion
import MachineKit.Retain

/-! Machine composition of the physical trim, numerical callback
and integer boundary. The callback's checked mobile region is
retained as a separate compiler input. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords
open Engine MachineKit.Control

namespace Trim
noncomputable def tree : InvariantProgram plan.kernel := packed_invariant_tree(plan.kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
noncomputable def code := compile_invariant_region(tree)
end Trim

namespace Controller
noncomputable def trimTree : InvariantProgram trimStage.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain Trim.code Trim.tree TrimTail)) (.infer _)

/-- Insert the concrete compiled callback into a single physical
stage action without re-lowering its numerical internals. -/
noncomputable def actionTree (call : ConfiguredRefine) (p : Algorithm call) {limit : ℕ}
    (code : Mobile p.kernel limit) (tr : InvariantProgram p.kernel) :
    InvariantProgram (stepPlan call p).kernel :=
  let callTree : InvariantProgram (callStage call p).kernel :=
    .thenDo (.thenDo (.infer _) (InvariantProgram.retain code tr Config)) (.infer _)
  .branch _ boundaryTree (.thenDo trimTree (.branch _ callTree (.infer _)))

end Controller
end BlockFlow.Impl.Finite.Outer.StageWords
