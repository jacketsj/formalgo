import Engine.FixedGridStorage
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-! The selected row gather lowers to a finite indexed allocation and fill.
The word theorem pays its public input and output encoding costs; the
internal gather work is proportional only to the addressed row. -/

namespace Engine.FixedGrid.Storage

/-- Publication bounds the input-dependent indexed row length by the
whole sparse table. The precise per-row bound remains available for
composition inside a shared-storage solver. -/
theorem gatherTableSolves : gatherPlan.kernel.Solves (fun x y => y=gather x)
    (fun x => 8*x.1.2.1.length+7) := by
  apply gatherSolves.bound
  intro x
  unfold gatherWork rowCount
  have h := min_le_right (blockAt x.1 x.2.2.2).2.2.1
    (x.1.2.1.length-(blockAt x.1 x.2.2.2).2.1)
  omega

set_option maxHeartbeats 5000000 in
-- Elaborate the composed packed-record read and row-allocation certificates.
set_option synthInstance.maxHeartbeats 1000000 in
-- Elaborate the packed record reads at each stage of the selected-row fill.
build_word gatherCompiled from gatherTableSolves

end Engine.FixedGrid.Storage
