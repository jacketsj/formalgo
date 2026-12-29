import Engine.FixedGridResidualCheckPlan
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-! Compile the complete residual scan on the represented state.
The selected row visits, exact caches and both local comparisons remain
inside the same finite source program. -/

namespace Engine.FixedGrid.Residual

attribute [charge_atom] checkWorkStaged

theorem checkSolves : checkPlanStaged.kernel.Solves (fun x y => y=check x) checkWorkStaged :=
  checkPlanStaged.correct.bound checkPlanStaged_cost_le

set_option maxHeartbeats 7000000 in
-- Elaborate the nested sparse row scan, dyadic evaluation and signed quotient.
build_word checkCompiled from checkSolves

end Engine.FixedGrid.Residual
