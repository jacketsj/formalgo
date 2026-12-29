import Engine.FixedGridResidualFlagPlan
import MachineKit.QuoteProgram
import MachineKit.WordDispatch

/-! Word target for the natural acceptance flag. The mathematical
outward-check specification transfers by `checkFlag_eq_one`. -/

namespace Engine.FixedGrid.Residual

attribute [charge_atom] checkWorkStaged

theorem checkFlagSolves : checkFlagPlan.kernel.Solves
    (fun x y => y=checkFlag x) checkWorkStaged :=
  checkFlagPlan.correct.bound checkFlagPlan_cost_le

set_option maxHeartbeats 7000000 in
-- Elaborate the nested sparse residual scan and the dyadic/barrier arithmetic.
build_word checkFlagCompiled from checkFlagSolves

end Engine.FixedGrid.Residual
