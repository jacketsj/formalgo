import Engine.FixedGridStateUpdate
import MachineKit.WordDispatch

/-! The shared-state writes and both logarithmic heap updates compile
as one transaction per supported column. -/

namespace Engine.FixedGrid.Storage

theorem applyPriceSolves : applyPricePlan.kernel.Solves
    (fun x y => y=applyPrice x.1 x.2.1 x.2.2) (fun x => priceWriteWork x.1) :=
  applyPricePlan.correct.bound applyPricePlan_cost_le

theorem applyBlockSolves : applyBlockPlan.kernel.Solves
    (fun x y => y=applyBlock x) blockWriteWork :=
  applyBlockPlan.correct.bound applyBlockPlan_cost_le

build_word applyPriceCompiled from applyPriceSolves

set_option maxHeartbeats 2000000 in
-- Elaborate the nested two-leaf update inside the supported-row traversal.
build_word applyBlockCompiled from applyBlockSolves

end Engine.FixedGrid.Storage
