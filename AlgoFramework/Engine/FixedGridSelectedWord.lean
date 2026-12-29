import Engine.FixedGridSelectedMetric
import MachineKit.WordDispatch

/-! Publication of a selected local arithmetic transition, including
the primitive row gather, full nested root and correction arithmetic,
and the shared dynamic and heap writes. -/

namespace Engine.FixedGrid.Storage

-- Retain the proved resource atom during the publisher's cost normalization.
attribute [charge_atom] selectedWork

theorem selectedSolves : selectedPlan.kernel.Solves
    (fun x y => y=selectedStep x) selectedWork :=
  selectedPlan.correct.bound selectedPlan_cost_le

set_option maxHeartbeats 30000000 in
-- Elaborate the nested selected-block arithmetic and both sparse storage traversals.
set_option synthInstance.maxHeartbeats 2000000 in
-- The composed runtime frame contains all indexed tables and the local arithmetic words.
build_word selectedCompiled from selectedSolves

end Engine.FixedGrid.Storage
