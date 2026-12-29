import Engine.RationalRoute
import Engine.RationalBalanceWord
import MachineKit.Retain

/-! Independently compiled stages of the response to a potential column. -/

namespace Engine.RationalWords.Route
open MachineKit.Control

noncomputable def residualTree : InvariantProgram residualPlan.kernel :=
  .thenDo (.infer _) (InvariantProgram.retain Balance.code Balance.tree Keys)

set_option maxHeartbeats 4000000 in
-- Compose the initial projection with the retained balance region.
set_option synthInstance.maxSize 8192 in
noncomputable def residualCode := compile_invariant_region(residualTree)

end Engine.RationalWords.Route
