import Engine.RationalRoute

/-! Compile both explicit array copies and the two read-only consumers. -/

namespace Engine.RationalWords.Route
open MachineKit.Control

noncomputable def selectTree : InvariantProgram selectPlan.kernel := .infer _
noncomputable def finishTree : InvariantProgram finishPlan.kernel := .infer _

set_option maxHeartbeats 15000000 in
-- The duplicate and selection passes retain all graph columns.
set_option synthInstance.maxSize 8192 in
noncomputable def selectCode := compile_invariant_region(selectTree)

set_option maxHeartbeats 25000000 in
-- The sweep retains the original flow and error while sorting.
set_option synthInstance.maxSize 8192 in
noncomputable def finishCode := compile_invariant_region(finishTree)

end Engine.RationalWords.Route
