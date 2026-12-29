import BlockFlow.Impl.Fair.UpdatePlan

/-! Separate compiled region for the record transfer between the two loops. -/

namespace BlockFlow.Impl.Fair.UpdateWords

open MachineKit.Control

noncomputable def passTree : InvariantProgram pass.kernel := .infer _

set_option maxHeartbeats 30000000 in
-- Materialize a four-field tuple from the two retained source arrays.
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
noncomputable def passCode := compile_invariant_region(passTree)

noncomputable def cachedPass : InvariantProgram pass.kernel := .cached passCode passTree

end BlockFlow.Impl.Fair.UpdateWords
