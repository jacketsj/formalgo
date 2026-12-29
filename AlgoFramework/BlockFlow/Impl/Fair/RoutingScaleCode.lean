import BlockFlow.Impl.Fair.RoutingPlan
import Engine.RationalSparseMaxQuotientWord
import MachineKit.Retain

/-! Physical routing initialization with the caller's sparse graph live. -/

namespace BlockFlow.Impl.Fair.RoutingWords
open Engine Engine.RationalWords MachineKit.Control

noncomputable def scaleTree : InvariantProgram scalePlan.kernel :=
  .thenDo (InvariantProgram.retain SparseMaxQuotient.code SparseMaxQuotient.tree Saved) (.infer _)

set_option maxHeartbeats 8000000 in
-- Combine the retained sparse max-quotient region with the trailing projection.
set_option synthInstance.maxSize 32768 in
set_option synthInstance.maxHeartbeats 2000000 in
noncomputable def scaleCode := compile_invariant_region(scaleTree)

end BlockFlow.Impl.Fair.RoutingWords
