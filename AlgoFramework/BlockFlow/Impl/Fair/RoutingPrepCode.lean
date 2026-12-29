import BlockFlow.Impl.Fair.RoutingPlan
import Engine.RationalGuardWord
import Engine.RationalHalfSumWord
import MachineKit.Retain

/-! Physical routing initialization with the caller's sparse graph live. -/

namespace BlockFlow.Impl.Fair.RoutingWords
open Engine Engine.RationalWords MachineKit.Control

noncomputable def rateTree : InvariantProgram ratePlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain Guard.code Guard.tree Raw)) (.infer _)

noncomputable def setupTree : InvariantProgram setupPlan.kernel :=
  .thenDo (.thenDo rateTree (.infer _)) (.infer _)

noncomputable def pairTree : InvariantProgram pairPlan.kernel :=
  .thenDo (InvariantProgram.retain HalfSum.code HalfSum.tree (Frame × Context)) (.infer _)

noncomputable def prepTree : InvariantProgram prepPlan.kernel :=
  .thenDo (.thenDo (.thenDo setupTree pairTree) (.infer _)) (.infer _)

set_option maxHeartbeats 12000000 in
-- Retain the sparse layouts across the two cached box passes.
set_option synthInstance.maxSize 32768 in
set_option synthInstance.maxHeartbeats 2000000 in
noncomputable def prepCode := compile_invariant_region(prepTree)

end BlockFlow.Impl.Fair.RoutingWords
