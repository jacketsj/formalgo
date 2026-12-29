import BlockFlow.Impl.Fair.RoutingGrowth
import BlockFlow.Impl.Fair.RoutingPrepCode
import BlockFlow.Impl.Fair.RoutingScaleCode

/-! Uniform physical routing initialization including every sparse row. -/

namespace BlockFlow.Impl.Fair.RoutingWords
open Engine MachineKit.Control

noncomputable def prefixTree : InvariantProgram prefixPlan.kernel :=
  .thenDo (.cached prepCode prepTree) (.cached scaleCode scaleTree)

set_option maxHeartbeats 4000000 in
-- Both regions have already been compiled in the same layout.
set_option synthInstance.maxSize 32768 in
noncomputable def prefixCode := compile_invariant_region(prefixTree)

theorem prefix_solves :
    prefixPlan.kernel.Solves (fun x y => y = initialState x) setupPrice :=
  prefixPlan.correct.bound prefix_price

set_option maxHeartbeats 4000000 in
-- Package the two retained regions with their polynomial envelope.
set_option synthInstance.maxSize 32768 in
build_word prefixCompiled from (Mobile.certificate prefixCode prefix_solves)

end BlockFlow.Impl.Fair.RoutingWords
