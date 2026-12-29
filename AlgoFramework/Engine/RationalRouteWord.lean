import Engine.RationalRouteCopies
import Engine.RationalRouteResidual
import Engine.RationalRouteCost

/-! One machine selecting the flow, computing errors and producing a cut mask. -/

namespace Engine.RationalWords.Route
open MachineKit.Control

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.cached selectCode selectTree) (.cached residualCode residualTree))
    (.cached finishCode finishTree)

noncomputable def code := compile_invariant_region(tree)

set_option maxHeartbeats 2000000 in
-- The three retained subprograms share the public input layout.
build_word compiled from (Mobile.certificate code solves)

end Engine.RationalWords.Route
