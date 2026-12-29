import BlockFlow.Impl.Finite.Serialization.ControlsWordsBounds
import MachineKit.QuoteInvariantProgram
import MachineKit.WordDispatch

/-! Word target for the concrete outward acceptance controls. -/

namespace BlockFlow.Impl.Finite.Serialization.ControlsWords
open MachineKit.Control

attribute [charge_atom] work

def tree : InvariantProgram plan.kernel := .infer _

set_option maxHeartbeats 8000000 in
-- Elaborate the staged unreduced fraction arithmetic and both quotient traversals.
noncomputable def code := compile_invariant_region(tree)

noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Finite.Serialization.ControlsWords
