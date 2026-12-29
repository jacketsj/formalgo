import BlockFlow.Impl.Finite.ReadoutWords.CutEvents.WorkBound
import MachineKit.WordDispatch

/-! The composite sparse event construction inherits the checked
physical compiler from its explicit seven-region source plan. -/

namespace BlockFlow.Impl.Finite.Outer.CutEventsWords
open MachineKit.Control

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
build_word compiled from solves

end BlockFlow.Impl.Finite.Outer.CutEventsWords
