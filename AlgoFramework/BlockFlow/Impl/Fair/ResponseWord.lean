import BlockFlow.Impl.Fair.ResponseCode
import BlockFlow.Impl.Fair.ResponseCost

/-! One checked word program for the full response to signed weights. -/

namespace BlockFlow.Impl.Fair.ResponseWords

open MachineKit.Control

set_option maxHeartbeats 2000000 in
-- Install the retained response program at the public word boundary.
build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.ResponseWords
