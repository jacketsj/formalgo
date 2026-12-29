import Engine.RationalReplayUpdateCode
import Engine.RationalReplayUpdateBudget

/-! The composed retained six-stage replay region has a TD word
RAM certificate with the uniform near-linear public record fee. -/

namespace Engine.RationalWords.ReplayUpdate
open MachineKit.Control

set_option maxHeartbeats 2000000 in
-- The certificate retains all six checked region implementations.
build_word compiled from (Mobile.certificate code solvesWork)

end Engine.RationalWords.ReplayUpdate
