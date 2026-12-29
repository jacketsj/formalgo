import Engine.Automatic
import Engine.Blocks
import Bench.Recurrence
import Bench.Compare

namespace Workshop.Run
open Engine

theorem single : Compare.myIteration.Solves Compare.myGoal (fun _ => 1) := by
  solve_iteration [Compare.myGoal]

derive_machine listInputs from Recurrence.correct.batch
derive_machine singleInput from single
derive_machine lastSeen for Table.spec 0 (fun _ x _ => x) id
derive_machine weightedHistory for Table.history (fun i x acc => acc + i*x)
end Workshop.Run
