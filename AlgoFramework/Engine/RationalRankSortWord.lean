import Engine.RationalRankSort
import MachineKit.QuoteProgram
import MachineKit.WordDispatch

/-! The stable index program operates on signed rational triples
and one common cap. -/

namespace Engine.RationalWords.Rank.Sort
open MachineKit.Control

attribute [charge_atom] work
set_option synthInstance.maxSize 1024 in
instance : Growth work := by unfold work ceiling; infer_instance

set_option maxHeartbeats 10000000 in
-- Lower the signed conversion and stable radix passes together.
set_option maxRecDepth 8192 in
build_word compiled from solves

end Engine.RationalWords.Rank.Sort
