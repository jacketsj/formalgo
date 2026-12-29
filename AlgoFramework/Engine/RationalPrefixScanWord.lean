import Engine.RationalPrefixScan
import MachineKit.QuoteProgram
import MachineKit.WordDispatch

/-! Compile the record gather, flag initialization and prefix scan. -/

namespace Engine.RationalWords.PrefixScan
open MachineKit.Control

attribute [charge_atom] work
instance : Growth work := by unfold work size; infer_instance

set_option maxHeartbeats 6000000 in
-- Compile the indexed boundary test and the stored prefix marks together.
build_word compiled from solves

end Engine.RationalWords.PrefixScan
