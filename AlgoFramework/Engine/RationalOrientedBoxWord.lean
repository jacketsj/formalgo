import Engine.RationalOrientedBox
import MachineKit.QuoteProgram
import MachineKit.WordDispatch

/-! One traversal from oriented intervals and a shared potential array
to canonical rational edge values. -/

namespace Engine.RationalWords.OrientedBox
open MachineKit.Control

attribute [charge_atom] work
instance : Growth work := by unfold work; infer_instance

build_word compiled from solves

end Engine.RationalWords.OrientedBox
