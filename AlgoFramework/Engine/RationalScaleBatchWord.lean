import Engine.RationalScaleBatch
import MachineKit.QuoteProgram
import MachineKit.WordDispatch

/-! The shared-grid scaling batch has a physical list traversal with
one canonical rational reducer per source coordinate. -/

namespace Engine.RationalWords.ScaleBatch
open MachineKit.Control

attribute [charge_atom] work
instance : Growth work := by unfold work; infer_instance

build_word compiled from solves

end Engine.RationalWords.ScaleBatch
