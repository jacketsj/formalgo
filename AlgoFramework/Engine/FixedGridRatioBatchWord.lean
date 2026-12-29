import Engine.FixedGridRatioBatch
import MachineKit.QuoteProgram
import MachineKit.WordDispatch

/-! Shared-scale batch conversion compiled with stackless division,
including per-item software division costs and output allocation. -/
namespace Engine.FixedGrid.RatioBatch
open MachineKit.Control

attribute [charge_atom] work

instance : Growth work := by unfold work; infer_instance

build_word compiled from solves

end Engine.FixedGrid.RatioBatch
