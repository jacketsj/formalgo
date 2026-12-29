import Engine.NaturalMassBatchLoad
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-! Word program for constructing a compact forest from weight rows. -/

namespace Engine.NaturalMassTree.BatchLoad

set_option maxHeartbeats 8000000 in
-- Nested weight gathering, heap initialization and row emission.
set_option synthInstance.maxHeartbeats 1000000 in
build_word compiled from solves

end Engine.NaturalMassTree.BatchLoad
