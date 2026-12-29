import BlockFlow.Impl.BuildWords.BuilderCoefficientWrite
import MachineKit.Retain

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords MachineKit.Control

-- The retained raw frame has a wide concrete layout.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

set_option maxHeartbeats 4000000 in
-- Compile the branched indexed fill independently of the arithmetic tape.
noncomputable def coefficientPrepCode := compile_invariant_region(isolatedCoefPrepTree)


end BlockFlow.Impl.BuildWords.BuilderFrame
