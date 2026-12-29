import MachineTests.MethodFoldPilot
import Engine.MethodFunctionCompiler
import MachineTests.ExpectCompilerFailure

/-! Continue the real P4b compiler probe through the finite-index input
frontend, using the original source normalization and exact correctness
proof from `MachineTests.MethodFoldPilot`. -/

namespace BlockFlowCompilerPilot
open Engine

-- The finite-index presentation now succeeds. The old Nat-word packing
-- still attempts to represent real scalar coordinates as Cauchy quotients.
#expect_compile_failure ["failed to synthesize", "MachineKit.Control.Layout", "CauSeq.equiv"] from
  lower_method%
  (Method.Solves.foldMaprFunction
    (pilotFoldNormalized (n := 1) (m := 2) (J := 1) (L := 0) (K := 1)) pilotServe)

end BlockFlowCompilerPilot
