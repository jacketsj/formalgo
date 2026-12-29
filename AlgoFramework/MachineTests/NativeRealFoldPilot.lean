import MachineTests.MethodFoldPilot
import Engine.NativeRealFoldCompiler

/-! Positive native-real compilation of the actual P4b source fold. The
portable natural-valued backend rejection remains checked independently
by MethodFunctionPilot. -/

namespace BlockFlowCompilerPilot
open Engine

build_native_real realFoldMachine from lower_method%
  (Method.Solves.foldMaprFunction
    (pilotFoldNormalized (n := 1) (m := 2) (J := 1) (L := 0) (K := 1)) pilotServe)

#machine_check realFoldMachine

end BlockFlowCompilerPilot
