import MachineTests.MethodLoopPilot
import Engine.NativeRealControllerCompiler

/-! The concrete singleton-group P4b trim pilot compiles the original
method's exact full finite-coordinate result. The source normalization
and mathematical postcondition were already proved in MethodLoopPilot;
this command supplies no BlockFlow-specific machine implementation. -/
namespace BlockFlowCompilerPilot

build_native_controller realTrimMachine from trimClosed

#machine_check realTrimMachine

end BlockFlowCompilerPilot
