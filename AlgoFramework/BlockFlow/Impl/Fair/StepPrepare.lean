import BlockFlow.Impl.Fair.StepStorage

/-! # Prepare the runtime route request and retain the resources needed for advance -/

namespace BlockFlow.Impl.Fair.StepWords
open Engine MachineKit.Control

set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 4000000
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000

noncomputable def prepTree : InvariantProgram prepare.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo (.infer _)
    (.retain TargetWords.code TargetWords.tree Tested)) (.infer (Kernel.act splitData)))
      (.retain cloneCode cloneTree Single)) (.infer (Kernel.act assemble))

noncomputable def prepCode := compile_invariant_region(prepTree)

end BlockFlow.Impl.Fair.StepWords
