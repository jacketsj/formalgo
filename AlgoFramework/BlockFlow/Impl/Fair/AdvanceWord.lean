import BlockFlow.Impl.Fair.AdvancePlan

/-! # The two physical continuation branches -/

namespace BlockFlow.Impl.Fair.AdvanceWords
open Engine Engine.RationalWords MachineKit.Control

set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 6000000

instance : Growth work := by
  unfold work ZipFold.work ScatterFold.work ZipFold.size
    UncrossWords.work UncrossWords.size ResidualScan.work IndexFold.work
    ResidualScan.start ResidualScan.size loadFlow loadCut Guard.work Guard.cap
  dsimp only
  infer_instance

attribute [charge_atom] work

noncomputable def flowTree : InvariantProgram flowPlan.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo (.infer (Kernel.act loadFlow))
    (.retain Guard.code Guard.tree Left)) (.infer (Kernel.act move)))
      (.retain ZipFold.code ZipFold.tree After)) (.infer (Kernel.act save))

noncomputable def cutTree : InvariantProgram cutPlan.kernel :=
  .thenDo (.thenDo (.infer (Kernel.act loadCut))
    (.retain UncrossWords.code UncrossWords.tree Right)) (.infer (Kernel.act storeCut))

noncomputable def tree : InvariantProgram plan.kernel := .branch isFlow flowTree cutTree

noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.AdvanceWords
