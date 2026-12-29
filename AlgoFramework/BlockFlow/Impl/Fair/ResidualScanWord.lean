import BlockFlow.Impl.Fair.ResidualScan

/-! Compile the scan with one shared guarded accumulator. -/

namespace BlockFlow.Impl.Fair.ResidualScan
open Engine Engine.RationalWords MachineKit.Control

instance : Growth work := by
  unfold work IndexFold.work start size Guard.work Guard.cap
  dsimp only
  infer_instance

attribute [charge_atom] work

noncomputable def next : InvariantProgram (IndexFold.nextPlan term).kernel :=
  .thenDo (.thenDo (.infer _) (.retain Guard.code Guard.tree (IndexFold.Saved Frame))) (.infer _)

noncomputable def body : InvariantProgram (IndexFold.keepController size term) :=
  .thenDo (.thenDo (.infer _) (.loop (fun z => z.2 < IndexFold.length size z.1.1)
    (IndexFold.bound term) (.expand (IndexFold.expansion term) next))) (.infer _)

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.infer (Kernel.act start)) body

set_option maxHeartbeats 4000000 in
-- The scan keeps the mask and box across the inner scalar call.
set_option synthInstance.maxSize 8192 in
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.ResidualScan
