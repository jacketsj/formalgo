import BlockFlow.Impl.Fair.FinalizeWords.Finish

/-! # Compiled finalization of a fair flow -/

namespace BlockFlow.Impl.Fair.FinalizeWords
open Engine Engine.RationalWords MachineKit.Control WeightLoop

def output (x : Input) := result (ready x)
def program : Algorithm output := prepare.thenDo resultPlan
def work (x : Input) := prepPrice x + resultPrice (ready x)

theorem solves : program.kernel.Solves (fun x y => y = output x) work := program.correct

set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

instance : Growth work := by
  letI := prepCode.nextGrowth prepares resultPrice
  unfold work
  infer_instance

attribute [charge_atom] work

noncomputable def tree : InvariantProgram program.kernel :=
  .thenDo (.cached prepCode prepTree) (.cached resultCode resultTree)

noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.FinalizeWords
