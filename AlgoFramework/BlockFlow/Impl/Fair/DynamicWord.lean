import BlockFlow.Impl.Fair.DynamicPlan

/-! # A single word program for the transpose and directed route -/

namespace BlockFlow.Impl.Fair.DynamicRoute
open Engine MachineKit.Control

def result (x : Input) := RoutingWords.result (request x)
def program : Algorithm result := prepare.thenDo RoutingWords.program
def work (x : Input) := prepPrice x + RoutingWords.work (request x)

theorem solves : program.kernel.Solves (fun x y => y = result x) work := by
  apply (prepares.thenDo RoutingWords.solves (total := work) ?_).refine
  · rintro x z ⟨_,rfl,h⟩
    exact h
  · rintro x _ rfl
    exact le_rfl

set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 3000000

instance : Growth work := by
  letI := prepCode.nextGrowth prepares RoutingWords.work
  unfold work
  infer_instance

attribute [charge_atom] work

noncomputable def tree : InvariantProgram program.kernel :=
  .thenDo (.cached prepCode prepTree) (.cached RoutingWords.code RoutingWords.tree)

set_option maxHeartbeats 5000000 in
-- Only the intermediate request is live at the call boundary.
noncomputable def code := compile_invariant_region(tree)

set_option maxHeartbeats 5000000 in
-- The entry and exit costs are paid once for the combined program.
build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.DynamicRoute
