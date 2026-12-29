import Engine.RationalBalance

/-! A retained endpoint scan followed by one aligned subtraction per vertex. -/

namespace Engine.RationalWords.Balance

open MachineKit.Control

attribute [charge_atom] work

set_option synthInstance.maxSize 4096 in
instance : Growth work := by
  unfold work EndpointPack.edgeCount EndpointPack.vertexCount Guard.work Guard.cap
  dsimp only
  infer_instance

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.infer _) (EndpointFold.tree.first Saved))
    (.thenDo (.thenDo (.infer _) (ZipFold.tree.first EndpointPack.Source)) (.infer _))

set_option maxHeartbeats 25000000 in
-- Retaining all original input columns increases the size of the proof term.
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
-- The input arrays are retained across the two arithmetic controllers.
noncomputable def code := compile_invariant_region(tree)

set_option maxHeartbeats 2000000 in
-- Install the checked code for the full traversal.
build_word compiled from (Mobile.certificate code solves)

end Engine.RationalWords.Balance
