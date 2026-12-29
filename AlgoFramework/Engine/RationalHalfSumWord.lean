import Engine.RationalHalfSum

/-! Two sequential in-place passes, with no graph-specific data. -/

namespace Engine.RationalWords.HalfSum
open MachineKit.Control

attribute [charge_atom] work
instance : Growth work := by
  unfold work Guard.work Guard.cap
  dsimp only
  infer_instance

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo (.infer _) (.cached ZipFold.code ZipFold.tree))
    (.infer _)) (.cached ZipFold.code ZipFold.tree)) (.infer _)

set_option maxHeartbeats 5000000 in
-- Install both checked zip traversals around the denominator allocation.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end Engine.RationalWords.HalfSum
