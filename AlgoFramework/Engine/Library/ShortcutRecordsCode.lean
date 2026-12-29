import Engine.Library.ShortcutRecordsWord

/-! Compile the occupied matching prefix with canonical scalar reduction. -/

namespace Engine.Library.ShortcutRecordsWord

open Engine MachineKit.Control Engine.RationalWords Formalgo.Lib.IR

attribute [charge_atom] work
instance : Growth work := by unfold work; infer_instance

noncomputable def tree : InvariantProgram plan.kernel := .thenDo (.infer _) (.infer _)

set_option maxHeartbeats 20000000 in
-- One gather and one reduction per logical matching row.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end Engine.Library.ShortcutRecordsWord
