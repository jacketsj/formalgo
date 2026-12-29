import Engine.RationalMaxQuotient

/-! Checked column comparison followed by a guarded division pass. -/

namespace Engine.RationalWords.MaxQuotient
open MachineKit.Control

attribute [charge_atom] work
instance : Growth work := by
  unfold work Guard.work Guard.cap
  dsimp only
  infer_instance

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.infer _) (.cached ZipFold.code ZipFold.tree)) (.infer _)

set_option maxHeartbeats 20000000 in
-- Both comparison operands are read from fixed-width guarded rows.
set_option synthInstance.maxSize 8192 in
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end Engine.RationalWords.MaxQuotient
