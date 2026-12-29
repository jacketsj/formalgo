import Engine.Library.ShortcutStorePlans
import MachineKit.QuoteInvariantProgram
import MachineKit.WordDispatch
import MachineKit.Retain

/-! Actual indexed insertion, deletion, and local splice
regions. Each top-level choice is a compiled branch, so a
large piecewise store expression is never expanded into
all destination fields at once. -/

namespace Engine.Library.ShortcutStoreWords

open Engine MachineKit.Control

noncomputable def insertTree : InvariantProgram insertPlan.kernel :=
  .thenDo (.infer _) (.branch frameRoom (.infer _) (.infer _))

noncomputable def slotTree : InvariantProgram slotPlan.kernel :=
  .branch _ (.infer _) (.branch _ (.infer _) (.infer _))

set_option maxHeartbeats 4000000 in
-- Compile slot lookup once for reuse in erase and readBoth.
noncomputable def slotCode := compile_invariant_region(slotTree)

noncomputable def eraseTree : InvariantProgram erasePlan.kernel :=
  .thenDo (.cached slotCode slotTree) (.branch isLive (.infer _) (.infer _))

def insertWork (_ : InsertInput) : Nat := 3
def eraseWork (_ : EraseInput) : Nat := 5
instance : Growth insertWork := by unfold insertWork; infer_instance
instance : Growth eraseWork := by unfold eraseWork; infer_instance

set_option maxHeartbeats 12000000 in
-- The guarded insertion is split before compiling its writes.
noncomputable def insertCode := compile_invariant_region(insertTree)
set_option maxHeartbeats 12000000 in
-- Read the row first, then test its separately stored live flag.
noncomputable def eraseCode := compile_invariant_region(eraseTree)

build_word insertCompiled from (Mobile.certificate insertCode (insertPlan.correct.bound (b := insertWork) (fun _ => by change 3 ≤ 3; omega)))
build_word eraseCompiled from (Mobile.certificate eraseCode (erasePlan.correct.bound (b := eraseWork) (fun _ => by change 5 ≤ 5; omega)))

noncomputable def joinTree : InvariantProgram joinPlan.kernel :=
  .branch _ (.infer _) (.thenDo (.infer _) (.cached insertCode insertTree))

set_option maxHeartbeats 4000000 in
-- Compile conditional join once for reuse in lowJoin and highJoin.
private noncomputable def joinCode := compile_invariant_region(joinTree)

noncomputable def readBothTree : InvariantProgram readBothPlan.kernel :=
  .thenDo (.thenDo (.thenDo (.infer _) (InvariantProgram.retain slotCode slotTree Nat))
    (.thenDo (.infer _) (InvariantProgram.retain slotCode slotTree (Nat × Slot)))) (.infer _)

set_option maxHeartbeats 4000000 in
-- Compile paired slot lookup once for reuse in eraseBoth and ShortcutControlWords.
noncomputable def readBothCode := compile_invariant_region(readBothTree)

noncomputable def eraseReadTree : InvariantProgram eraseReadPlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain eraseCode eraseTree (Nat × Record × Record)))
    (.thenDo (.infer _) (InvariantProgram.retain eraseCode eraseTree (Record × Record)))

noncomputable def eraseBothTree : InvariantProgram eraseBothPlan.kernel :=
  .thenDo (.cached readBothCode readBothTree) eraseReadTree

noncomputable def lowJoinTree : InvariantProgram lowJoinPlan.kernel :=
  .thenDo (.infer _) (InvariantProgram.retain joinCode joinTree (Record × Record))
noncomputable def highJoinTree : InvariantProgram highJoinPlan.kernel :=
  .thenDo (.infer _) (InvariantProgram.retain joinCode joinTree (Record × Record))
noncomputable def lowResidualTree : InvariantProgram lowResidualPlan.kernel :=
  .branch _ (.infer _) (.thenDo (.infer _) (.cached insertCode insertTree))
noncomputable def highResidualTree : InvariantProgram highResidualPlan.kernel :=
  .thenDo (.infer _) (.cached insertCode insertTree)

noncomputable def spliceTree : InvariantProgram splicePlan.kernel :=
  .thenDo eraseBothTree (.branch _ (.thenDo lowJoinTree lowResidualTree) (.thenDo highJoinTree highResidualTree))

set_option maxHeartbeats 8000000 in
-- Compose the retained erasure and join regions in occurrence order.
noncomputable def spliceCode := compile_invariant_region(spliceTree)

def spliceWork (_ : SpliceInput) : Nat := 40
instance : Growth spliceWork := by unfold spliceWork; infer_instance

build_word spliceCompiled from (Mobile.certificate spliceCode (splicePlan.correct.bound (b := spliceWork) splice_cost))

end Engine.Library.ShortcutStoreWords
