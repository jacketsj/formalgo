import Engine.Library.ShortcutPipelineWord
import Engine.Library.ShortcutReverseWord
import Engine.Library.ShortcutReverseBounds

/-! The corrected whole sparse matching kernel replaces
only the queue's snapshot cursor. Every allocation, raw
terminal orientation, grid pruning operation and public
work bound is retained. This is the integration entrypoint
for exact reference-order matching. -/

namespace Engine.Library.ShortcutPipeline

open Engine Engine.Library MachineKit.Control

def reverseControl : Algorithm ShortcutControlWords.reverseResult :=
  ⟨ShortcutControlWords.reverseController,ShortcutControlWords.fullWork,ShortcutControlWords.reverse_solves⟩

def reverseControlled (z : ShortcutControlWords.State × PruneSaved) : ShortcutControlWords.State × PruneSaved :=
  (ShortcutControlWords.reverseResult z.1,z.2)

def reverseOutput (x : Input) : Output := pruned (reverseControlled (seedResult (initialResult (dimensionsResult x))))

def reversePlan : Algorithm reverseOutput :=
  (((dimensionsPlan.thenDo initialPlan).thenDo seedPlan).thenDo (reverseControl.first PruneSaved)).thenDo prunePlan

-- Sketch: Reverse cursor reads pay the original public
-- per-step fee, and the occupied sparse store remains in
-- the same reserved arena. The greedy pass therefore has
-- the identical all-path work allowance as before.
theorem reverse_solves : reversePlan.kernel.Solves (fun x y => y=reverseOutput x) work := by
  apply reversePlan.correct.bound
  intro x
  let a := dimensionsResult x
  let b := initialResult a
  let c := seedResult b
  let d := reverseControlled c
  have hinit := init_size (initialPrepare a).1
  have hs : ShortcutStoreWords.used (ShortcutControlWords.store c.1) ≤ (ShortcutStoreWords.slots (ShortcutControlWords.store c.1)).length := by
    change ShortcutStoreWords.used b.1.2 ≤ (ShortcutStoreWords.slots b.1.2).length
    change _ ≤ (ShortcutStoreWords.slots (ShortcutInitWords.output (initialPrepare a).1).2).length
    rw [hinit.2]
    exact hinit.1.trans (by unfold ShortcutInitWords.capacity; omega)
  obtain ⟨hv,hl,hu⟩ := ShortcutControlWords.reverse_result_shape c.1 hs
  have hvertices : ShortcutPruneWords.vertices (prunePrepare d).1 = n x := hv
  have hlen : (ShortcutStoreWords.slots (ShortcutPruneWords.store (prunePrepare d).1)).length = capacity x := hl.trans hinit.2
  have hused : ShortcutStoreWords.used (ShortcutPruneWords.store (prunePrepare d).1) ≤ capacity x := hu.trans_eq hlen
  have hp : ShortcutPruneWords.work (prunePrepare d).1 ≤ 3*n x+3*capacity x+11 := by
    unfold ShortcutPruneWords.work
    rw [hvertices]
    omega
  change (1+ShortcutControlWords.dimensionsWork (dimensionsInput x))+(1+ShortcutInitWords.wordWork (initialPrepare a).1)+
    (1+ShortcutControlWords.seedWork (seedPrepare b).1)+ShortcutControlWords.fullWork c.1+(1+ShortcutPruneWords.work (prunePrepare d).1+1) ≤ _
  unfold work
  change _ ≤ ShortcutControlWords.dimensionsWork (dimensionsInput x)+ShortcutInitWords.wordWork (initialPrepare a).1+
    ShortcutControlWords.seedWork (seedPrepare b).1+ShortcutControlWords.fullWork c.1+3*n x+3*capacity x+20
  omega

noncomputable def reverseControlTree : InvariantProgram (reverseControl.first PruneSaved).kernel :=
  InvariantProgram.retain ShortcutControlWords.reverseCode ShortcutControlWords.reverseTree PruneSaved

noncomputable def reverseTree : InvariantProgram reversePlan.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo dimensionsTree initialTree) seedTree) reverseControlTree) pruneTree

set_option maxHeartbeats 20000000 in
set_option synthInstance.maxSize 32768 in
-- Compose the corrected physical controller with the other
-- already compiled sparse matching regions.
noncomputable def reverseCode := compile_invariant_region(reverseTree)

build_word reverseCompiled from (Mobile.certificate reverseCode reverse_solves)

end Engine.Library.ShortcutPipeline
