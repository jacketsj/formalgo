import BlockFlow.Impl.Fair.CorrectionWords.Update

/-! # A physical state update whose price depends only on the saved graph

The callback may supply an arbitrary array. The price still reads
the old vertex and edge counts, the scan cap and the arithmetic cap.
-/

namespace BlockFlow.Impl.Fair.CorrectionWords
open Engine Engine.RationalWords MachineKit.Control WeightLoop

set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

def cost (x : Input) :=
  let n := x.1.1.1.1.length
  let m := x.1.1.1.2.length
  let a := x.2.2.1.2.2
  let t := Guard.work (a.1,0,zero,zero)
  let u := Guard.work (a.2.1,0,zero,zero)
  2+(3*(m+n)+2*m*(u+4)+n*(t+4)+18)+1+(m*(t+4)+3)+1+(t+1)

theorem price_eq (x : Routed) : updatePrice x = cost x.2 := rfl

instance : Growth cost := by
  unfold cost Guard.work Guard.cap
  dsimp only
  infer_instance

noncomputable def scanTree : InvariantProgram scanPlan.kernel :=
  .retain Balance.code Balance.tree Held

noncomputable def addTree : InvariantProgram addPlan.kernel :=
  .retain ZipFold.code ZipFold.tree (Shared × Column × Header × Words)

noncomputable def halfTree : InvariantProgram halfPlan.kernel :=
  .thenDo (.retain Guard.code Guard.tree (Shared × Column × Header × Column))
    (.infer (Kernel.act publish))

noncomputable def updateTree : InvariantProgram updatePlan.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo (.thenDo (.infer packPlan.kernel) scanTree)
    (.infer (Kernel.act align))) addTree) (.infer (Kernel.act halve))) halfTree

noncomputable def updateCode := compile_invariant_region(updateTree)

end BlockFlow.Impl.Fair.CorrectionWords
