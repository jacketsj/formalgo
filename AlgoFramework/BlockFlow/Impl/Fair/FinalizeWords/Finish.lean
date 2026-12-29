import BlockFlow.Impl.Fair.FinalizeWords.Prepare
import BlockFlow.Impl.Fair.FinalizeWords.Rescale

/-! # Correct and rescale only on success

The failure branch returns the flag with an unused column.
The successful branch rescales the original flow by the public
factor after adding the correction.
-/

namespace BlockFlow.Impl.Fair.FinalizeWords
open Engine Engine.RationalWords MachineKit.Control WeightLoop

abbrev Output := CorrectionWords.Leaf.Output
abbrev Reply := Output × Held

def requestRescale (x : Reply) : Rescale.Input := (x.2.1,x.2.2,x.1.2)
def corrected (x : Ready) : Reply := (CorrectionWords.Full.output x.1,x.2)
def ok (x : Reply) := x.1.1 = 1
instance : DecidablePred ok := fun _ => Nat.decEq _ _
def publish (f : Column) : Output := (1,f)
def success (x : Reply) := publish (Rescale.output (requestRescale x))
def failure (x : Reply) : Output := (0,x.2.2)
def finish (x : Reply) := if ok x then success x else failure x
def result (x : Ready) := finish (corrected x)

def rescale : Algorithm Rescale.output :=
  ⟨Rescale.plan.kernel,Rescale.work,Rescale.solves⟩
def onFlow : Algorithm success := (rescale.prepare requestRescale).map publish
def finishPlan : Algorithm finish :=
  Algorithm.branchMetered ok onFlow (.act failure)
def correctPlan : Algorithm corrected :=
  (⟨CorrectionWords.Full.plan.kernel,CorrectionWords.Full.work,CorrectionWords.Full.solves⟩ :
    Algorithm CorrectionWords.Full.output).first Held

def resultPlan : Algorithm result := correctPlan.thenDo finishPlan
def finishPrice (x : Reply) := 1 + if ok x then 1+Rescale.work (requestRescale x)+1 else 1
def resultPrice (x : Ready) := CorrectionWords.Full.work x.1 + finishPrice (corrected x)

theorem results : resultPlan.kernel.Solves (fun x y => y = result x) resultPrice :=
  resultPlan.correct

def afterCap (x : Ready) := 1+(1+Rescale.price x.2.1.1 x.2.2.length+1)
theorem finish_le (x : Ready) : finishPrice (corrected x) ≤ afterCap x := by
  unfold finishPrice
  split
  · exact le_rfl
  · unfold afterCap
    omega

set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

instance : Growth resultPrice := by
  letI := Growth.fst (B := Held) CorrectionWords.Full.work
  have hg : Growth afterCap := by
    unfold afterCap Rescale.price fee Guard.work Guard.cap
    dsimp only
    infer_instance
  exact Growth.of_le (g := fun x : Ready => CorrectionWords.Full.work x.1 + afterCap x)
    fun x => Nat.add_le_add_left (finish_le x) _

noncomputable def flowTree : InvariantProgram onFlow.kernel :=
  .thenDo (.thenDo (.infer (Kernel.act requestRescale))
    (.cached Rescale.code Rescale.tree)) (.infer (Kernel.act publish))

noncomputable def resultTree : InvariantProgram resultPlan.kernel :=
  .thenDo (.retain CorrectionWords.Full.code CorrectionWords.Full.tree Held)
    (.branch ok flowTree (.infer (Kernel.act failure)))

noncomputable def resultCode := compile_invariant_region(resultTree)

end BlockFlow.Impl.Fair.FinalizeWords
