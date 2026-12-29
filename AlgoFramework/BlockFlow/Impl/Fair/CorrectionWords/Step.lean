import BlockFlow.Impl.Fair.CorrectionWords.Prepare
import BlockFlow.Impl.Fair.CorrectionWords.UpdateWord

/-! # A correction step on the word machine

A cut ends correction with a failure flag. A flow causes exactly
one residual update and leaves the next contraction ready.
-/

namespace BlockFlow.Impl.Fair.CorrectionWords
open Engine Engine.RationalWords MachineKit.Control WeightLoop

abbrev Output := Nat × Input
def isFlow (x : Routed) := x.1.1.1 = 0
instance : DecidablePred isFlow := fun x => Nat.decEq _ _

def success (x : Input) : Output := (1,x)
def failure (x : Routed) : Output := (0,x.2)

def finish (x : Routed) := if isFlow x then success (update x) else failure x
def output (x : Input) := finish (routed (ready x))
def finishPlan : Algorithm finish :=
  Algorithm.branch isFlow (updatePlan.map success) (.act failure)

def charged : Algorithm ready := ⟨prepare.kernel,pricePrep,prepares⟩
def program : Algorithm output := (charged.thenDo dispatch).thenDo finishPlan
def work (x : Input) := pricePrep x + routePrice (ready x) + (1+max (cost x+1) 1)

theorem solves : program.kernel.Solves (fun x y => y = output x) work := program.correct

set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

instance : Growth work := by
  letI := prepCode.nextGrowth prepares routePrice
  unfold work
  infer_instance

attribute [charge_atom] work

noncomputable def tree : InvariantProgram program.kernel :=
  .thenDo (.thenDo (.cached prepCode prepTree) (.cached routeCode routeTree))
    (.branch isFlow (.thenDo (.cached updateCode updateTree) (.infer (Kernel.act success)))
      (.infer (Kernel.act failure)))

noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.CorrectionWords
