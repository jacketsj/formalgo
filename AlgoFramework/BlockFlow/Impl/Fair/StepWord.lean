import BlockFlow.Impl.Fair.StepContinue

/-! # The residual iteration step on the word machine

A nonpositive measured residual stops immediately. A positive one
runs exactly one directed request. All edges, masks and state arrays
at this boundary are physical word arrays.
-/

namespace BlockFlow.Impl.Fair.StepWords
open Engine MachineKit.Control

def stopped (x : Tested) := x.1.1.1.1 ≤ x.1.1.1.2

instance : DecidablePred stopped := fun x => Nat.decLe _ _

def halt (x : Tested) : Output := (0,x.1.2.2,x.2)
def test (x : Input) : Tested := (ResidualPrep.output x.1,x.2)
def finish (x : Tested) := if stopped x then halt x else next (ready x)
def output (x : Input) := finish (test x)

def testPlan : Algorithm test := ResidualPrep.plan.first Tail
def finishPlan : Algorithm finish :=
  Algorithm.branch stopped (.act halt) (prepare.thenDo routePlan)
def program : Algorithm output := testPlan.thenDo finishPlan

def finishPrice (x : Tested) := 1 + max 1 (prepPrice x + routePrice (ready x))
def work (x : Input) := ResidualPrep.work x.1 + finishPrice (test x)

theorem solves : program.kernel.Solves (fun x y => y = output x) work := program.correct

set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

noncomputable def testTree : InvariantProgram testPlan.kernel :=
  .retain ResidualPrep.code ResidualPrep.tree Tail

noncomputable def testCode := ResidualPrep.code.first Tail

instance finishGrowth : Growth finishPrice := by
  letI := prepCode.nextGrowth prepares routePrice
  unfold finishPrice
  infer_instance

theorem tests : testPlan.kernel.Solves (fun x y => y = test x) (fun x => ResidualPrep.work x.1) :=
  testPlan.correct

instance : Growth work := by
  letI := Growth.fst (B := Tail) ResidualPrep.work
  letI := testCode.nextGrowth tests finishPrice
  unfold work
  infer_instance

attribute [charge_atom] work

noncomputable def tree : InvariantProgram program.kernel :=
  .thenDo (.cached testCode testTree)
    (.branch stopped (.infer (Kernel.act halt))
      (.thenDo (.cached prepCode prepTree) (.cached routeCode routeTree)))

noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.StepWords
