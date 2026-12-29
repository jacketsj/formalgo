import MachineTests.InvariantLoop
import MachineKit.QuoteInvariantProgram

/-!
Regression for composition and pair lifting of explicit-invariant
controllers. The quadratic loop carries two independently owned
arrays through both lift directions. A cached mobile region also
composes with a suffix requiring a larger common literal bound.
-/

namespace InvariantProgramTest
open Engine MachineKit.Control InvariantLoopTest

def tree : InvariantProgram (invariantController initial active body answer) :=
  .thenDo (.thenDo (.infer (Kernel.act initial))
    (.loop active loopBound (.expand implementation (.infer actual.kernel))))
    (.infer (Kernel.act answer))

abbrev LiftInput := (List Nat × (Nat × Nat)) × List Nat

def liftedTree := (tree.second (List Nat)).first (List Nat)

def liftedResult (x : LiftInput) : (List Nat × Nat) × List Nat :=
  ((x.1.1,result x.1.2),x.2)

def liftedWork (x : LiftInput) := work x.1.2

theorem liftedSolves :
    (((invariantController initial active body answer).second (List Nat)).first (List Nat)).Solves
      (fun x y => y=liftedResult x) liftedWork := by
  apply ((solves.second (List Nat)).first (List Nat)).refine
  intro x y hy
  change (y.1.2 = result x.1.2 ∧ y.1.1=x.1.1) ∧ y.2=x.2 at hy
  exact Prod.ext (Prod.ext hy.1.2 hy.1.1) hy.2

instance : Growth liftedWork := by unfold liftedWork work; infer_instance
attribute [charge_atom] liftedWork

build_word liftedCompiled from (compile_invariant_program(liftedSolves,liftedTree))
#machine_check liftedCompiled

example : liftedResult (([3,1],(3,4)),[7]) = (([3,1],18),[7]) := by decide

def cachedCode := compile_invariant_region(tree)

def suffix (x : Nat) : Nat := x+123456

def cachedTree := InvariantProgram.thenDo (.cached cachedCode tree) (.infer (Kernel.act suffix))
def cachedWork (x : Nat × Nat) := work x+1

theorem cachedSolves : ((invariantController initial active body answer).map suffix).Solves
    (fun x y => y=suffix (result x)) cachedWork :=
  solves.map suffix (fun _ _ h => congrArg suffix h)

instance : Growth cachedWork := by unfold cachedWork work; infer_instance
attribute [charge_atom] cachedWork

build_word cachedCompiled from (compile_invariant_program(cachedSolves,cachedTree))
#machine_check cachedCompiled

end InvariantProgramTest
