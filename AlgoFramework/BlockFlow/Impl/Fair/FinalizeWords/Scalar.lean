import Engine.RationalGuardWord
import MachineKit.Retain
import BlockFlow.Impl.Fair.WeightLayout

/-! # Finalization constants from guarded scalar chains

All scalar steps retain the arithmetic cap. Both uses of the
reciprocal have total division semantics, including zero.
-/

namespace BlockFlow.Impl.Fair.FinalizeWords
open Engine Engine.RationalWords MachineKit.Control WeightLoop

abbrev Field := Nat × Words

def scalar (x : Guard.Input) : Field := (x.1,(Guard.run x).2.1)
def emit (y : Service.Reply × Nat) : Field := (y.2,y.1.2.1)
def guard : Algorithm Guard.run := ⟨Guard.plan.kernel,Guard.work,Guard.solves⟩
def scalarPlan : Algorithm scalar :=
  ((guard.first Nat).prepare (fun x : Guard.Input => (x,x.1))).map emit

noncomputable def scalarTree : InvariantProgram scalarPlan.kernel :=
  .thenDo (.thenDo (.infer _) (.retain Guard.code Guard.tree Nat)) (.infer (Kernel.act emit))

noncomputable def scalarCode := compile_invariant_region(scalarTree)

def inv (x : Field) : Guard.Input := (x.1,4,((1,0),1),x.2)
def plusOne (x : Field) : Guard.Input := (x.1,1,((1,0),1),x.2)
def eighth (x : Field) : Guard.Input := (x.1,4,x.2,((8,0),1))
def twice (x : Field) : Guard.Input := (x.1,3,((2,0),1),x.2)
def fraction (x : Field) : Guard.Input := (x.1,4,x.2,((24,0),1))

def shrink (x : Field) := scalar (inv (scalar (plusOne (scalar (eighth x)))))
def rate (x : Field) := scalar (inv (scalar (twice x)))
def reserve (x : Field) := scalar (fraction x)

def shrinkPlan : Algorithm shrink :=
  ((scalarPlan.prepare eighth).thenDo (scalarPlan.prepare plusOne)).thenDo (scalarPlan.prepare inv)
def ratePlan : Algorithm rate :=
  (scalarPlan.prepare twice).thenDo (scalarPlan.prepare inv)
def reservePlan : Algorithm reserve := scalarPlan.prepare fraction

def fee (c : Nat) := 1+(1+Guard.work (c,0,zero,zero)+1)
theorem shrink_price (x : Field) :
    shrinkPlan.cost x = fee x.1 + fee x.1 + fee x.1 := rfl
theorem rate_price (x : Field) : ratePlan.cost x = fee x.1 + fee x.1 := rfl
theorem reserve_price (x : Field) : reservePlan.cost x = fee x.1 := rfl

noncomputable def shrinkTree : InvariantProgram shrinkPlan.kernel :=
  .thenDo (.thenDo (.thenDo (.infer (Kernel.act eighth)) (.cached scalarCode scalarTree))
    (.thenDo (.infer (Kernel.act plusOne)) (.cached scalarCode scalarTree)))
    (.thenDo (.infer (Kernel.act inv)) (.cached scalarCode scalarTree))

noncomputable def rateTree : InvariantProgram ratePlan.kernel :=
  .thenDo (.thenDo (.infer (Kernel.act twice)) (.cached scalarCode scalarTree))
    (.thenDo (.infer (Kernel.act inv)) (.cached scalarCode scalarTree))

noncomputable def reserveTree : InvariantProgram reservePlan.kernel :=
  .thenDo (.infer (Kernel.act fraction)) (.cached scalarCode scalarTree)

end BlockFlow.Impl.Fair.FinalizeWords
