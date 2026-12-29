import BlockFlow.Impl.Fair.WeightRequest

/-!
# One complete weight round

A reply provides a cut flag and mask, a flow, and vertex errors.
Keep the mask. Add the flow to a private accumulator and distribute
the errors to the signed update. For a cut, neither numerical result
is observed and the guard prevents any subsequent round.
-/

namespace BlockFlow.Impl.Fair.WeightLoop

open Engine Engine.RationalWords

abbrev Saved := UpdateWords.Input × Nat × Static × Mask
abbrev Next := UpdateWords.Input × Carry

def addition (z : Reply) : ZipFold.Input :=
  let c := z.2.2.2
  ((cap c.2.1,c.2.1.1.1.1.length,1,z.1.2.1),1,c.2.2.2)

def update (z : Reply) : UpdateWords.Input :=
  let p := z.2.1
  let c := z.2.2.2
  ((cap c.2.1,(z.1.2.2,p.1.1),p.1.2),p.2,z.2.2.1)

def retained (z : Reply) : Saved :=
  let c := z.2.2.2
  (update z,c.1-1,c.2.1,z.1.1.1,z.1.1.2.2)

def combine (z : Reply) : Next :=
  let y := retained z
  (y.1,y.2.1,y.2.2.1,y.2.2.2,(ZipFold.output (addition z)).2.2)

def combinePlan : Algorithm combine :=
  ((Balance.subtract.first Saved).prepare
    (fun z => (addition z,retained z))).map
      (fun y => (y.2.1,y.2.2.1,y.2.2.2.1,y.2.2.2.2,y.1.2.2))

def step (x : State) := advance (combine (reply (request x)))

def stepPlan : Algorithm step :=
  ((requestPlan.thenDo replyPlan).thenDo combinePlan).thenDo advancePlan

@[simp] theorem fuel_step (x : State) : (step x).1.1 = x.1.1 - 1 := rfl

@[simp] theorem static_step (x : State) : (step x).1.2.1 = x.1.2.1 := rfl

@[simp] theorem mask_step (x : State) :
    (step x).1.2.2.1 = ((reply (request x)).1.1.1,(reply (request x)).1.1.2.2) := rfl

theorem sum_step (x : State) :
    (step x).1.2.2.2 = (ZipFold.output (addition (reply (request x)))).2.2 := rfl

theorem pairs_step (x : State) :
    (step x).2 = (UpdateWords.output (update (reply (request x)))).2.2 := rfl

end BlockFlow.Impl.Fair.WeightLoop
