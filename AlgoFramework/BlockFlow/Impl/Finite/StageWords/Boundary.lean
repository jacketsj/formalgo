import BlockFlow.Impl.Finite.StageWords.BoundaryPrepare
import BlockFlow.Impl.Finite.StageWords.Penalty
import BlockFlow.Impl.Finite.StageWords.Double

/-! Complete deterministic physical stage boundary. Penalty
stages run the exact retained fraction update. Objective stages
execute the actual physical integer exit, then perform the
exact retry doubling or return a terminal decision. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Boundary
open Engine MachineKit.Control BlockFlow.MaxFlow.GridWords

abbrev ReplyInput := Decision.Result × Input

def penaltyOutput (x : Input) : Result :=
  (x.1,0,Penalty.output (ell x,x.2),[])

def penaltyPlan : Algorithm penaltyOutput :=
  let p := (Penalty.plan.first Env).prepare (fun x : Input => ((ell x,x.2),x.1))
  let a := Algorithm.appendRowsNat (fun _ : Cursor × Env => 0) (fun _ => 0)
  (p.thenDo a).map (fun z => (z.1.2,0,z.1.1,z.2))

-- Sketch: One actual penalty update and an explicit empty
-- witness allocation, with two constant frames.
theorem penaltyPlan_cost (x : Input) : penaltyPlan.cost x≤Penalty.work (ell x,x.2)+3 := by
  change 1+Penalty.plan.cost (ell x,x.2)+(0+1)+1≤_
  rw [Penalty.plan_cost]
  omega

def code (z : ReplyInput) := z.1.1
def mayDouble (z : ReplyInput) : Prop := z.2.2.1.2.1 < 12*ell z.2

instance (z : ReplyInput) : Decidable (mayDouble z) := inferInstanceAs
  (Decidable (z.2.2.1.2.1 < 12*ell z.2))

def terminal (tag : ℕ) (z : ReplyInput) : Result := (z.2.1,tag,z.2.2,z.1.2)

def retryOutput (z : ReplyInput) : Result :=
  (z.2.1,0,Double.output (ell z.2,z.2.2),z.1.2)

def retryPlan : Algorithm retryOutput :=
  ((Double.plan.first (Env × List ℕ)).prepare
    (fun z : ReplyInput => ((ell z.2,z.2.2),(z.2.1,z.1.2)))).map
      (fun z => (z.2.1,0,z.1,z.2.2))

def cappedRetryPlan : Algorithm (fun z : ReplyInput =>
    if mayDouble z then retryOutput z else terminal 1 z) :=
  Algorithm.branch mayDouble retryPlan (Algorithm.act (terminal 1))

def negativeOrRetryPlan : Algorithm (fun z : ReplyInput =>
    if code z=1 then terminal 2 z else if mayDouble z then retryOutput z else terminal 1 z) :=
  Algorithm.branch (fun z => code z=1) (Algorithm.act (terminal 2)) cappedRetryPlan

def replyOutput (z : ReplyInput) : Result :=
  if code z=2 then terminal 3 z else if code z=1 then terminal 2 z
  else if mayDouble z then retryOutput z else terminal 1 z

def replyPlan : Algorithm replyOutput :=
  Algorithm.branch (fun z => code z=2) (Algorithm.act (terminal 3)) negativeOrRetryPlan

-- Sketch: Terminal branches are a fixed retained-frame change.
-- The longest branch performs exactly one actual price doubling,
-- its two frames and the three public decision tests.
theorem replyPlan_cost (z : ReplyInput) :
    replyPlan.cost z≤3*(Double.prices (ell z.2,z.2.2)).length+12 := by
  change 1+max 1 (1+max 1 (1+max (1+Double.plan.cost (ell z.2,z.2.2)+1) 1))≤_
  rw [Double.plan_cost]
  have h (k : ℕ) : 1+max 1 (1+max 1 (1+max (1+(3*k+7)+1) 1))≤3*k+12 := by
    have h₁ : 1≤1+(3*k+7)+1 := by omega
    have h₂ : 1≤1+(1+(3*k+7)+1) := by omega
    have h₃ : 1≤1+(1+(1+(3*k+7)+1)) := by omega
    rw [max_eq_left h₁,max_eq_right h₂,max_eq_right h₃]
    omega
  exact h _

def objectiveOutput (x : Input) : Result := replyOutput (PhysicalExit.output (exitInput x),x)
def objectivePlan : Algorithm objectiveOutput := objectiveExitPlan.thenDo replyPlan

/-- Complete physical stage boundary with the public phase tag. -/
def output (x : Input) : Result :=
  if x.2.1.1=0 then penaltyOutput x else objectiveOutput x

def plan : Algorithm output := Algorithm.branch (fun x : Input => x.2.1.1=0) penaltyPlan objectivePlan

/-- All-path physical stage allowance. The upper bound includes
both possible phase paths and all independent field copies. -/
def work (x : Input) :=
  ClonePlan.work x+6*m x+3*n x+PhysicalExit.work (exitInput x)+
    3*(Double.prices (ell x,x.2)).length+Penalty.work (ell x,x.2)+29

-- Sketch: Compose the objective clone/slice/exit/reply allowance
-- with the independent exact penalty transition and phase test.
theorem plan_cost (x : Input) : plan.cost x≤work x := by
  have hp := penaltyPlan_cost x
  have he := objectiveExitPlan_cost x
  have hr := replyPlan_cost (PhysicalExit.output (exitInput x),x)
  change 1+max (penaltyPlan.cost x)
    (objectiveExitPlan.cost x+replyPlan.cost (PhysicalExit.output (exitInput x),x))≤_
  have hmax : max (penaltyPlan.cost x)
      (objectiveExitPlan.cost x+replyPlan.cost (PhysicalExit.output (exitInput x),x))≤
      penaltyPlan.cost x+(objectiveExitPlan.cost x+replyPlan.cost (PhysicalExit.output (exitInput x),x)) :=
    max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  change replyPlan.cost (PhysicalExit.output (exitInput x),x)≤3*(Double.prices (ell x,x.2)).length+12 at hr
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

end BlockFlow.Impl.Finite.Outer.StageWords.Boundary
