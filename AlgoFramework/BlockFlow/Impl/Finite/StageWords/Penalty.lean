import BlockFlow.Impl.Finite.StageWords.Data
import Engine.Tabulate
import MachineKit.FunctionPlans
import MachineKit.WordDispatch

/-! Actual penalty-stage transition on flat fraction-pair arrays.
Halving doubles every original positive denominator. At the
public penalty cap, both penalty arrays are explicitly replaced
by zero fractions. The persistent point and tau are carried
through the transition exactly once. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Penalty
open Engine MachineKit.Control

abbrev Input := ℕ × Cursor
abbrev BatchInput := (ℕ × ℕ) × List FractionWords

def index (x : Input) := x.2.1.2.1

def entry (x : BatchInput) (i : ℕ) : FractionWords :=
  let q := Coordinates.read x.2 i
  if x.1.1 < 8*x.1.2 then (q.1,2*q.2) else (0,1)

def batchOutput (x : BatchInput) := (List.range x.2.length).map (entry x)
def batchPlan : Algorithm batchOutput :=
  (Algorithm.tabulateAction (fun x : BatchInput => x.2.length) entry).congr (fun _ => rfl)

-- Sketch: Every actual fraction receives one fixed arithmetic
-- callback, including zeroing the two stored words on a drop.
theorem batchPlan_cost (x : BatchInput) : batchPlan.cost x=3*x.2.length+5 := by
  change (x.2.length+1)+(2*x.2.length+3)+1=_
  omega

def flowInput (x : Input) : BatchInput := ((index x,x.1),x.2.2.2.2.1)
def slackInput (x : Input) : BatchInput := ((index x,x.1),x.2.2.2.2.2)

def output (x : Input) : Cursor :=
  let k := index x
  let ell := x.1
  let tag := if k < 8*ell then 0 else 1
  let j := if k < 8*ell then k+1 else 0
  ((tag,j,169*ell),x.2.2.1,(x.2.2.2.1,batchOutput (flowInput x),batchOutput (slackInput x)))

/-- Two actual fraction passes, with fixed retained frames for
the unchanged persistent point and original tau. -/
def plan : Algorithm output :=
  let frame := Algorithm.act (fun x : Input =>
    (flowInput x,slackInput x,(x.1,index x,x.2.2.1,x.2.2.2.1)))
  let p := batchPlan.first (BatchInput × (ℕ × ℕ × PointWords × FractionWords))
  let q := (batchPlan.first (List FractionWords × (ℕ × ℕ × PointWords × FractionWords))).prepare
    (fun z : List FractionWords × BatchInput × (ℕ × ℕ × PointWords × FractionWords) =>
      (z.2.1,z.1,z.2.2))
  ((frame.thenDo p).thenDo q).map (fun z =>
    let ell := z.2.2.1
    let k := z.2.2.2.1
    let tag := if k < 8*ell then 0 else 1
    let j := if k < 8*ell then k+1 else 0
    ((tag,j,169*ell),z.2.2.2.2.1,(z.2.2.2.2.2,z.2.1,z.1)))

def work (x : Input) := 3*(flowInput x).2.length+3*(slackInput x).2.length+13

-- Sketch: Two actual array materializations and the three
-- constant-size frame operations.
theorem plan_cost (x : Input) : plan.cost x=work x := by
  change 1+batchPlan.cost (flowInput x)+(1+batchPlan.cost (slackInput x))+1=_
  rw [batchPlan_cost,batchPlan_cost]
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := by
  apply plan.correct.bound
  intro x
  rw [plan_cost]

instance : Growth work := by unfold work flowInput slackInput; dsimp only; infer_instance

set_option maxHeartbeats 4000000 in
build_word compiled from solves

end BlockFlow.Impl.Finite.Outer.StageWords.Penalty
