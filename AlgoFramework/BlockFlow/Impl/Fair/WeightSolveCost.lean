import BlockFlow.Impl.Fair.WeightSolvePlan

/-! The final division uses the same graph dimensions as initialization. -/

namespace BlockFlow.Impl.Fair.WeightLoop.Solve
open Engine Engine.RationalWords MachineKit.Control

theorem run_static (k : Nat) (s : State) : (run k s).1.2.1 = s.1.2.1 := by
  unfold run
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [Countdown.run]
    split
    · rw [ih,static_step]
    · rfl

def work (x : Input) :=
  let m := x.2.1.1.1.length
  3*m+3*rowCount x.2+10 + (x.1*(fee x.2+2)+1) + (3*m+sumPrice x.2+6)

theorem init_cost (x : Input) :
    initPlan.cost x = 3*x.2.1.1.1.length+3*rowCount x.2+10 := by
  let m := x.2.1.1.1.length
  let r := rowCount x.2
  change 1 + (m+1+(2*m+3)) + (r+1+(2*r+3))+1 = _
  unfold r m
  omega

theorem finish_cost (x : Mid) :
    finishPlan.cost x = 3*x.1.1.2.1.1.1.1.length+sumPrice x.1.1.2.1+6 := by
  let m := x.1.1.2.1.1.1.1.length
  change m+1+(2*m+3)+1+sumPrice x.1.1.2.1+1 = _
  unfold m
  omega

theorem program_cost (x : Input) : program.cost x = work x := by
  let y := WeightLoop.output (init x).1
  have hs : y.1.2.1 = x.2 := run_static x.1 (init x).1
  change initPlan.cost x + WeightLoop.work (init x).1 + finishPlan.cost (y,x.1) = _
  rw [init_cost,finish_cost]
  dsimp only
  rw [hs]
  rfl

theorem solves : program.kernel.Solves (fun x y => y = result x) work :=
  program.correct.bound fun x => (program_cost x).le

attribute [charge_atom] work

set_option synthInstance.maxSize 8192 in
instance : Growth work := by
  haveI : Growth (fun x : Input => fee x.2) := Growth.snd fee
  haveI : Growth (fun x : Input => sumPrice x.2) := Growth.snd sumPrice
  unfold work rowCount
  dsimp only
  infer_instance

end BlockFlow.Impl.Fair.WeightLoop.Solve
