import BlockFlow.MaxFlow.GridWords.Attempt
import BlockFlow.MaxFlow.GridWords.Integral

/-! Complete physical integer-grid exit attempt and terminal
integral branch. The two exact test flags drive the same
three-way decision as the source. Only the successful positive
branch executes the invariant-guided binary recovery. -/

namespace BlockFlow.MaxFlow.GridWords.Decision
open Engine Engine.Library MachineKit.Control

/-- Actual grid attempt data with denominator bit count and
original-edge prefix length. -/
abbrev Input := GridWords.Input × (ℕ × ℕ)
abbrev Attempt := (BlockFlow.Gen.GridCertificate.Words.Input ×
  BlockFlow.Gen.GridCertificate.Words.Result) × (ℕ × ℕ)
abbrev Result := ℕ × List ℕ

/-- Natural code zero is retry, one is a negative decision,
and two carries the certified original-edge integral vector. -/
def recoveryInput (a : Attempt) : Integral.Input :=
  (a.2,a.1.1.1,BlockFlow.Gen.GridCertificate.Words.cost a.1.1,
    BlockFlow.Gen.GridCertificate.Words.flow a.1.1)

def passes (a : Attempt) := a.1.2.2.2.2.1
def positive (a : Attempt) := a.1.2.2.2.2.2

def finish (a : Attempt) : Result :=
  if passes a=0 then (0,[]) else if positive a=0 then (1,[]) else
    (2,Integral.output (recoveryInput a))

def output (x : Input) := finish (GridWords.output x.1,x.2)

def retryPlan : Algorithm (fun _ : Attempt => ((0,[]) : Result)) :=
  (Algorithm.appendRowsNat (fun _ : Attempt => 0) (fun _ => 0)).map (fun a => (0,a.2))

def noPlan : Algorithm (fun _ : Attempt => ((1,[]) : Result)) :=
  (Algorithm.appendRowsNat (fun _ : Attempt => 0) (fun _ => 0)).map (fun a => (1,a.2))

def yesPlan : Algorithm (fun a : Attempt => ((2,Integral.output (recoveryInput a)) : Result)) :=
  (Integral.plan.prepare recoveryInput).map (fun r => (2,r))

def stoppedPlan : Algorithm (fun a : Attempt =>
    if positive a=0 then ((1,[]) : Result) else (2,Integral.output (recoveryInput a))) :=
  Algorithm.branch (fun a => positive a=0) noPlan yesPlan

def finishPlan : Algorithm finish := Algorithm.branch (fun a => passes a=0) retryPlan stoppedPlan

/-- Explicit actual branch composition, returning the three-way
decision code and the original-edge witness only when needed. -/
def plan : Algorithm output := (GridWords.plan.first (ℕ × ℕ)).thenDo finishPlan

-- Sketch: Either short constant branch or the actual complete
-- integral recovery with two flags and two framing operations.
theorem finishPlan_cost (a : Attempt) : finishPlan.cost a≤Integral.work (recoveryInput a)+4 := by
  have h := Integral.plan_cost (recoveryInput a)
  change 1+max 2 (1+max 2 (1+Integral.plan.cost (recoveryInput a)+1))≤_
  rw [max_eq_right (by omega),max_eq_right (by omega)]
  omega

/-- Uniform physical decision budget. The observed repaired
numerator length is the actual lower-shift array length. -/
def work (x : Input) :=
  GridWords.work x.1+ArcRowsWords.work (GridWords.graph x.1)+
    x.2.1*(6*(GridWords.lower x.1).length+5*(GridWords.graph x.1).1+
      13*(GridWords.graph x.1).2.1+30)+3*x.2.2+13

-- Sketch: The physical attempt and possible integral branch
-- use the actual preserved graph and lower-array lengths.
theorem plan_cost (x : Input) : plan.cost x≤work x := by
  have ha := GridWords.plan_cost x.1
  have hf := finishPlan_cost (GridWords.output x.1,x.2)
  have hl := ForestWords.Add.output_length (GridWords.lower x.1,GridWords.shifted x.1)
  change (GridWords.flow x.1).length=(GridWords.lower x.1).length at hl
  change GridWords.plan.cost x.1+finishPlan.cost (GridWords.output x.1,x.2)≤_
  unfold Integral.work EulerWords.BinaryLoop.work EulerWords.BinaryPass.work Integral.loopInput at hf
  change finishPlan.cost (GridWords.output x.1,x.2)≤
    ArcRowsWords.work (GridWords.graph x.1)+1+
    (x.2.1*(6*(GridWords.flow x.1).length+5*(GridWords.graph x.1).1+
      13*(GridWords.graph x.1).2.1+30)+3)+3*x.2.2+5+4 at hf
  rw [hl] at hf
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

attribute [charge_atom] work

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 3000000 in
instance : Growth work := by
  letI : Growth (fun x : Input => GridWords.work x.1) := Growth.fst GridWords.work
  letI : Growth (fun x : Input => ArcRowsWords.work x.1.1) :=
    Growth.comp ArcRowsWords.work (fun x : Input => x.1.1)
      (fun x => Growth.MetricPath.le (u:=fun x : Input => x.1.1) x)
  unfold work GridWords.graph GridWords.lower
  infer_instance

/-- The recovery loop uses its explicit invariant program
within the selected positive branch. -/
noncomputable def yesTree : InvariantProgram yesPlan.kernel :=
  .thenDo (.thenDo (.infer (Kernel.act recoveryInput)) (.cached Integral.code Integral.tree))
    (.infer (Kernel.act (fun r : List ℕ => ((2,r) : Result))))

noncomputable def finishTree : InvariantProgram finishPlan.kernel :=
  .branch (fun a => passes a=0) (.infer retryPlan.kernel)
    (.branch (fun a => positive a=0) (.infer noPlan.kernel) yesTree)

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.infer ((GridWords.plan.first (ℕ × ℕ)).kernel)) finishTree

set_option maxHeartbeats 30000000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.MaxFlow.GridWords.Decision
