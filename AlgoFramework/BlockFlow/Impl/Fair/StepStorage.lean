import BlockFlow.Impl.Fair.ResidualPrepWord
import BlockFlow.Impl.Fair.TargetWords
import BlockFlow.Impl.Fair.DynamicWord
import BlockFlow.Impl.Fair.AdvanceWord
import Engine.ClonePlan

/-! # Live state and storage at a fair-cut iteration boundary

The residual box input owns the current mask, endpoints, capacities
and flow. The tail holds the rate parameter, round count, balancing
cap, doubled denominator, terminals, two fixed sparse tables and
the accumulated value and call count.
-/

namespace BlockFlow.Impl.Fair.StepWords
open Engine Engine.RationalWords MachineKit.Control WeightLoop

abbrev Control := Words × Nat × Nat × Nat × Nat × Nat
abbrev Tail := (Control × ProgressWords.Tables) × Words × Nat
abbrev Input := ResidualBoxWords.Input × Tail
abbrev Tested := ResidualPrep.Output × Tail
abbrev Output := Nat × Input
abbrev Edges := ResidualBoxWords.Edges

abbrev Header := Nat × Nat × Words × Edges
abbrev Static := Words × Control × ProgressWords.Tables × List (Nat × Nat) × Column
abbrev Extra := (Header × AdvanceWords.Active) × Static
abbrev Ready := DynamicRoute.Input × Extra
abbrev Repeated := ProgressWords.Raw × Edges × Column
abbrev Waiting := TargetWords.Output × Tested

def target (x : Tested) : TargetWords.Input :=
  let p := x.2.1.1
  let b := x.1.2.2
  (b.1,x.1.1,b.2.2.1.1.length,p.2.2.2.2)

def wait (x : Tested) : Waiting := (TargetWords.output (target x),x)

abbrev Single := (Words × Column) × (Nat × Words × Column) × Control × Words × Nat
abbrev Split := Repeated × Single

def splitData (x : Waiting) : Split :=
  let b := x.2.1.2.2
  let a := x.2.2
  (((b.2.2.1,a.1.2),x.2.1.2.1,b.2.2.2.1),x.1,(b.1,b.2.1,b.2.2.2.2),a.1.1,a.2)

def assemble (x : (Repeated × Repeated) × Single) : Ready :=
  let r := x.1.1
  let k := x.1.2
  let t := x.2.1
  let b := x.2.2.1
  let a := x.2.2.2
  let p := a.1
  let req : DynamicRoute.Input :=
    (r.1,p.1,p.2.1,r.2.1,(b.1,p.2.2.1,p.2.2.2.1),t.2,r.2.2)
  let head : Header := (b.1,k.1.1.2.length,t.1,k.2.1)
  (req,(head,k.1.1.1,b.2.2,a.2),b.2.1,p,k.1.2,k.1.1.2,k.2.2)

def ready (x : Tested) :=
  let z := splitData (wait x)
  assemble ((z.1,z.1),z.2)

def waitPlan : Algorithm wait :=
  (TargetWords.plan.first Tested).prepare (fun x => (target x,x))

def prepare : Algorithm ready :=
  ((waitPlan.map splitData).thenDo ((ClonePlan.plan Repeated).first Single)).map assemble

def prepPrice (x : Tested) :=
  1 + TargetWords.work (target x) + 1 + ClonePlan.work (splitData (wait x)).1 + 1

theorem prepares : prepare.kernel.Solves (fun x y => y = ready x) prepPrice :=
  prepare.correct

set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 2000000

instance prepGrowth : Growth prepPrice := by
  unfold prepPrice TargetWords.work target TargetWords.request Guard.work Guard.cap wait splitData
  simp only [ClonePlan.work_prod,ClonePlan.work_nat,ClonePlan.work_list]
  infer_instance

noncomputable def cloneTree : InvariantProgram (ClonePlan.plan Repeated).kernel := .infer _

set_option maxHeartbeats 8000000 in
-- Clone only arrays that both the directed solver and the caller need.
noncomputable def cloneCode := compile_invariant_region(cloneTree)

end BlockFlow.Impl.Fair.StepWords
