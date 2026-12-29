import BlockFlow.Impl.Fair.PairWords.FrontCode
import BlockFlow.Impl.Fair.FinalizeWords.Word

/-! # A compiled pair with independent outer and correction schedules

The outer iteration retains the graph endpoints, original capacities
and sparse tables. The forest supplies its postorder. Only the cut
mask is set aside while the same arrays undergo final correction.
-/

namespace BlockFlow.Impl.Fair.PairWords
open Engine Engine.RationalWords MachineKit.Control

abbrev Runtime := Nat × Nat × Nat × Nat
abbrev Input := Front.Input × Runtime
abbrev Stage := Front.Output × Runtime
abbrev Ready := FinalizeWords.Input × List Nat
abbrev Output := Nat × List Nat × List Words

def splitData (z : Stage) : Ready :=
  let a := z.1.1.1
  let b := a.1
  let r := b.2.2.1
  let sides := a.2.1.1.2.2.2.2
  let info : FinalizeWords.Config :=
    ((b.1,z.1.2.2),z.2.1,z.2.2.2)
  let pass : FinalizeWords.BalancePass.Input :=
    ((a.2.2.1,r.1.length,sides),b.1,z.2.2.1,r.2,b.2.2.2.2)
  ((pass,info,a.2.1.2,z.1.2.1,b.2.2.2.1),r.1)

def publish (x : FinalizeWords.Output × List Nat) : Output := (x.1.1,x.2,x.1.2)

def ready (x : Input) := splitData (Front.output x.1,x.2)
def finish (x : Ready) := publish (FinalizeWords.output x.1,x.2)
def output (x : Input) := finish (ready x)

def front : Algorithm Front.output := ⟨Front.plan.kernel,Front.work,Front.solves⟩
def prepare : Algorithm ready := (front.first Runtime).map splitData
def finalize : Algorithm FinalizeWords.output :=
  ⟨FinalizeWords.program.kernel,FinalizeWords.work,FinalizeWords.solves⟩
def finishPlan : Algorithm finish := (finalize.first (List Nat)).map publish
def plan : Algorithm output := prepare.thenDo finishPlan
def prepPrice (x : Input) := Front.work x.1+1
def finishPrice (x : Ready) := FinalizeWords.work x.1+1
def work (x : Input) := prepPrice x + finishPrice (ready x)

theorem prepares : prepare.kernel.Solves (fun x y => y = ready x) prepPrice := prepare.correct
theorem solves : plan.kernel.Solves (fun x y => y = output x) work := plan.correct

set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

noncomputable def prepTree : InvariantProgram prepare.kernel :=
  .thenDo (.retain Front.code Front.tree Runtime) (.infer (Kernel.act splitData))
noncomputable def prepCode := compile_invariant_region(prepTree)

instance prepGrowth : Growth prepPrice := by
  letI := Growth.fst (B := Runtime) Front.work
  unfold prepPrice
  infer_instance

instance endGrowth : Growth finishPrice := by
  letI := Growth.fst (B := List Nat) FinalizeWords.work
  unfold finishPrice
  infer_instance

instance : Growth work := by
  letI := prepCode.nextGrowth prepares finishPrice
  unfold work
  infer_instance

attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.cached prepCode prepTree)
    (.thenDo (.retain FinalizeWords.code FinalizeWords.tree (List Nat)) (.infer (Kernel.act publish)))

noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.PairWords
