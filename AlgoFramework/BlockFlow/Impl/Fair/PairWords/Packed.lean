import BlockFlow.Impl.Fair.PairWords.Program
import BlockFlow.Impl.Fair.PairWords.Caps

/-! # Construct the dynamic grids before the two physical routing schedules

Only the input denominator, two public power caps and the iteration
counts are needed. The shared denominator of the result survives
the call for use by the matching pass.
-/

namespace BlockFlow.Impl.Fair.PairWords.Packed
open Engine Engine.RationalWords MachineKit.Control

abbrev Limits := Nat × Nat × Nat × Nat × Nat
abbrev Input := Front.Graph × ProgressWords.Tables × Front.Column × Front.Parameters × Limits
abbrev Output := PairWords.Output × Nat
abbrev Ready := PairWords.Input × Nat

def request (x : Input) : Caps.Input :=
  let a := x.2.2.2.1
  let b := x.2.2.2.2
  (x.1.2.1,a.2.2.1,b.1,b.2.1,b.2.2.1,a.2.2.2.2,b.2.2.2)

def assemble (z : Caps.Output × Input) : Ready :=
  let x := z.2
  (((x.1,x.2.1,x.2.2.1,x.2.2.2.1,z.1.1),z.1.2.1),z.1.2.2)

def ready (x : Input) := assemble (Caps.output (request x),x)
def finish (x : Ready) : Output := (PairWords.output x.1,x.2)
def output (x : Input) := finish (ready x)

def cap : Algorithm Caps.output := ⟨Caps.plan.kernel,Caps.work,Caps.solves⟩
def prepare : Algorithm ready :=
  ((cap.first Input).prepare (fun x => (request x,x))).map assemble
def pairPlan : Algorithm PairWords.output :=
  ⟨PairWords.plan.kernel,PairWords.work,PairWords.solves⟩
def plan : Algorithm output := prepare.thenDo (pairPlan.first Nat)

def prepPrice (x : Input) := 1+Caps.work (request x)+1
def work (x : Input) := prepPrice x+PairWords.work (ready x).1

theorem prepares : prepare.kernel.Solves (fun x y => y = ready x) prepPrice := prepare.correct
theorem solves : plan.kernel.Solves (fun x y => y = output x) work := plan.correct

set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

instance : Growth prepPrice := by
  unfold prepPrice Caps.work request
  simp only [Caps.mass,Caps.m,Caps.N,Caps.C,Caps.Bcap,FinalizeWords.fee,Guard.work,Guard.cap]
  infer_instance

noncomputable def prepTree : InvariantProgram prepare.kernel :=
  .thenDo (.thenDo (.infer _) (.retain Caps.code Caps.tree Input)) (.infer (Kernel.act assemble))
noncomputable def prepCode := compile_invariant_region(prepTree)

instance : Growth work := by
  letI := Growth.fst (B := Nat) PairWords.work
  letI := prepCode.nextGrowth prepares (fun y => PairWords.work y.1)
  unfold work
  infer_instance

attribute [charge_atom] work
noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.cached prepCode prepTree) (.retain PairWords.code PairWords.tree Nat)

noncomputable def code := compile_invariant_region(tree)
build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.PairWords.Packed
