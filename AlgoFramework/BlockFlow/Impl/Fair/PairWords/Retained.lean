import BlockFlow.Impl.Fair.PairWords.Packed
import Engine.ClonePlan

/-! # Retain the auxiliary graph and sparse tables across a fair call

Clone precisely the four sparse arrays and the endpoint list.
The capacity column is consumed by the call. The caller receives
the same graph and tables for subsequent rounds or repair.
-/

namespace BlockFlow.Impl.Fair.PairWords.Retained
open Engine MachineKit.Control

abbrev Shared := Front.Graph × ProgressWords.Tables
abbrev Controls := Front.Parameters × Nat × Nat × Nat × Nat
abbrev Input := Nat × Front.Column × Front.Graph × ProgressWords.Tables × Controls
abbrev Output := Packed.Output × Shared
abbrev Held := Nat × Front.Column × Controls
abbrev Stage := Shared × Held

def stage (x : Input) : Stage :=
  ((x.2.2.1,x.2.2.2.1),x.1,x.2.1,x.2.2.2.2)

def arrange (z : (Shared × Shared) × Held) : Packed.Input × Shared :=
  ((z.1.1.1,z.1.1.2,z.2.2.1,z.2.2.2.1,z.2.1,z.2.2.2.2),z.1.2)

def request (x : Input) : Packed.Input :=
  (x.2.2.1,x.2.2.2.1,x.2.1,x.2.2.2.2.1,x.1,x.2.2.2.2.2)

def output (x : Input) : Output := (Packed.output (request x),x.2.2.1,x.2.2.2.1)

def pair : Algorithm Packed.output := ⟨Packed.plan.kernel,Packed.work,Packed.solves⟩
def copy := ClonePlan.plan Shared
def plan : Algorithm output :=
  (((copy.first Held).prepare stage).map arrange).thenDo (pair.first Shared)

def work (x : Input) := 1+ClonePlan.work (stage x).1+1+Packed.work (request x)

theorem solves : plan.kernel.Solves (fun x y => y = output x) work := plan.correct

set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

def prepare : Algorithm (fun x : Input => (request x,(stage x).1)) :=
  ((copy.first Held).prepare stage).map arrange

def prepPrice (x : Input) := 1+ClonePlan.work (stage x).1+1
theorem prepares : prepare.kernel.Solves (fun x y => y = (request x,(stage x).1)) prepPrice :=
  prepare.correct

instance : Growth prepPrice := by
  unfold prepPrice stage
  simp only [ClonePlan.work_prod,ClonePlan.work_list,ClonePlan.work_nat]
  infer_instance

noncomputable def copyTree : InvariantProgram copy.kernel := .infer _
noncomputable def copyCode := compile_invariant_region(copyTree)
noncomputable def prepTree : InvariantProgram prepare.kernel :=
  .thenDo (.thenDo (.infer (Kernel.act stage)) (.retain copyCode copyTree Held))
    (.infer (Kernel.act arrange))
noncomputable def prepCode := compile_invariant_region(prepTree)

instance : Growth work := by
  letI := Growth.fst (B := Shared) Packed.work
  letI := prepCode.nextGrowth prepares (fun y => Packed.work y.1)
  change Growth (fun x => prepPrice x+Packed.work (request x))
  infer_instance

attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.cached prepCode prepTree) (.retain Packed.code Packed.tree Shared)

noncomputable def code := compile_invariant_region(tree)
build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.PairWords.Retained
