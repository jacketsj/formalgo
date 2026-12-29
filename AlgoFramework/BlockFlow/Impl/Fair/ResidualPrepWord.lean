import BlockFlow.Impl.Fair.ResidualBoxWord
import BlockFlow.Impl.Fair.ResidualScanWord

/-! # Compute the box and stopping value in one word program

Transfer the mask and directed edge buffer directly to the scan.
The immutable capacities and current flow remain available to the caller.
-/

namespace BlockFlow.Impl.Fair.ResidualPrep
open Engine Engine.RationalWords MachineKit.Control

abbrev Input := ResidualBoxWords.Input
abbrev Edges := ResidualBoxWords.Edges
abbrev Saved := Words × List (Nat × Nat) × List Words × List Words
abbrev Output := Words × Edges × Input

def place (z : Edges × Input) : ResidualScan.Input × Saved :=
  ((z.2.1,z.2.2.2.1.2.length,z.1,z.2.2.2.1.1),z.2.2.1,z.2.2.2.1.2,z.2.2.2.2)

def finish (z : ResidualScan.Output × Saved) : Output :=
  let p := z.1.1
  (z.1.2.2,p.2.2.1,p.1,z.2.1,(p.2.2.2,z.2.2.1),z.2.2.2)

def request (x : Input) := place (ResidualBoxWords.output x)
def output (x : Input) := finish (ResidualScan.output (request x).1,(request x).2)

def box : Algorithm ResidualBoxWords.output :=
  ⟨ResidualBoxWords.plan.kernel,ResidualBoxWords.work,ResidualBoxWords.solves⟩

def plan : Algorithm output :=
  ((box.map place).thenDo (ResidualScan.plan.first Saved)).map finish

def work (x : Input) :=
  ResidualBoxWords.work x + 1 + ResidualScan.work (request x).1 + 1

theorem solves : plan.kernel.Solves (fun x y => y = output x) work :=
  plan.correct

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
instance : Growth work := by
  unfold work ResidualScan.work IndexFold.work ResidualScan.start
    ResidualScan.size request place Guard.work Guard.cap
  simp only [ResidualBoxWords.output,ResidualBoxWords.publish,ResidualBoxWords.prepared]
  infer_instance

attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.thenDo (.cached ResidualBoxWords.code ResidualBoxWords.tree)
    (.infer (Kernel.act place))) (.retain ResidualScan.code ResidualScan.tree Saved))
      (.infer (Kernel.act finish))

set_option maxHeartbeats 6000000 in
-- Retain the original graph and the flow across the directed scan.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.ResidualPrep
