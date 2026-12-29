import BlockFlow.Impl.Fair.TargetExact
import BlockFlow.Impl.Fair.WeightLayout
import Engine.RationalBalanceWord

/-! # Prepare the signed terminal demand and route its residual

Use the full accumulated value at the terminals. The endpoint
pass returns the graph and the old flow for use after contraction.
-/

namespace BlockFlow.Impl.Fair.FinalizeWords.BalancePass
open Engine Engine.RationalWords MachineKit.Control WeightLoop

abbrev Edges := List (Nat × Nat)
abbrev Held := Nat × Nat × Edges × Column
abbrev Input := TargetWords.Stage × Held
abbrev Stage := TargetWords.Output × Held

def target (x : TargetWords.Stage) : TargetWords.Output :=
  (x.1,(List.range x.2.1).map (TargetWords.cell x))

def pack (z : Stage × List Nat) : Balance.Saved :=
  let g := z.1.2
  let b := z.1.1.2
  ((g.2.1,b.length,g.2.2.1.length,1,g.2.2.1,g.2.2.2,z.2),g.1,b)

def request (x : Input) := pack ((target x.1,x.2),[])
def output (x : Input) := Balance.output (request x)

def fill : Algorithm target := TargetWords.fill
def arrange := (Algorithm.appendRowsNat (fun _ : Stage => 0) (fun _ => 0)).map pack
def scan : Algorithm Balance.output := ⟨Balance.plan.kernel,Balance.work,Balance.solves⟩
def plan : Algorithm output :=
  ((fill.first Held).thenDo arrange).thenDo scan

def work (x : Input) :=
  let n := x.1.2.1
  n+1+(2*n+3)+1+2+Balance.work (request x)

theorem solves : plan.kernel.Solves (fun x y => y = output x) work := plan.correct

set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

instance : Growth work := by
  unfold work Balance.work EndpointPack.edgeCount EndpointPack.vertexCount Guard.work Guard.cap
    request pack target
  simp only [List.length_map,List.length_range]
  infer_instance

attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.infer (fill.first Held).kernel) (.infer arrange.kernel))
    (.cached Balance.code Balance.tree)

noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.FinalizeWords.BalancePass
