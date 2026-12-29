import BlockFlow.Impl.Fair.ProgressWord
import BlockFlow.Impl.Fair.RoutingWord
import MachineKit.Retain
import MachineKit.MobileGrowth

/-! # Directed routing from the current mask and original sparse tables

Pass the box, demand and scalar configuration through the transpose.
Rearrange the three freshly constructed sparse views into a routing
request. The abbreviated graph header shares its endpoints with the
mask scan, so the input only supplies a single endpoint array.
-/

namespace BlockFlow.Impl.Fair.DynamicRoute
open Engine Engine.RationalWords MachineKit.Control WeightLoop

abbrev Config := Nat × Nat × Nat
abbrev Payload := Words × Nat × RoutingWords.Edges × Config × Column × Column
abbrev Input := ProgressWords.Raw × Payload
abbrev Extended := ProgressWords.Output × Payload

def arrange (z : Extended × List Nat) : RoutingWords.Input :=
  let x := z.1
  let p := x.2
  let g := p.2.2.2.1
  let graph : RoutingWords.Graph := (g.1,g.2.1,g.2.2,x.1.2.1.1.2,z.2)
  (p.1,(p.2.1,p.2.2.1,graph,x.1.1.2),
    (p.2.2.2.2.1,x.1.1.1,x.1.2.2),p.2.2.2.2.2)

def request (x : Input) := arrange ((ProgressWords.output x.1,x.2),[])
def finish := (Algorithm.appendRowsNat (fun _ : Extended => 0) (fun _ => 0)).map arrange

def transpose : Algorithm ProgressWords.output :=
  ⟨ProgressWords.program.kernel,ProgressWords.budget,ProgressWords.solves⟩

def prepare : Algorithm request := (transpose.first Payload).thenDo finish
def prepPrice (x : Input) := ProgressWords.budget x.1 + 2

theorem prepares : prepare.kernel.Solves (fun x y => y = request x) prepPrice :=
  prepare.correct

instance prepGrowth : Growth prepPrice := by
  letI := Growth.fst (B := Payload) ProgressWords.budget
  unfold prepPrice
  infer_instance

set_option synthInstance.maxSize 32768

noncomputable def prepTree : InvariantProgram prepare.kernel :=
  .thenDo (.retain ProgressWords.code ProgressWords.tree Payload) (.infer finish.kernel)

set_option maxHeartbeats 5000000 in
-- Compile the layout change after the cached transpose.
noncomputable def prepCode := compile_invariant_region(prepTree)

end BlockFlow.Impl.Fair.DynamicRoute
