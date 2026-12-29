import Engine.RationalGuardWord
import Engine.RationalOrientedBox
import MachineKit.Retain

/-! # Assemble a routing demand from the measured residual

The amount is half the cut residual. Both terminal tests are
explicit, so coincident terminals have a zero demand vector.
-/

namespace BlockFlow.Impl.Fair.TargetWords
open Engine Engine.RationalWords MachineKit.Control

abbrev Ends := Nat × Nat × Nat
abbrev Input := Nat × Words × Ends
abbrev Stage := Words × Ends
abbrev Output := Words × List Words

def cell (z : Stage) (i : Nat) : Words :=
  if i = z.2.2.1 then
    if i = z.2.2.2 then zero else OrientedBox.opposite z.1
  else if i = z.2.2.2 then z.1 else zero

def request (x : Input) : Guard.Input := (x.1,4,x.2.1,((2,0),1))

def stage (x : Input) : Stage := ((Guard.run (request x)).2.1,x.2.2)

def output (x : Input) : Output :=
  let z := stage x
  (z.1,(List.range z.2.1).map (cell z))

def half : Algorithm stage :=
  (((⟨Guard.plan.kernel,Guard.work,Guard.solves⟩ : Algorithm Guard.run).first Ends).prepare
    (fun x : Input => (request x,x.2.2))).map (fun z => (z.1.2.1,z.2))

def fill := (Algorithm.fillRows (fun z : Stage => z.2.1) cell).map (fun z => (z.1.1,z.2))

def plan : Algorithm output := half.thenDo fill

def work (x : Input) := 1 + Guard.work (request x) + 1 +
    (x.2.2.1 + 1 + (2*x.2.2.1+3) + 1)

theorem solves : plan.kernel.Solves (fun x y => y = output x) work := plan.correct

instance : Growth work := by
  unfold work Guard.work Guard.cap request
  dsimp only
  infer_instance

attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.thenDo (.infer _) (.retain Guard.code Guard.tree Ends)) (.infer _))
    (.infer fill.kernel)

set_option maxHeartbeats 4000000 in
-- The division reuses the checked scalar service before the array fill.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.TargetWords
