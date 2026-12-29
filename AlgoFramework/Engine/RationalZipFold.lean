import Engine.RationalScatterFoldWord

/-! # Elementwise rational arithmetic on aligned arrays

Use the sparse scatter controller for one sequential point update
per coordinate. One operand is the mutable target row, the other
is a read-only aligned array. The caller can transfer ownership of
a temporary numerator array (as in projection normalization) or
explicitly allocate a copy when retaining both original arrays.
-/

namespace Engine.RationalWords.ZipFold

abbrev Data := Nat × Nat × List Words
abbrev Input := ScatterFold.Input Data

def size (p : Data) : Nat := p.1

def term (p : Data) (i : Nat) : ScatterFold.Update :=
  (i,p.2.1,ScatterFold.read p.2.2 i)

def output := ScatterFold.output size term
def work := ScatterFold.work size
def controller := ScatterFold.controller size term

-- Sketch: The indexed scatter visits each target cell once.
-- Its guarded linear charge accounts for every aligned operation.
theorem solves : controller.Solves (fun x y => y = output x) work :=
  ScatterFold.solves size term

open MachineKit.Control

set_option synthInstance.maxHeartbeats 200000 in
-- Growth instance search traverses the complete retained product layout.
instance : Growth work := by
  unfold work ScatterFold.work size Guard.work Guard.cap
  dsimp only
  infer_instance

attribute [charge_atom] work

noncomputable def tree : InvariantProgram controller := ScatterFold.tree size term

noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end Engine.RationalWords.ZipFold
