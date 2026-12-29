import Engine.RationalScatterFoldWord

/-! # Two-endpoint sparse rational scan

A record carries two target indices, their scalar operation tags,
and one shared edge value. The controller reads each record at
two consecutive virtual indices. No expanded incidence list or
vertex-by-edge table is allocated. The first write is visible
to the second, so equal endpoints are treated correctly.
-/

namespace Engine.RationalWords.EndpointFold

abbrev Record := Nat × Nat × Nat × Nat × Words
abbrev Records := List Record
abbrev Table := Nat × Records
abbrev Input := ScatterFold.Input Table

def read (xs : Records) (i : Nat) : Record := (xs[i]?).getD (0,0,1,1,zero)

def size (xs : Table) : Nat := 2*xs.1

def term (xs : Table) (i : Nat) : ScatterFold.Update :=
  let r := read xs.2 (i/2)
  if i%2 = 0 then (r.1,r.2.2.1,r.2.2.2.2)
  else (r.2.1,r.2.2.2.1,r.2.2.2.2)

def output := ScatterFold.output size term
def work := ScatterFold.work size
def controller := ScatterFold.controller size term

-- Sketch: Two virtual positions per edge read the same record,
-- select the two endpoints in order, and retain one table.
theorem solves : controller.Solves (fun x y => y = output x) work :=
  ScatterFold.solves size term

theorem work_eq (x : Input) : work x =
    2*x.1.2.1*(Guard.work (x.1.1,0,zero,zero)+4)+3 := rfl

open MachineKit.Control

set_option synthInstance.maxHeartbeats 200000 in
instance : Growth work := by
  unfold work ScatterFold.work size Guard.work Guard.cap
  dsimp only
  infer_instance

attribute [charge_atom] work

noncomputable def tree : InvariantProgram controller := ScatterFold.tree size term

noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end Engine.RationalWords.EndpointFold
