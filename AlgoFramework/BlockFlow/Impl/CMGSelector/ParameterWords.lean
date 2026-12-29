import BlockFlow.Impl.CMGSelector.ThresholdWords
import Engine.RationalRegistersFixed

/-! # Fixed physical selector parameters

The threshold stage has five fixed arithmetic operations:
half the energy, nine times the mass, their radius quotient,
half the mass, and the far squared threshold. A checked
register tape computes them once. The sign orientation reads
the exact half-energy comparison from the completed bank.
-/

namespace BlockFlow.Impl.CMGSelector.ParameterWords

open Engine Engine.RationalWords MachineKit.Control

abbrev Input := Nat × Words × Words × Words
abbrev Params := Nat × Nat × Words × Words × Words

def cap (x : Input) : Nat := x.1

def reg (x : Input) (i : Nat) : Words :=
  if i = 0 then x.2.1 else if i = 1 then x.2.2.1 else if i = 2 then x.2.2.2
  else if i = 3 then ((2,0),1) else if i = 4 then ((9,0),1) else if i = 5 then ((9,0),4) else zero

def instruction (i : Nat) : Registers.Instruction :=
  if i = 0 then (4,6,1,3) else if i = 1 then (3,7,4,0) else if i = 2 then (4,8,1,7)
  else if i = 3 then (4,9,0,3) else (3,10,5,8)

def output (x : Input) : Registers.Input := Registers.output (Registers.Fixed.seed cap 5 11 instruction reg x)

def plan : Algorithm output := Registers.Fixed.program cap 5 11 instruction reg

def work (x : Input) : Nat := Registers.Fixed.charge cap 5 11 x

theorem solves : plan.kernel.Solves (fun x y => y = output x) work := Registers.Fixed.program_solves cap 5 11 instruction reg

def params (z : Registers.Input) : Params :=
  let xs := z.2.2
  (z.2.1,if ThresholdWords.wordLe (Coordinates.read xs 6) (Coordinates.read xs 2) then 0 else 1,
    Coordinates.read xs 8,Coordinates.read xs 10,Coordinates.read xs 9)

instance : Growth work := by unfold work Registers.Fixed.charge cap Guard.work Guard.cap; dsimp only; infer_instance
attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel := Registers.Fixed.tree cap 5 11 instruction reg

set_option maxHeartbeats 12000000 in
-- The fixed tape is compiled from its eleven local fields.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.CMGSelector.ParameterWords
