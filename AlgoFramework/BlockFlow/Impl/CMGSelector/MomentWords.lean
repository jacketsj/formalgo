import Engine.RationalRegisterFields
import Engine.RationalPairSum

/-! # Physical first-moment contributions

For every active vertex gather its weight and normalized
projection, compute their guarded exact product in the shared
three-register scratch bank, and store the two contributions.
The separate ordered scalar reductions use the same active
sequence as the represented selector.
-/

namespace BlockFlow.Impl.CMGSelector.MomentWords

open Engine Engine.RationalWords MachineKit.Control

abbrev Param := List Words × List Words
abbrev Input := RegisterBatch.Env Param Nat
abbrev Output := RegisterBatch.Input Param Nat PairSum.Row

def field (p : Param) (v i : Nat) : Words :=
  if i = 0 then Coordinates.read p.1 v else if i = 1 then Coordinates.read p.2 v else zero

def instruction (_ : Nat) : Registers.Instruction := (3,2,0,1)

def observe (a : Registers.Acc) : PairSum.Row :=
  (a.1,Coordinates.read a.2 0,Coordinates.read a.2 2)

-- Sketch: Every gathered operand is a row of an existing
-- weight or projection array, or the fixed canonical zero.
theorem fieldBound : RegisterBatch.FieldBound field := by
  intro M p v hM hp hv i
  obtain ⟨h₁,h₂⟩ := SizeOK.pair_iff.mp hp
  unfold field
  split_ifs
  · exact SizeOK.rowGet h₁ (RegisterBatch.defaultFits hM)
  · exact SizeOK.rowGet h₂ (RegisterBatch.defaultFits hM)
  · exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
      SizeOK.nat_iff.mpr (by omega)⟩,SizeOK.nat_iff.mpr hM⟩

theorem observeBound : RegisterBatch.ObservationBound observe := by
  intro M a hM ha
  exact SizeOK.pair_iff.mpr ⟨(SizeOK.pair_iff.mp ha).1,
    SizeOK.pair_iff.mpr ⟨RegisterBatch.readFits hM ha 0,RegisterBatch.readFits hM ha 2⟩⟩

theorem defaultBound : RegisterBatch.DefaultBound (R := Nat) := by
  intro M hM
  apply SizeOK.nat_iff.mpr
  change 0 < M
  omega

def build (x : Input) : Output := RegisterBatch.build 1 3 field observe instruction x

def work (x : Input) := RegisterBatch.buildWork 1 3 x

def plan : Algorithm build := RegisterBatch.buildPlan 1 3 field observe instruction

theorem solves : plan.kernel.Solves (fun x y => y = build x) work :=
  RegisterBatch.buildSolves 1 3 field observe instruction

instance : Growth work := RegisterBatch.buildGrowth 1 3
attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel :=
  RegisterBatch.buildTree 1 3 field observe instruction fieldBound observeBound defaultBound

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 2000000 in
-- The active rows reuse one guarded product circuit.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.CMGSelector.MomentWords
