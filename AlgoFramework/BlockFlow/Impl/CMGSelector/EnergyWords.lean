import BlockFlow.Impl.CMGSelector.MomentWords

/-! # Physical centered-energy contributions

A guarded three-operation circuit computes the centered
coordinate, its square, and its weighted square for each
active vertex. The sign of the canonical centered numerator
selects its negative-energy contribution without evaluating
a dense matrix or scanning outside the active list.
-/

namespace BlockFlow.Impl.CMGSelector.EnergyWords

open Engine Engine.RationalWords MachineKit.Control

abbrev Param := List Words × List Words × Words
abbrev Input := RegisterBatch.Env Param Nat
abbrev Output := RegisterBatch.Input Param Nat PairSum.Row

def field (p : Param) (v i : Nat) : Words :=
  if i = 0 then Coordinates.read p.1 v else if i = 1 then Coordinates.read p.2.1 v
  else if i = 2 then p.2.2 else zero

def instruction (i : Nat) : Registers.Instruction :=
  if i = 0 then (2,3,1,2) else if i = 1 then (3,4,3,3) else (3,5,0,4)

def observe (a : Registers.Acc) : PairSum.Row :=
  let q := Coordinates.read a.2 3
  let e := Coordinates.read a.2 5
  (a.1,e,if q.1.1 < q.1.2 then e else zero)

-- Sketch: Weight, projection and mean are existing bounded
-- inputs. All remaining fixed registers start at zero.
theorem fieldBound : RegisterBatch.FieldBound field := by
  intro M p v hM hp hv i
  obtain ⟨h₁,h⟩ := SizeOK.pair_iff.mp hp
  obtain ⟨h₂,h₃⟩ := SizeOK.pair_iff.mp h
  unfold field
  split_ifs
  · exact SizeOK.rowGet h₁ (RegisterBatch.defaultFits hM)
  · exact SizeOK.rowGet h₂ (RegisterBatch.defaultFits hM)
  · exact h₃
  · exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
      SizeOK.nat_iff.mpr (by omega)⟩,SizeOK.nat_iff.mpr hM⟩

theorem observeBound : RegisterBatch.ObservationBound observe := by
  intro M a hM ha
  have he := RegisterBatch.readFits hM ha 5
  refine SizeOK.pair_iff.mpr ⟨(SizeOK.pair_iff.mp ha).1,SizeOK.pair_iff.mpr ⟨he,?_⟩⟩
  split
  · exact he
  · exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
      SizeOK.nat_iff.mpr (by omega)⟩,SizeOK.nat_iff.mpr hM⟩

def build (x : Input) : Output := RegisterBatch.build 3 6 field observe instruction x

def work (x : Input) := RegisterBatch.buildWork 3 6 x

def plan : Algorithm build := RegisterBatch.buildPlan 3 6 field observe instruction

theorem solves : plan.kernel.Solves (fun x y => y = build x) work :=
  RegisterBatch.buildSolves 3 6 field observe instruction

instance : Growth work := RegisterBatch.buildGrowth 3 6
attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel :=
  RegisterBatch.buildTree 3 6 field observe instruction fieldBound observeBound MomentWords.defaultBound

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 2000000 in
-- The active rows reuse one guarded energy circuit.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.CMGSelector.EnergyWords
