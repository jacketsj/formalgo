import Engine.RationalRegisterFields

/-! Update both signs from the same normalized row error and shared rate. -/

namespace BlockFlow.Impl.Fair.UpdateRows
open Engine Engine.RationalWords MachineKit.Control

abbrev Row := Words × Words × Words × Words
abbrev Env := RegisterBatch.Env Words Row
abbrev Output := RegisterBatch.Input Words Row (Nat × Words × Words)

def field (rate : Words) (r : Row) (i : Nat) : Words :=
  if i = 0 then r.1 else if i = 1 then r.2.1 else if i = 2 then r.2.2.1
  else if i = 3 then r.2.2.2 else if i = 4 then rate else ((1,0),1)

def instruction (i : Nat) : Registers.Instruction :=
  if i = 0 then (3,0,0,1)
  else if i = 1 then (3,0,4,0)
  else if i = 2 then (2,1,5,0)
  else if i = 3 then (1,0,5,0)
  else if i = 4 then (3,2,2,1)
  else (3,3,3,0)

def observe (a : Registers.Acc) :=
  (a.1,Coordinates.read a.2 2,Coordinates.read a.2 3)

theorem fieldBound : RegisterBatch.FieldBound field := by
  intro M d r hM hd hr i
  obtain ⟨h₀,hr⟩ := SizeOK.pair_iff.mp hr
  obtain ⟨h₁,hr⟩ := SizeOK.pair_iff.mp hr
  obtain ⟨h₂,h₃⟩ := SizeOK.pair_iff.mp hr
  unfold field
  split_ifs <;> try assumption
  have hu := SizeOK.nat_iff.mpr hM
  exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr
    ⟨hu, SizeOK.nat_iff.mpr (show 0 < M by omega)⟩,hu⟩

theorem observeBound : RegisterBatch.ObservationBound observe := by
  intro M a hM ha
  exact SizeOK.pair_iff.mpr ⟨(SizeOK.pair_iff.mp ha).1,SizeOK.pair_iff.mpr
    ⟨RegisterBatch.readFits hM ha 2,RegisterBatch.readFits hM ha 3⟩⟩

theorem defaultBound : RegisterBatch.DefaultBound (R := Row) := by
  intro M hM
  have hz := RegisterBatch.defaultFits hM
  exact SizeOK.pair_iff.mpr ⟨hz,SizeOK.pair_iff.mpr ⟨hz,SizeOK.pair_iff.mpr ⟨hz,hz⟩⟩⟩

def build (x : Env) : Output := RegisterBatch.build 6 6 field observe instruction x

def work (x : Env) := RegisterBatch.buildWork 6 6 x

def plan : Algorithm build := RegisterBatch.buildPlan 6 6 field observe instruction

theorem solves : plan.kernel.Solves (fun x y => y = build x) work :=
  RegisterBatch.buildSolves 6 6 field observe instruction

end BlockFlow.Impl.Fair.UpdateRows
