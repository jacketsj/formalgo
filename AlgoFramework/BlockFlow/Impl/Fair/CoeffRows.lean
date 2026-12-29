import Engine.RationalRegisterFields

/-! Compute a signed difference times an inverse for each potential row. -/

namespace BlockFlow.Impl.Fair.CoeffRows
open Engine Engine.RationalWords MachineKit.Control

abbrev Row := Words × Words × Words
abbrev Env := RegisterBatch.Env Nat Row
abbrev Output := RegisterBatch.Input Nat Row (Nat × Words)

def field (_ : Nat) (r : Row) (i : Nat) : Words :=
  if i = 0 then r.1 else if i = 1 then r.2.1 else r.2.2

def instruction (i : Nat) : Registers.Instruction :=
  if i = 0 then (2,0,1,0) else (3,0,0,2)

def observe (a : Registers.Acc) := (a.1,Coordinates.read a.2 0)

theorem fieldBound : RegisterBatch.FieldBound field := by
  intro M d r hM hd hr i
  obtain ⟨h₀,hr⟩ := SizeOK.pair_iff.mp hr
  obtain ⟨h₁,h₂⟩ := SizeOK.pair_iff.mp hr
  unfold field
  split_ifs <;> assumption

theorem observeBound : RegisterBatch.ObservationBound observe := by
  intro M a hM ha
  exact SizeOK.pair_iff.mpr ⟨(SizeOK.pair_iff.mp ha).1, RegisterBatch.readFits hM ha 0⟩

theorem defaultBound : RegisterBatch.DefaultBound (R := Row) := by
  intro M hM
  have hz := RegisterBatch.defaultFits hM
  exact SizeOK.pair_iff.mpr ⟨hz,SizeOK.pair_iff.mpr ⟨hz,hz⟩⟩

def build (x : Env) : Output := RegisterBatch.build 2 3 field observe instruction x

def work (x : Env) := RegisterBatch.buildWork 2 3 x

def plan : Algorithm build := RegisterBatch.buildPlan 2 3 field observe instruction

theorem solves : plan.kernel.Solves (fun x y => y = build x) work :=
  RegisterBatch.buildSolves 2 3 field observe instruction

end BlockFlow.Impl.Fair.CoeffRows
