import Engine.RationalRegisterFields

/-! # Raw arithmetic for a residual edge

Each row has capacity and signed flow. The shared parameter is the
saturation tolerance. Preserve the original flow for both possible
outward orientations while computing the threshold and two residuals.
-/

namespace BlockFlow.Impl.Fair.ResidualRows
open Engine Engine.RationalWords MachineKit.Control

abbrev Row := Words × Words
abbrev Values := Words × Words × Words × Words
abbrev Env := RegisterBatch.Env Words Row
abbrev Output := RegisterBatch.Input Words Row Values

def field (theta : Words) (r : Row) (i : Nat) : Words :=
  if i = 0 then r.1 else if i = 1 then r.2 else if i = 2 then theta else ((1,0),1)

def instruction (i : Nat) : Registers.Instruction :=
  if i = 0 then (2,3,3,2)
  else if i = 1 then (3,3,3,0)
  else if i = 2 then (2,2,0,1)
  else (1,0,0,1)

def observe (a : Registers.Acc) : Values :=
  (Coordinates.read a.2 3,Coordinates.read a.2 1,Coordinates.read a.2 2,Coordinates.read a.2 0)

theorem fieldBound : RegisterBatch.FieldBound field := by
  intro M d r hM hd hr i
  obtain ⟨hc,hf⟩ := SizeOK.pair_iff.mp hr
  unfold field
  split_ifs <;> try assumption
  have hu := SizeOK.nat_iff.mpr hM
  exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr
    ⟨hu, SizeOK.nat_iff.mpr (show 0 < M by omega)⟩,hu⟩

theorem observeBound : RegisterBatch.ObservationBound observe := by
  intro M a hM ha
  have h := RegisterBatch.readFits hM ha
  exact SizeOK.pair_iff.mpr ⟨h 3,SizeOK.pair_iff.mpr
    ⟨h 1,SizeOK.pair_iff.mpr ⟨h 2,h 0⟩⟩⟩

theorem defaultBound : RegisterBatch.DefaultBound (R := Row) := by
  intro M hM
  have hz := RegisterBatch.defaultFits hM
  exact SizeOK.pair_iff.mpr ⟨hz,hz⟩

def build (x : Env) : Output := RegisterBatch.build 4 4 field observe instruction x

def work (x : Env) := RegisterBatch.buildWork 4 4 x

def plan : Algorithm build := RegisterBatch.buildPlan 4 4 field observe instruction

theorem solves : plan.kernel.Solves (fun x y => y = build x) work :=
  RegisterBatch.buildSolves 4 4 field observe instruction

end BlockFlow.Impl.Fair.ResidualRows
