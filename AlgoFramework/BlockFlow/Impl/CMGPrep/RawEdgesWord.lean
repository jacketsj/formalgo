import Engine.RationalRegisterFields

/-! # Physical restriction and scaling of a fair-flow vector

One indexed local circuit reads the original edge's two
endpoints and the blocked mask. It multiplies the surviving
fair amount by the common prepared scale, or a zero operand
for a blocked edge. The original graph arrays remain resident.
-/

namespace BlockFlow.Impl.CMGPrep.RawEdgesWord

open Engine Engine.RationalWords MachineKit.Control

abbrev Param := List (Nat × Nat) × List Nat × List Words × Words
abbrev Input := RegisterBatch.Env Param Nat
abbrev Row := Nat × Words
abbrev Output := RegisterBatch.Input Param Nat Row

def tail (p : Param) (e : Nat) : Nat := (Coordinates.read p.1 e).1
def head (p : Param) (e : Nat) : Nat := (Coordinates.read p.1 e).2

def amount (p : Param) (e : Nat) : Words :=
  if Coordinates.read p.2.1 (tail p e) = 0 then
    if Coordinates.read p.2.1 (head p e) = 0 then Coordinates.read p.2.2.1 e else zero
  else zero

def field (p : Param) (e i : Nat) : Words :=
  if i = 0 then amount p e else if i = 1 then p.2.2.2 else zero

def instruction (_ : Nat) : Registers.Instruction := (3,2,1,0)
def observe (a : Registers.Acc) : Row := (a.1,Coordinates.read a.2 2)

private theorem zeroFits {M : Nat} (hM : 1 < M) : SizeOK M zero :=
  SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
    SizeOK.nat_iff.mpr (by omega)⟩,SizeOK.nat_iff.mpr hM⟩

-- Sketch: Every raw flow operand is either a selected
-- stored fair amount or zero, so the register load preserves
-- the established retained storage bound.
theorem fieldBound : RegisterBatch.FieldBound field := by
  intro M p e hM hp he i
  obtain ⟨_,h⟩ := SizeOK.pair_iff.mp hp
  obtain ⟨_,h⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hf,hs⟩ := SizeOK.pair_iff.mp h
  unfold field amount
  split_ifs
  all_goals first | exact SizeOK.rowGet hf (RegisterBatch.defaultFits hM) | exact hs | exact zeroFits hM

theorem observeBound : RegisterBatch.ObservationBound observe := by
  intro M a hM ha
  exact SizeOK.pair_iff.mpr ⟨(SizeOK.pair_iff.mp ha).1,RegisterBatch.readFits hM ha 2⟩

theorem defaultBound : RegisterBatch.DefaultBound (R := Nat) := by
  intro M hM
  apply SizeOK.nat_iff.mpr
  change 0 < M
  omega

def build (x : Input) : Output := RegisterBatch.build 1 3 field observe instruction x

def plan : Algorithm build := RegisterBatch.buildPlan 1 3 field observe instruction

def work (x : Input) : Nat := RegisterBatch.buildWork 1 3 x

theorem solves : plan.kernel.Solves (fun x y => y = build x) work := RegisterBatch.buildSolves 1 3 field observe instruction

instance : Growth work := RegisterBatch.buildGrowth 1 3
attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel :=
  RegisterBatch.buildTree 1 3 field observe instruction fieldBound observeBound defaultBound

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 2000000 in
-- Reuse the same guarded product circuit for all original edges.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.CMGPrep.RawEdgesWord
