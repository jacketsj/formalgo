import BlockFlow.Impl.CMGSelector.EnergyWords

/-! # Physical squared-threshold classifications

The centered coordinate and its square are computed in a
fixed guarded circuit for each active vertex. The two possible
orientations switch numerator sign tests; comparing squares uses
natural cross products with the stored positive denominators.
The row records near, far, and positive-side membership, plus
its near-mass contribution. All fields are fixed-width.
-/

namespace BlockFlow.Impl.CMGSelector.ThresholdWords

open Engine Engine.RationalWords MachineKit.Control

abbrev Param := List Words × List Words × Words × Words × Words × Nat
abbrev Row := Nat × Nat × Nat × Nat × Words
abbrev Input := RegisterBatch.Env Param Nat
abbrev Output := RegisterBatch.Input Param Nat Row

def flagWord (b : Nat) : Words := if b = 0 then zero else ((1,0),1)

def field (p : Param) (v i : Nat) : Words :=
  if i = 0 then Coordinates.read p.1 v else if i = 1 then Coordinates.read p.2.1 v
  else if i = 2 then p.2.2.1 else if i = 3 then p.2.2.2.1
  else if i = 4 then p.2.2.2.2.1 else if i = 5 then flagWord p.2.2.2.2.2 else zero

def instruction (i : Nat) : Registers.Instruction :=
  if i = 0 then (2,6,1,2) else (3,7,6,6)

/-- Compare rational words by their signed cross products.
The compiler realizes these arithmetic operations directly. -/
def wordLe (a b : Words) : Prop :=
  b.2*a.1.1+a.2*b.1.2 ≤ b.2*a.1.2+a.2*b.1.1
instance (a b : Words) : Decidable (wordLe a b) := inferInstanceAs (Decidable (_ ≤ _))

def orient (flag : Words) (q : Words) : Words :=
  if flag.1.1 = 0 then q else ((q.1.2,q.1.1),q.2)

def observe (a : Registers.Acc) : Row :=
  let q := orient (Coordinates.read a.2 5) (Coordinates.read a.2 6)
  let sq := Coordinates.read a.2 7
  let r := Coordinates.read a.2 3
  let t := Coordinates.read a.2 4
  let near := if q.1.1 < q.1.2 then if wordLe sq r then 1 else 0 else 1
  let far := if q.1.1 < q.1.2 then if wordLe t sq then 1 else 0 else 0
  let pos := if q.1.2 < q.1.1 then 1 else 0
  (a.1,near,far,pos,if near = 1 then Coordinates.read a.2 0 else zero)

private theorem zeroFits {M : Nat} (hM : 1 < M) : SizeOK M zero :=
  SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
    SizeOK.nat_iff.mpr (by omega)⟩,SizeOK.nat_iff.mpr hM⟩

-- Sketch: All circuit operands are represented source fields
-- or bounded literal words; no classification row allocates
-- anything outside the common fixed register bank.
theorem fieldBound : RegisterBatch.FieldBound field := by
  intro M p v hM hp hv i
  obtain ⟨h₀,h⟩ := SizeOK.pair_iff.mp hp
  obtain ⟨h₁,h⟩ := SizeOK.pair_iff.mp h
  obtain ⟨h₂,h⟩ := SizeOK.pair_iff.mp h
  obtain ⟨h₃,h⟩ := SizeOK.pair_iff.mp h
  obtain ⟨h₄,h₅⟩ := SizeOK.pair_iff.mp h
  unfold field
  split_ifs
  · exact SizeOK.rowGet h₀ (RegisterBatch.defaultFits hM)
  · exact SizeOK.rowGet h₁ (RegisterBatch.defaultFits hM)
  · exact h₂
  · exact h₃
  · exact h₄
  · unfold flagWord
    split
    · exact zeroFits hM
    · exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hM,
        SizeOK.nat_iff.mpr (by omega)⟩,SizeOK.nat_iff.mpr hM⟩
  · exact zeroFits hM

-- Sketch: Classification flags are zero or one. The mass
-- observation is either a previously bounded weight or zero.
theorem observeBound : RegisterBatch.ObservationBound observe := by
  intro M a hM ha
  unfold observe
  dsimp only
  refine SizeOK.pair_iff.mpr ⟨(SizeOK.pair_iff.mp ha).1,SizeOK.pair_iff.mpr ⟨?_,
    SizeOK.pair_iff.mpr ⟨?_,SizeOK.pair_iff.mpr ⟨?_,?_⟩⟩⟩⟩
  · apply SizeOK.nat_iff.mpr
    split_ifs <;> omega
  · apply SizeOK.nat_iff.mpr
    split_ifs <;> omega
  · apply SizeOK.nat_iff.mpr
    split_ifs <;> omega
  · split_ifs <;> first | exact RegisterBatch.readFits hM ha 0 | exact zeroFits hM

def build (x : Input) : Output := RegisterBatch.build 2 8 field observe instruction x

def work (x : Input) := RegisterBatch.buildWork 2 8 x

def plan : Algorithm build := RegisterBatch.buildPlan 2 8 field observe instruction

theorem solves : plan.kernel.Solves (fun x y => y = build x) work :=
  RegisterBatch.buildSolves 2 8 field observe instruction

instance : Growth work := RegisterBatch.buildGrowth 2 8
attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel :=
  RegisterBatch.buildTree 2 8 field observe instruction fieldBound observeBound MomentWords.defaultBound

set_option maxHeartbeats 16000000 in
set_option synthInstance.maxHeartbeats 2000000 in
-- Each observation compiles two exact square comparisons
-- and the oriented sign classification after the shared circuit.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.CMGSelector.ThresholdWords
