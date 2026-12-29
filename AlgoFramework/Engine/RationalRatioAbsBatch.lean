import Engine.RationalRegisterBatchWord
import Engine.RationalRegisterTable

/-! Shared rational ratio and magnitude computation. Each row reads
two canonical operands and runs division followed by absolute value
in the same checked scratch register controller. -/

namespace Engine.RationalWords.RatioAbsBatch
open Engine MachineKit.Control

/-- Numerator and signed denominator. -/
abbrev Row := Words × Words
abbrev Result := Nat × Words × Words
abbrev Env := RegisterBatch.Env Nat Row
abbrev Output := RegisterBatch.Input Nat Row Result

def field (_ : Nat) (r : Row) (i : Nat) : Words :=
  if i=0 then r.1 else if i=1 then r.2 else zero

def instruction (i : Nat) : Registers.Instruction :=
  if i=0 then (4,2,0,1) else (5,3,2,0)

def observe (a : Registers.Acc) : Result :=
  (a.1,Coordinates.read a.2 2,Coordinates.read a.2 3)

def build (x : Env) : Output := RegisterBatch.build 2 4 field observe instruction x

def plan : Algorithm build := RegisterBatch.buildPlan 2 4 field observe instruction

def work (x : Env) : Nat := RegisterBatch.buildWork 2 4 x

private theorem zeroSize {M : Nat} (hM : 1<M) : SizeOK M zero :=
  SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
    SizeOK.nat_iff.mpr (by omega)⟩,SizeOK.nat_iff.mpr hM⟩

private theorem defaultSize {M : Nat} (hM : 1<M) : SizeOK M (default : Words) := by
  change SizeOK M (((0,0),0) : Words)
  exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
    SizeOK.nat_iff.mpr (by omega)⟩,SizeOK.nat_iff.mpr (by omega)⟩

theorem fieldBound : RegisterBatch.FieldBound field := by
  intro M h r hM hh hr i
  obtain ⟨ha,hb⟩ := SizeOK.pair_iff.mp hr
  unfold field
  split
  · exact ha
  split
  · exact hb
  · exact zeroSize hM

theorem defaultBound : RegisterBatch.DefaultBound (R := Row) := by
  intro M hM
  exact SizeOK.pair_iff.mpr ⟨defaultSize hM,defaultSize hM⟩

theorem observeBound : RegisterBatch.ObservationBound observe := by
  intro M a hM ha
  obtain ⟨hf,hr⟩ := SizeOK.pair_iff.mp ha
  exact SizeOK.pair_iff.mpr ⟨hf,SizeOK.pair_iff.mpr ⟨SizeOK.rowGet hr (defaultSize hM),
    SizeOK.rowGet hr (defaultSize hM)⟩⟩

instance : Growth work := RegisterBatch.buildGrowth 2 4

noncomputable def tree : InvariantProgram plan.kernel :=
  RegisterBatch.buildTree 2 4 field observe instruction fieldBound observeBound defaultBound

set_option maxHeartbeats 20000000 in
-- Compile the two instructions within the shared guarded register region.
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

theorem solves : plan.kernel.Solves (fun x y => y=build x) work :=
  RegisterBatch.buildSolves 2 4 field observe instruction

build_word compiled from (Mobile.certificate code solves)



def pack {n : Nat} (C : Nat) (a b : Fin n→ℚ) : Env :=
  (C,0,n,List.ofFn (fun j => (encode (a j),encode (b j))))

def regValues (a b : ℚ) : List ℚ := [a,b,0,0]

private theorem legal (C : Nat) : Registers.Legal (RegisterBatch.params C 2 instruction) 4 := by
  intro i hi
  have hi' : i<2 := hi
  interval_cases i <;> simp [RegisterBatch.params,Registers.instruction,instruction,Coordinates.read]

private theorem evaluate (C : Nat) (a b : ℚ) :
    observe (1,(Registers.partialRegs (RegisterBatch.params C 2 instruction) (regValues a b) 2).map encode) =
      (1,encode (a/b),encode |a/b|) := rfl

theorem build_exact {n C w : Nat} {a b : Fin n→ℚ}
    (hc : 2^(Registers.width w 2)≤C)
    (hf : ∀ j, Engine.SignedRatio.Fits (encode (a j)) w ∧ Engine.SignedRatio.Fits (encode (b j)) w) :
    (build (pack C a b)).2.2 =
      List.ofFn (fun j => (1,encode (a j/b j),encode |a j/b j|)) := by
  unfold build
  refine RegisterBatch.table_exact 2 4 field observe instruction _ (fun j => regValues (a j) (b j))
    _ rfl (legal C) hc (fun _ => rfl) ?_ ?_ ?_
  · intro j
    have hz : Engine.SignedRatio.Fits (encode 0) w := ⟨by change 0≤2^w; exact Nat.zero_le _,
      by change 1≤2^w; exact Nat.one_le_two_pow⟩
    obtain ⟨ha,hb⟩ := hf j
    intro q hq
    simp only [regValues,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> assumption
  · intro j
    have he : RegisterBatch.header (pack C a b) j.val = (encode (a j),encode (b j)) := by
      simp [RegisterBatch.header,pack,Coordinates.read,j.isLt]
    rw [he]
    rfl
  · intro j
    exact evaluate C (a j) (b j)

end Engine.RationalWords.RatioAbsBatch
