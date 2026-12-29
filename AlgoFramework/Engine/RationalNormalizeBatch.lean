import Engine.RationalRegisterBatchWord
import Engine.RationalRegisterTable

/-! Shared column normalization computes a scaled denominator and two
successive quotients. Each fixed-depth row reads only its three raw
operands and the retained common outer denominator. The guard covers
every intermediate rational field. Division is total at zero. -/

namespace Engine.RationalWords.NormalizeBatch
open Engine MachineKit.Control

/-- Base denominator, numerator, scale. -/
abbrev Row := Words × Words × Words
abbrev Result := Nat × Words × Words
abbrev Env := RegisterBatch.Env Words Row
abbrev Output := RegisterBatch.Input Words Row Result

def field (h : Words) (r : Row) (i : Nat) : Words :=
  if i=0 then r.1 else if i=1 then r.2.1 else if i=2 then r.2.2 else if i=3 then h else zero

def instruction (i : Nat) : Registers.Instruction :=
  if i=0 then (3,4,0,2) else if i=1 then (4,5,1,4) else (4,6,5,3)

def observe (a : Registers.Acc) : Result :=
  (a.1,Coordinates.read a.2 4,Coordinates.read a.2 6)

def build (x : Env) : Output := RegisterBatch.build 3 7 field observe instruction x

def plan : Algorithm build := RegisterBatch.buildPlan 3 7 field observe instruction

def work (x : Env) : Nat := RegisterBatch.buildWork 3 7 x

private theorem zeroSize {M : Nat} (hM : 1<M) : SizeOK M zero :=
  SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
    SizeOK.nat_iff.mpr (by omega)⟩,SizeOK.nat_iff.mpr hM⟩

private theorem defaultSize {M : Nat} (hM : 1<M) : SizeOK M (default : Words) := by
  change SizeOK M (((0,0),0) : Words)
  exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
    SizeOK.nat_iff.mpr (by omega)⟩,SizeOK.nat_iff.mpr (by omega)⟩

theorem fieldBound : RegisterBatch.FieldBound field := by
  intro M h r hM hh hr i
  obtain ⟨ha,hr⟩ := SizeOK.pair_iff.mp hr
  obtain ⟨hb,hc⟩ := SizeOK.pair_iff.mp hr
  unfold field
  split
  · exact ha
  split
  · exact hb
  split
  · exact hc
  split
  · exact hh
  · exact zeroSize hM

theorem defaultBound : RegisterBatch.DefaultBound (R := Row) := by
  intro M hM
  exact SizeOK.pair_iff.mpr ⟨defaultSize hM,SizeOK.pair_iff.mpr ⟨defaultSize hM,defaultSize hM⟩⟩

theorem observeBound : RegisterBatch.ObservationBound observe := by
  intro M a hM ha
  obtain ⟨hf,hr⟩ := SizeOK.pair_iff.mp ha
  exact SizeOK.pair_iff.mpr ⟨hf,SizeOK.pair_iff.mpr ⟨SizeOK.rowGet hr (defaultSize hM),
    SizeOK.rowGet hr (defaultSize hM)⟩⟩

instance : Growth work := RegisterBatch.buildGrowth 3 7

noncomputable def tree : InvariantProgram plan.kernel :=
  RegisterBatch.buildTree 3 7 field observe instruction fieldBound observeBound defaultBound

set_option maxHeartbeats 20000000 in
-- Compile the three instructions within the shared guarded register region.
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

theorem solves : plan.kernel.Solves (fun x y => y=build x) work :=
  RegisterBatch.buildSolves 3 7 field observe instruction

build_word compiled from (Mobile.certificate code solves)



def pack {n : Nat} (C : Nat) (h : ℚ) (base num scale : Fin n→ℚ) : Env :=
  (C,encode h,n,List.ofFn (fun j => (encode (base j),encode (num j),encode (scale j))))

def regValues (base num scale h : ℚ) : List ℚ := [base,num,scale,h,0,0,0]

private theorem legal (C : Nat) : Registers.Legal (RegisterBatch.params C 3 instruction) 7 := by
  intro i hi
  have hi' : i<3 := hi
  interval_cases i <;> simp [RegisterBatch.params,Registers.instruction,instruction,Coordinates.read]

private theorem evaluate (C : Nat) (b a s h : ℚ) :
    observe (1,(Registers.partialRegs (RegisterBatch.params C 3 instruction) (regValues b a s h) 3).map encode) =
      (1,encode (b*s),encode (a/(b*s)/h)) := rfl

theorem build_exact {n C w : Nat} {h : ℚ} {base num scale : Fin n→ℚ}
    (hc : 2^(Registers.width w 3)≤C) (hh : Engine.SignedRatio.Fits (encode h) w)
    (hf : ∀ j, Engine.SignedRatio.Fits (encode (base j)) w ∧ Engine.SignedRatio.Fits (encode (num j)) w ∧ Engine.SignedRatio.Fits (encode (scale j)) w) :
    (build (pack C h base num scale)).2.2 =
      List.ofFn (fun j => (1,encode (base j*scale j),encode (num j/(base j*scale j)/h))) := by
  unfold build
  refine RegisterBatch.table_exact 3 7 field observe instruction _ (fun j => regValues (base j) (num j) (scale j) h)
    _ rfl (legal C) hc (fun _ => rfl) ?_ ?_ ?_
  · intro j
    have hz : Engine.SignedRatio.Fits (encode 0) w := ⟨by change 0≤2^w; exact Nat.zero_le _,by change 1≤2^w; exact Nat.one_le_two_pow⟩
    obtain ⟨hb,hn,hs⟩ := hf j
    intro q hq
    simp only [regValues,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · intro j
    have he : RegisterBatch.header (pack C h base num scale) j.val =
        (encode (base j),encode (num j),encode (scale j)) := by
      simp [RegisterBatch.header,pack,Coordinates.read,j.isLt]
    rw [he]
    rfl
  · intro j
    exact evaluate C (base j) (num j) (scale j) h

end Engine.RationalWords.NormalizeBatch
