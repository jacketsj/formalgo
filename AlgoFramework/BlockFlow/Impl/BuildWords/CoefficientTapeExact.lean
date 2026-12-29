import BlockFlow.Impl.BuildWords.CoefficientTape
import Engine.RationalRegistersExact
import BlockFlow.Impl.BuildRat.CoefficientWidthTrace
import BlockFlow.Impl.Finite.RationalService

/-! Exact interpretation of the local coefficient tape. Intermediate
widths remain linear in the source width, so the guard never rejects
this mathematical path. -/

namespace BlockFlow.Impl.BuildWords.CoefficientTape
open Engine.RationalWords BlockFlow.Gen
open BlockFlow.Impl.Finite.RationalService (width_fits)

abbrev RatResult := ℚ × ℚ × ℚ × ℚ

def initialRat (f : RatFields) : List ℚ :=
  [f.1,f.2.1,f.2.2.1,f.2.2.2.1,f.2.2.2.2.1,f.2.2.2.2.2.1,
    f.2.2.2.2.2.2.1,f.2.2.2.2.2.2.2.1,f.2.2.2.2.2.2.2.2] ++ List.replicate 10 0

def fieldsWidth (w : Nat) (f : RatFields) : Prop := ∀ a ∈ initialRat f, RatWidth w a

def aValue (f : RatFields) : ℚ := f.1/f.2.1
def hdValue (f : RatFields) : ℚ := f.2.2.1-f.2.2.2.1
def hcValue (f : RatFields) : ℚ := hdValue f+f.2.2.2.2.1
def clValue (f : RatFields) : ℚ := f.2.2.2.2.2.1*f.2.2.2.2.2.2.1
def atValue (f : RatFields) : ℚ := hcValue f-clValue f
def bValue (f : RatFields) : ℚ := f.2.2.2.2.2.2.2.1-atValue f
def kValue (f : RatFields) : ℚ := f.2.2.2.2.2.2.2.2/f.1
def diffValue (f : RatFields) : ℚ := bValue f-kValue f
def prodValue (f : RatFields) : ℚ := aValue f*diffValue f

def value (f : RatFields) : RatResult := (aValue f,bValue f,kValue f,|prodValue f|)

def param (C : Nat) : Registers.Param := (C,10,(List.range 10).map instruction)

theorem seed_eq (C : Nat) (f : RatFields) : seed (C,encodeFields f) = (param C,(1,(initialRat f).map encode)) := by
  rfl

private def operands (f : RatFields) (i : Nat) : ℚ×ℚ :=
  if i=0 then (f.1,f.2.1)
  else if i=1 then (f.2.2.1,f.2.2.2.1)
  else if i=2 then (hdValue f,f.2.2.2.2.1)
  else if i=3 then (f.2.2.2.2.2.1,f.2.2.2.2.2.2.1)
  else if i=4 then (hcValue f,clValue f)
  else if i=5 then (f.2.2.2.2.2.2.2.1,atValue f)
  else if i=6 then (f.2.2.2.2.2.2.2.2,f.1)
  else if i=7 then (bValue f,kValue f)
  else if i=8 then (aValue f,diffValue f)
  else (prodValue f,prodValue f)

private theorem instr_eq (C i : Nat) (hi : i < 10) : Registers.instruction (param C) i = instruction i := by
  simp [Registers.instruction,param,Engine.Coordinates.read,hi]

private theorem regs_length (C : Nat) (f : RatFields) (i : Nat) :
    (Registers.partialRegs (param C) (initialRat f) i).length = 19 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [Registers.partialRegs,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      Registers.ratStep,List.length_set]
    exact ih

private theorem operands_eq (C : Nat) (f : RatFields) (i : Nat) (hi : i < 10) :
    let xs := Registers.partialRegs (param C) (initialRat f) i
    let t := Registers.instruction (param C) i
    (Engine.Coordinates.read xs t.2.2.1,Engine.Coordinates.read xs t.2.2.2) = operands f i := by
  interval_cases i <;> rfl

private theorem instr_indices (i : Nat) (hi : i < 10) :
    (instruction i).1 ≤ 5 ∧ (instruction i).2.2.1 < 19 ∧ (instruction i).2.2.2 < 19 := by
  interval_cases i <;> decide

def tapeWidth (w : Nat) : Nat := 512*(w+1)

private theorem operands_width {w : Nat} {f : RatFields} (h : fieldsWidth w f) (i : Nat) (hi : i < 10) :
    RatWidth (tapeWidth w) (operands f i).1 ∧ RatWidth (tapeWidth w) (operands f i).2 ∧
      RatWidth (tapeWidth w) (Registers.operation (instruction i).1 (operands f i).1 (operands f i).2) := by
  have hp := h f.1 (by simp [initialRat])
  have hden := h f.2.1 (by simp [initialRat])
  have hp1 := h f.2.2.1 (by simp [initialRat])
  have hp2 := h f.2.2.2.1 (by simp [initialRat])
  have hp3 := h f.2.2.2.2.1 (by simp [initialRat])
  have hm := h f.2.2.2.2.2.1 (by simp [initialRat])
  have hp4 := h f.2.2.2.2.2.2.1 (by simp [initialRat])
  have hcost := h f.2.2.2.2.2.2.2.1 (by simp [initialRat])
  have hmult := h f.2.2.2.2.2.2.2.2 (by simp [initialRat])
  have ha : RatWidth (4*w+1) (aValue f) := (hp.div hden).mono (by omega)
  have hhd : RatWidth (4*w+2) (hdValue f) := (hp1.sub hp2).mono (by omega)
  have hhc : RatWidth (10*w+6) (hcValue f) := (hhd.add hp3).mono (by omega)
  have hcl : RatWidth (4*w+1) (clValue f) := (hm.mul hp4).mono (by omega)
  have hat : RatWidth (28*w+16) (atValue f) := (hhc.sub hcl).mono (by omega)
  have hb : RatWidth (58*w+34) (bValue f) := (hcost.sub hat).mono (by omega)
  have hk : RatWidth (4*w+1) (kValue f) := (hmult.div hp).mono (by omega)
  have hdiff : RatWidth (124*w+72) (diffValue f) := (hb.sub hk).mono (by omega)
  have hprod : RatWidth (256*w+147) (prodValue f) := (ha.mul hdiff).mono (by omega)
  have widen {a : ℚ} {r : Nat} (ha : RatWidth r a) (hr : r ≤ tapeWidth w) : RatWidth (tapeWidth w) a := ha.mono hr
  have hsmall : w ≤ tapeWidth w := by unfold tapeWidth; omega
  have ha' := widen ha (by unfold tapeWidth; omega)
  have hhd' := widen hhd (by unfold tapeWidth; omega)
  have hhc' := widen hhc (by unfold tapeWidth; omega)
  have hcl' := widen hcl (by unfold tapeWidth; omega)
  have hat' := widen hat (by unfold tapeWidth; omega)
  have hb' := widen hb (by unfold tapeWidth; omega)
  have hk' := widen hk (by unfold tapeWidth; omega)
  have hdiff' := widen hdiff (by unfold tapeWidth; omega)
  have hprod' := widen hprod (by unfold tapeWidth; omega)
  interval_cases i
  · exact ⟨hp.mono hsmall,hden.mono hsmall,ha'⟩
  · exact ⟨hp1.mono hsmall,hp2.mono hsmall,hhd'⟩
  · exact ⟨hhd',hp3.mono hsmall,hhc'⟩
  · exact ⟨hm.mono hsmall,hp4.mono hsmall,hcl'⟩
  · exact ⟨hhc',hcl',hat'⟩
  · exact ⟨hcost.mono hsmall,hat',hb'⟩
  · exact ⟨hmult.mono hsmall,hp.mono hsmall,hk'⟩
  · exact ⟨hb',hk',hdiff'⟩
  · exact ⟨ha',hdiff',hprod'⟩
  · exact ⟨hprod',hprod',BlockFlow.Impl.BuildRat.ratWidth_abs hprod'⟩

private theorem stepFits {w C : Nat} {f : RatFields} (h : fieldsWidth w f) (hc : 2^(tapeWidth w) ≤ C)
    (i : Nat) (hi : i < 10) : Registers.StepFits (param C)
      (Registers.partialRegs (param C) (initialRat f) i) i := by
  have ⟨htag,hl,hr⟩ := instr_indices i hi
  have hp := operands_eq C f i hi
  have h₁ := congrArg Prod.fst hp
  have h₂ := congrArg Prod.snd hp
  dsimp only at h₁ h₂
  have ⟨ha,hb,hy⟩ := operands_width h i hi
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rwa [instr_eq C i hi]
  · rwa [instr_eq C i hi,regs_length]
  · rwa [instr_eq C i hi,regs_length]
  · rw [h₁]
    exact Guard.within_of_fits (width_fits ha) hc
  · rw [h₂]
    exact Guard.within_of_fits (width_fits hb) hc
  · rw [h₁,h₂,instr_eq C i hi]
    exact Guard.within_of_fits (width_fits hy) hc

set_option maxHeartbeats 2000000 in
-- Expand the ten fixed register updates to observe the four output indices.
/-- Actual register tape values equal the intended exact four outputs.
All intermediate guards succeed under the explicit public cap. -/
theorem compute_exact {w C : Nat} {f : RatFields} (h : fieldsWidth w f) (hc : 2^(tapeWidth w) ≤ C) :
    compute (C,encodeFields f) = (1,encode (value f).1,encode (value f).2.1,
      encode (value f).2.2.1,encode (value f).2.2.2) := by
  unfold compute run
  rw [seed_eq,Registers.output_exact (param C) (initialRat f) (stepFits h hc)]
  rfl

end BlockFlow.Impl.BuildWords.CoefficientTape
