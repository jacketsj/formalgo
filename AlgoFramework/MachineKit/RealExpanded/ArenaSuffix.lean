import MachineKit.RealExpanded.Certificate

/-!
# Untouched arena suffixes on certified natural runs

Every logical store is checked against the natural run's memory or
tape capacity. The remaining addresses retain their original
contents. A structural subroutine therefore leaves a blank arena
outside a public allocation allowance. Resetting the allocated
prefix suffices for the next call, even when the old output fails
its downstream mathematical guard.
-/
namespace MachineKit.RealExpanded
open Formalgo Formalgo.Lib.IR Engine.NativeReal

-- Sketch: Only the two logical store constructors alter memory
-- or tape. Their bounded target differs from every address in
-- the corresponding untouched suffix.
theorem untouched_suffix {p : NatProg} {W maxMem maxTape k : Nat} {s f : NatState}
    (run : NatRun p W maxMem maxTape s f k) :
    (∀ i, maxMem ≤ i → f.mem i = s.mem i) ∧
      (∀ i, maxTape ≤ i → f.tape i = s.tape i) := by
  induction run with
  | halt => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | const _ _ _ ih => exact ih
  | copy _ _ ih => exact ih
  | bin _ _ _ ih => exact ih
  | loadMem _ _ _ _ ih => exact ih
  | @storeMem ptr src st stf k hf hptr _ ih =>
    refine ⟨?_,ih.2⟩
    intro i hi
    have he := ih.1 i hi
    change stf.mem i = Function.update st.mem (st.reg ptr) (st.reg src) i at he
    rwa [Function.update_of_ne (by omega)] at he
  | loadTape _ _ _ _ ih => exact ih
  | @storeTape ptr src st stf k hf _ hptr _ ih =>
    refine ⟨ih.1,?_⟩
    intro i hi
    have he := ih.2 i hi
    change stf.tape i = Function.update st.tape (st.reg ptr) (st.reg src) i at he
    rwa [Function.update_of_ne (by omega)] at he
  | branchTrue _ _ _ ih => exact ih
  | branchFalse _ _ _ ih => exact ih
  | jump _ _ ih => exact ih

-- Sketch: The initial heap is blank. The input packets end before
-- maxTape by assumption, so that entire tape suffix is also blank.
theorem initial_suffix_zero {p : NatProg} {W maxMem maxTape k : Nat} {f : NatState}
    (xs : List Nat) (run : NatRun p W maxMem maxTape (MachineKit.Wide.initial xs) f k)
    (hinput : 3+3*xs.length ≤ maxTape) :
    (∀ i, maxMem ≤ i → f.mem i=0) ∧ (∀ i, maxTape ≤ i → f.tape i=0) := by
  obtain ⟨hm,ht⟩ := untouched_suffix run
  exact ⟨fun i hi => hm i hi,fun i hi => (ht i hi).trans (MachineKit.Wide.initial_tape_zero xs (hinput.trans hi))⟩

variable {I O : Type} [Code I Nat] [Code O Nat]

/-- The actual certificate region with explicitly reusable blank
logical suffixes. The uniform allocation constant is the same
one that bounds the original natural run. -/
-- Sketch: Extend the existing extraction/real simulation with
-- its untouched-suffix observation and translate those zero
-- logical cells to the actual mixed real memory.
theorem certificate_region_zero {p : Prog} {spec : IOSpec I O} {budget : I → Nat}
    (c : MachineKit.Portable.Certificate p spec budget) :
    ∃ K C : Nat, ∀ (x : I) (B : Nat) (t : Memory),
      Rep B (MachineKit.Wide.initial (Code.encode (Value:=Nat) x)) t →
      ∃ (y : O) (f : NatState) (u : Memory) (n : Nat),
        spec.valid x y ∧
        (region (MachineKit.Portable.flat p) 0).Runs sem t u n ∧
        n ≤ C*(budget x+1)*(Nat.clog 2 (inputMetric x+2)+1) ∧
        Rep B f u ∧ PreservesOutside t u (structuralCell B) ∧
        (∀ i, K*(budget x+1) ≤ i → u.read (memAddr B i)=0 ∧ u.read (tapeAddr B i)=0) ∧
        (∀ j (hj : j < (Code.encode (Value:=Nat) y).length),
          f.tape (3+3*(Code.encode (Value:=Nat) x).length+3*j+1) =
            (Code.encode (Value:=Nat) y)[j]) := by
  obtain ⟨K,C,d,h⟩ := MachineKit.Wide.extract c
  refine ⟨K,(11*(Nat.clog 2 C+d)+12)*K,?_⟩
  intro x B t ht
  obtain ⟨y,f,k,W,maxMem,maxTape,hvalid,hrun,hwork,hW,_,_,_,_,hinput,_,hout⟩ := h x
  obtain ⟨u,n,hu,hn,hrep,hframe⟩ := region_simulate hrun ht
  obtain ⟨hm,ht⟩ := initial_suffix_zero _ hrun (by omega)
  refine ⟨y,f,u,n,hvalid,hu,?_,hrep,hframe,?_,?_⟩
  · have hfee := instructionFee_bound W C d (inputMetric x+2) hW
    calc
      _ ≤ instructionFee W*k := hn
      _ ≤ ((11*(Nat.clog 2 C+d)+12)*(Nat.clog 2 (inputMetric x+2)+1))*(K*(budget x+1)) :=
        Nat.mul_le_mul hfee (by omega)
      _ = _ := by ring
  · intro i hi
    rw [hrep.mem,hrep.tape,hm i (by omega),ht i (by omega),Nat.cast_zero]
    exact ⟨rfl,rfl⟩
  · intro j hj
    exact (hout j hj).2.1

end MachineKit.RealExpanded
