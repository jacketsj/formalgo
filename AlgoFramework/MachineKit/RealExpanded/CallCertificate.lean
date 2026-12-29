import MachineKit.RealExpanded.ArenaSuffix

/-!
# Allocation-aware structural call certificate

Retain the original compiler's bounds on the two encoded streams
alongside the native run and its blank suffix. This is the contract
needed by the physical packet import and bounded output export.
-/
namespace MachineKit.RealExpanded
open Formalgo Formalgo.Lib.IR Engine Engine.NativeReal
open MachineKit.Portable

variable {I O : Type} [Code I Nat] [Code O Nat]

/-- Both physical packet scan lengths are covered by the same
uniform allocation bound as the structural arena. -/
-- Sketch: The compiler's natural extraction bounds the original
-- packet spans and supplies the complete output prefix. Simulation
-- preserves exact natural values, while untouched suffixes inherit
-- their initial zero values.
theorem certificate_call {p : Prog} {spec : IOSpec I O} {budget : I → Nat}
    (c : Certificate p spec budget) :
    ∃ K C : Nat, ∀ (x : I) (B : Nat) (t : Memory),
      Rep B (MachineKit.Wide.initial (Code.encode (Value:=Nat) x)) t →
      ∃ (y : O) (f : NatState) (u : Memory) (n : Nat),
        spec.valid x y ∧
        (region (flat p) 0).Runs sem t u n ∧
        n ≤ C*(budget x+1)*(Nat.clog 2 (inputMetric x+2)+1) ∧
        Rep B f u ∧ PreservesOutside t u (structuralCell B) ∧
        (Code.encode (Value:=Nat) x).length + (Code.encode (Value:=Nat) y).length ≤ K*(budget x+1) ∧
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
  refine ⟨y,f,u,n,hvalid,hu,?_,hrep,hframe,by omega,?_,?_⟩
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
