import MachineKit.RealExpanded.Region
import MachineKit.Wide.Extraction

/-!
# Reuse Portable certificates as real RAM subroutines

The original AlgoIR frame and arena passes produce the same
natural program, step count, logical packet layout and polynomial
value cap. The expanded real simulation converts this actual run
into a callable native region. The extra logarithm is the cost
of natural quotient; all other operations have constant native
cost. The region preserves the caller's real-valued memory.
-/
namespace MachineKit.RealExpanded
open Formalgo Formalgo.Lib.IR Engine Engine.NativeReal
open MachineKit.Portable

-- Sketch: A polynomial value cap is at most a power of two whose
-- exponent is a linear function of the input's ceiling logarithm.
theorem capLog_bound (W C d M : Nat) (h : W ≤ C*M^d) :
    Nat.clog 2 W ≤ Nat.clog 2 C + d*Nat.clog 2 M := by
  apply Nat.clog_le_of_le_pow
  have hC := Nat.le_pow_clog (by decide : 1 < 2) C
  have hM := Nat.le_pow_clog (by decide : 1 < 2) M
  calc
    W ≤ C*M^d := h
    _ ≤ 2^Nat.clog 2 C * (2^Nat.clog 2 M)^d := by gcongr
    _ = _ := by rw [← pow_mul,← pow_add,Nat.mul_comm d]

-- Sketch: The uniform per-instruction allowance becomes at most
-- a constant times the same input logarithm after substitution.
theorem instructionFee_bound (W C d M : Nat) (h : W ≤ C*M^d) :
    instructionFee W ≤ (11*(Nat.clog 2 C+d)+12)*(Nat.clog 2 M+1) := by
  have hl := capLog_bound W C d M h
  unfold instructionFee
  calc
    _ ≤ 11*(Nat.clog 2 C+d*Nat.clog 2 M)+12 := by omega
    _ ≤ _ := by nlinarith

variable {I O : Type} [Code I ℕ] [Code O ℕ]

/-- A certified portable program executes as a native structural
region inside any represented caller memory. Its exact logical
output packets and allocation bounds are those of the original
compiler, with amortization of native quotient cost and a full
physical frame for all real payload cells.
-/
-- Sketch: Extract the certified original natural run, apply its
-- region simulation, and combine the source linear step bound
-- with the polynomial cap's logarithmic native overhead.
theorem certificate_region {p : Prog} {spec : IOSpec I O} {budget : I → Nat}
    (c : Certificate p spec budget) :
    ∃ K C : Nat, ∀ (x : I) (B : Nat) (t : Memory),
      Rep B (MachineKit.Wide.initial (Code.encode (Value:=Nat) x)) t →
      ∃ (y : O) (f : NatState) (u : Memory) (n maxMem maxTape : Nat),
        spec.valid x y ∧
        (region (flat p) 0).Runs sem t u n ∧
        n ≤ C*(budget x+1)*(Nat.clog 2 (inputMetric x+2)+1) ∧
        maxMem+maxTape+(Code.encode (Value:=Nat) y).length ≤ K*(budget x+1) ∧
        Rep B f u ∧ PreservesOutside t u (structuralCell B) ∧
        (∀ i < 3+3*(Code.encode (Value:=Nat) x).length,
          f.tape i = (MachineKit.Wide.initial (Code.encode (Value:=Nat) x)).tape i) ∧
        (∀ j (hj : j < (Code.encode (Value:=Nat) y).length),
          f.tape (3+3*(Code.encode (Value:=Nat) x).length+3*j+1) =
            (Code.encode (Value:=Nat) y)[j]) := by
  obtain ⟨K,C,d,h⟩ := MachineKit.Wide.extract c
  refine ⟨K,(11*(Nat.clog 2 C+d)+12)*K,?_⟩
  intro x B t ht
  obtain ⟨y,f,k,W,maxMem,maxTape,hvalid,hrun,hwork,hW,_,_,_,_,_,hpres,hout⟩ := h x
  obtain ⟨u,n,hu,hn,hrep,hframe⟩ := region_simulate hrun ht
  refine ⟨y,f,u,n,maxMem,maxTape,hvalid,hu,?_,by omega,hrep,hframe,hpres,?_⟩
  · have hfee := instructionFee_bound W C d (inputMetric x+2) hW
    calc
      _ ≤ instructionFee W*k := hn
      _ ≤ ((11*(Nat.clog 2 C+d)+12)*(Nat.clog 2 (inputMetric x+2)+1))*(K*(budget x+1)) :=
        Nat.mul_le_mul hfee (by omega)
      _ = _ := by ring
  · intro j hj
    exact (hout j hj).2.1

end MachineKit.RealExpanded
