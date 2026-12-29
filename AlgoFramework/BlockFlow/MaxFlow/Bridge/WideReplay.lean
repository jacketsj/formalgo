import BlockFlow.MaxFlow.Bridge.WideSizing
import BlockFlow.MaxFlow.Bridge.WideInputSize
import MachineKit.Wide.Simulator
import MachineKit.Wide.Output

/-! # Execute the installed word program in logarithmic words

The bank starts with the fixed program's input packets. The
compiler's register and tape bounds justify every indirect
access. Decoding reads only the program's actual output stream.
-/
namespace BlockFlow.MaxFlow.WordFlow.Installed
open Formalgo Formalgo.Lib.IR Engine.Wide MachineKit.Wide

variable {p : Prog} {P : Input} {a L T K d : ℕ} {xs : List (Fin 2)}

noncomputable def readBank (P : Input) (a L : ℕ) (xs : List (Fin 2)) (bank : List ℕ) :
    Return.Output :=
  decodeBank L (Code.encode (Value := ℕ) (funded P a xs)).length bank

-- Sketch: Interpret the specific bounded run, then use its
-- output triples to identify the entire framed sparse answer.
theorem SizedRun.execute (h : SizedRun p P a L T xs) (hp : VM.Priced VM.binaryArithmetic K d) :
    let x := smallInput p P a L T xs
    readBank P a L xs (simulate x) = output call (funded P a xs) ∧
    MachineKit.Wide.machine.plan.cost x ≤ T*(VM.fee K d L+2)+2 := by
  obtain ⟨s,k,W,M,N,hr,hk,hw,hl,_,_,ht,hspace,_,hout⟩ := h
  have hf := smallInput_fits P a L T xs (by omega : 0 < W) hl ht
  have tr := VM.interpret hr hl (by omega : M ≤ T) (by omega : N ≤ T) hf
  obtain ⟨hb,hc⟩ := MachineKit.Wide.execute hp tr hf (smallInput_rep p P a L T xs)
    (by omega)
  refine ⟨?_,hc⟩
  have hfit := tr.final_fits hf
  apply decodeBank_tape (st := s) (T := T) hb _ (by omega)
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
    rw [← (hout i hi).2.1]
    have hm : ∀ j < T, s.tape j < 2^L := by
      intro j hj
      rw [← VM.read_tape T s hj]
      exact hfit _
    exact hm _ (by omega)
  · exact fun _ hj => VM.read_tape T s hj
  · exact fun i hi => (hout i hi).2.1

end BlockFlow.MaxFlow.WordFlow.Installed
