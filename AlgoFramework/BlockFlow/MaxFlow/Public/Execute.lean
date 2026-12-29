import BlockFlow.MaxFlow.Public.Setup
import BlockFlow.MaxFlow.Public.Write
import BlockFlow.MaxFlow.Public.Read
import MachineKit.Wide.Simulator
import BlockFlow.MaxFlow.Bridge.WideInput

/-! # Replay the charged computation between the ordinary codecs

The adapters operate on the physical bank of the interpreter.
On each valid tape the parsed arrays are the clipped result.
-/
namespace BlockFlow.MaxFlow.Public.Setup
open Engine Engine.Wide Formalgo Formalgo.Lib.IR MachineKit.Wide

variable (s : Setup) (P : Input) (xs : List (Fin 2))

def state := Write.output s.p s.a (s.job P xs)
noncomputable def bank := simulate (s.state P xs)
def decoder (m : Meta) (b : List ℕ) : Read.Input := (m.1,m.2.1,m.2.2,b)

theorem start :
    s.state P xs = VM.frame (s.T P) 0 0 (s.L P) (s.T P)
      (VM.table (MachineKit.Portable.flat s.p))
      (seed (s.L P) (s.T P) (Code.encode (Value := ℕ) (s.packet P xs))) := by
  unfold state
  rw [Write.output_exact]
  rfl

-- Sketch: Replay the certified instructions with the actual input
-- bits, then read the guaranteed prefix after the original input.
theorem execute_sized {K d : ℕ}
    (hp : VM.Priced VM.binaryArithmetic K d)
    (hx : Size.SizedRun s.p P s.a (s.W P) (s.L P) (s.T P) xs) :
    Read.output (decoder (s.info P xs) (s.bank P xs)) =
      Read.clipped (limit P) (s.result P xs) ∧
    (s.bank P xs).length = (16+s.T P+s.T P)*s.L P ∧
    machine.plan.cost (s.state P xs) ≤ s.T P*(VM.fee K d (s.L P)+2)+2 := by
  obtain ⟨st,k,w,M,N,hr,hk,hw,hl,_,_,ht,hspace,_,hout⟩ := hx
  let x := Code.encode (Value := ℕ) (s.packet P xs)
  let y := s.result P xs
  have hf : VM.Fits (s.L P) (VM.image (s.T P) (initial x)) := by
    rw [← WordFlow.Installed.seed_image]
    intro i
    exact (seed_value_lt _ _ (by omega : 0 < w) ht i).trans_le hl
  have hrp : Bank.Rep (s.L P) (VM.slots (s.T P)) (VM.image (s.T P) (initial x))
      (seed (s.L P) (s.T P) x) := by
    rw [← WordFlow.Installed.seed_image]
    exact seed_rep _ _ _
  have tr := VM.interpret hr hl (by omega : M ≤ s.T P) (by omega : N ≤ s.T P) hf
  obtain ⟨hb,hc⟩ := MachineKit.Wide.execute hp tr hf hrp (by omega)
  unfold bank
  rw [start]
  refine ⟨?_,hb.1,hc⟩
  have hfit := tr.final_fits hf
  have hroom : 3+3*(x.length+(Code.encode (Value := ℕ) y).length) ≤ s.T P :=
    hspace.trans (by omega)
  have hval : ∀ v ∈ Code.encode (Value := ℕ) y, v < 2^s.L P := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
    have eq : st.tape (3+3*x.length+3*i+1) = (Code.encode (Value := ℕ) y)[i] :=
      (hout i hi).2.1
    rw [← eq,← VM.read_tape (s.T P) st (by omega)]
    exact hfit _
  have hh : Return.Shape P y := s.shape P xs
  have ha := P.activeVertices_size
  apply Read.output_tape (st := st) hb y hroom hval
    (fun _ hj => VM.read_tape _ _ hj) (fun i hi => (hout i hi).2.1)
  all_goals
    obtain ⟨h₁,h₂,h₃⟩ := hh
    change _ ≤ limit P
    unfold limit
    omega

-- Sketch: Specialize to the original exact tape length.
theorem execute {K d : ℕ} (h : s.Ready)
    (hp : VM.Priced VM.binaryArithmetic K d)
    (hx : xs.length = WordFlow.tapeLength P s.a) :
    Read.output (decoder (s.info P xs) (s.bank P xs)) =
      Read.clipped (limit P) (s.result P xs) ∧
    (s.bank P xs).length = (16+s.T P+s.T P)*s.L P ∧
    machine.plan.cost (s.state P xs) ≤ s.T P*(VM.fee K d (s.L P)+2)+2 :=
  s.execute_sized P xs hp ((h P).2.2.2 xs hx)

end BlockFlow.MaxFlow.Public.Setup
