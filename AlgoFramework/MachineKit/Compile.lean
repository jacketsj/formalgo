import MachineKit.Rule
import MachineKit.Stream
import MachineKit.Loop

/-!
# End-to-end generation of a bounded store implementation

LLM-generated; not checked by a human.

The code, storage bound and work bound depend on the update syntax.
No size, order, uniqueness or index validity proof is needed from a client.
-/

namespace MachineKit
open Formalgo Formalgo.Lib.IR
open CompilerLab.Word (operations supports uses)

def Rule.program (r : Rule) := driver (loop r.emit)
def Rule.code (r : Rule) := compileNat (compileBlock r.program)
def Rule.target (r : Rule) := operations r.code

theorem Rule.wellFormed (r : Rule) : r.program.wf := driver_wf (loop_wf _ r.wf)

theorem Rule.realizes (r : Rule) :
    AlgoIR.Realizes r.program (spec r.eval) (cap r.degree) (time r.cost) := by
  intro p
  obtain ⟨hs, hl, hv⟩ := metric p
  obtain ⟨hw, hc⟩ := room p r.degree
  have hw' : 1 < cap r.degree p := by omega
  obtain ⟨st, len, sz, blk, heap, input, out, enter⟩ :=
    start (loop r.emit) p _ hw
  have localImpl := r.implements (inputMetric p + 2) _ (by omega) hw'
  have init : Fits (Array.replicate p.1 0) 0 := fun i hi => by simp
  obtain ⟨after, k, hr, hk, hi, ho⟩ :=
    loop_run localImpl hw' hw p.2 (Array.replicate p.1 0) 0 st input len
      (by simpa using sz) blk heap (by rw [Array.size_replicate]; omega)
      (by omega) (fun q h => by obtain ⟨_, _⟩ := hv q h; constructor <;> omega)
      init (by rwa [Nat.zero_add])
  refine ⟨run r.eval p, after, _, enter hr, ?_, hi, ?_, rfl⟩
  · have hs' := Nat.mul_le_mul_right p.1 (show 1 ≤ r.cost + 10 by omega)
    unfold time length
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  · rw [ho, out, output]
    rfl

/-- The implementation needs comparison, addition, subtraction and just the extra
arithmetic operations that occur in its emitted instructions. -/
theorem supported_of_checks (r : Rule) (ops : List WordRAM.Operation)
    (base : WordRAM.Operation.less ∈ ops ∧ .add ∈ ops ∧ .sub ∈ ops)
    (hm : uses .mul r.code = false ∨ WordRAM.Operation.mul ∈ ops)
    (hd : uses .div r.code = false ∨ WordRAM.Operation.div ∈ ops) :
    r.code.supported ops := by
  refine ⟨base.1, base.2.1, base.2.2, ?_⟩
  intro i hi
  cases i with
  | bin op d a b =>
    have h : uses op r.code = true := List.any_eq_true.mpr ⟨_, hi, by simp⟩
    cases op with
    | less => exact base.1
    | add => exact base.2.1
    | sub => exact base.2.2
    | mul => exact hm.resolve_left (by simp [h])
    | div => exact hd.resolve_left (by simp [h])
  | _ => trivial

theorem Rule.linearOn (r : Rule) {ops : List WordRAM.Operation}
    (h : r.code.supported ops) :
    ∃ C : ℕ, (tdWordRAM ops).SolvableWithin (spec r.eval) (fun p => C * length p) := by
  obtain ⟨C, hC⟩ := AlgoIR.solvableWithin_of_supported ops r.program h r.wellFormed
    (spec r.eval) (cap r.degree) (time r.cost) (fun _ => by unfold cap; omega)
    (polynomial r.degree r.cost) r.realizes _ (fun _ => le_rfl)
  refine ⟨C * (r.cost + 10), ?_⟩
  simpa only [time, Nat.mul_assoc] using hC

theorem Rule.linear (r : Rule) :
    ∃ C : ℕ, (tdWordRAM r.target).SolvableWithin (spec r.eval) (fun p => C * length p) :=
  r.linearOn (supports _)

end MachineKit
