import MachineKit.Direct
import MachineKit.Indirect

/-! Lower a whole flat program. The simulation preserves registers, heap
and the entire I/O tape, including arbitrary untouched suffixes. -/
namespace MachineKit.Portable.Target
open Formalgo Formalgo.Lib.IR

variable {V Op : Type} [Inhabited V] (m : Target V Op)
    {p : NatProg} {W mem tape k : Nat} {s f : NatState}

/-- The continuation starts at the translated entry of the next instruction. -/
def Simulates (p : NatProg) (s f : NatState) (k : Nat) : Prop :=
  ∀ ⦃t⦄, Represents m.cells s t → ∃ u, Represents m.cells f u ∧
    (m.program p).run m.machine.semantics (4 * k) ⟨(index p s.pc, 0), t⟩ =
      .halted ⟨(index p f.pc, 3), u⟩

private theorem prepend {i : NatInstr} {s' : NatState}
    (atPC : p[s.pc]? = some i) (tail : m.Simulates p s' f k)
    (step : ∀ ⦃t⦄, Represents m.cells s t →
      ∃ u, m.Executes (m.lower s.pc i) t u s'.pc ∧ Represents m.cells s' u) :
    m.Simulates p s f (k + 1) := by
  intro t h
  obtain ⟨u, he, hu⟩ := step h
  obtain ⟨v, hv, run⟩ := tail hu
  exact ⟨v, hv, (m.advance atPC he (4 * k)).trans run⟩

/-- Every admissible run takes exactly four target steps per flat instruction.
The caps certify source arithmetic. The target itself needs no word bound. -/
theorem simulate (support : p.supported m.supports) (run : NatRun p W mem tape s f k) :
    m.Simulates p s f k := by
  induction run with
  | halt s h => exact fun t ht => ⟨t, ht, m.stop h t⟩
  | const h _ _ ih => exact m.prepend h ih fun _ ht => m.constant ht _ _
  | copy h _ ih => exact m.prepend h ih fun _ ht => m.copy ht _ _
  | bin h value _ ih =>
    exact m.prepend h ih fun _ ht =>
      m.binary ht _ _ _ _ (support.2.2.2 _ (List.mem_of_getElem? h)) value
  | loadMem h _ _ _ ih => exact m.prepend h ih fun _ ht => m.loadMem ht _ _
  | storeMem h _ _ ih => exact m.prepend h ih fun _ ht => m.storeMem ht _ _
  | loadTape h _ _ _ ih => exact m.prepend h ih fun _ ht => m.loadTape ht _ _
  | storeTape h _ _ _ ih => exact m.prepend h ih fun _ ht => m.storeTape ht _ _
  | @branchTrue l r yes no _ _ _ h eq _ ih =>
    refine m.prepend h ih fun t ht => ⟨t, ?_, ht.atPC yes⟩
    simpa only [if_pos eq] using m.branch ht l r yes no
  | @branchFalse l r yes no _ _ _ h ne _ ih =>
    refine m.prepend h ih fun t ht => ⟨t, ?_, ht.atPC no⟩
    simpa only [if_neg ne] using m.branch ht l r yes no
  | jump h _ ih =>
    exact m.prepend h ih fun t ht => ⟨t, m.jump t _ _, ht.atPC _⟩

end MachineKit.Portable.Target
