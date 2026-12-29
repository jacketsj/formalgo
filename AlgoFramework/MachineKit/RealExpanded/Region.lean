import MachineKit.RealExpanded.Simulation

/-!
# Callable native structural region

Compose the expanded real program with other native real regions
using the ordinary fragment sequencer. A source halt is replaced
by one scratch self-copy followed by the fragment exit. All other
native instructions and their control edges are retained exactly.
This permits a finite structural program to return to a numerical
array or circuit caller in the same physical memory.
-/
namespace MachineKit.RealExpanded
open Formalgo Formalgo.Lib.IR Engine Engine.NativeReal
open MachineKit.Portable (reals)

/-- Source halt recognition depends only on the finite controller
point and the original instruction table. -/
def isReturn (p : NatProg) (pc : PC p) : Bool :=
  match fetch p pc.1 with
  | .halt => true
  | _ => false

-- Sketch: Only a source halt satisfies the structural predicate.
theorem return_fetch {p : NatProg} {pc : PC p} (h : isReturn p pc = true) :
    fetch p pc.1 = .halt := by
  unfold isReturn at h
  split at h <;> simp_all

-- Sketch: The native instruction at a source halt is the actual
-- hardware halt, independent of its unique local entry.
theorem return_instruction {p : NatProg} {pc : PC p} (h : isReturn p pc = true) :
    (program p).instruction pc = RAM.Instruction.halt := by
  have hh : ∀ i, i = .halt → ∀ q : (lower i).PC,
      (lower i).instruction q = RAM.Instruction.halt := by
    intro i he q
    subst i
    rfl
  exact hh (fetch p pc.1) (return_fetch h) pc.2

/-- The callable structural code, with a single region exit at source
halt and no changes to the rest of the machine program. -/
noncomputable def region (p : NatProg) (init : Nat) : Code where
  PC := PC p
  finite := inferInstance
  entry := some (start p init)
  instruction := fun pc => if isReturn p pc then .copy 16 16 else (program p).instruction pc
  next := fun pc b => if isReturn p pc then none else some ((program p).next pc b)

-- Sketch: Follow the already verified native program execution.
-- On an ordinary hardware instruction the region has the very
-- same instruction and control successor. A halt at the terminal
-- source point is replaced by the one-step scratch self-copy.
theorem region_trace {p : NatProg} {init : Nat} {pc : PC p} {t : Memory}
    {n : Nat} {f : Program.State (PC p) Memory}
    (h : (program p).run sem n ⟨pc,t⟩ = .halted f)
    (hf : isReturn p f.pc = true) :
    ∃ k ≤ n, (region p init).Trace sem (some pc) t f.memory k := by
  induction n generalizing pc t with
  | zero => simp [Program.run] at h
  | succ n ih =>
    by_cases hr : isReturn p pc = true
    · have he : sem.exec ((program p).instruction pc) t = (none,t) := by
        rw [return_instruction hr]
        rfl
      simp only [Program.run,Program.step,he,Status.halted.injEq] at h
      subst f
      refine ⟨1,by omega,?_⟩
      apply CodeFragment.Trace.step (b:=true) (mid:=t)
      · simp only [region,if_pos hr]
        exact reals.skip t
      · simpa only [region,if_pos hr] using (CodeFragment.Trace.exit t : (region p init).Trace sem none t t 0)
    · cases he : sem.exec ((program p).instruction pc) t with
      | mk result t' =>
        cases result with
        | none =>
          simp only [Program.run,Program.step,he,Status.halted.injEq] at h
          subst f
          exact (hr hf).elim
        | some b =>
          simp only [Program.run,Program.step,he] at h
          obtain ⟨k,hk,hrest⟩ := ih h
          refine ⟨k+1,by omega,?_⟩
          apply CodeFragment.Trace.step (b:=b) (mid:=t')
          · simpa only [region,if_neg hr] using he
          · simpa only [region,if_neg hr] using hrest

-- Sketch: Induction over the source run shows that its terminal
-- instruction is the original source halt.
theorem source_halt {p : NatProg} {W maxMem maxTape : Nat} {s f : NatState} {k : Nat}
    (h : NatRun p W maxMem maxTape s f k) : p[f.pc]? = some .halt := by
  induction h <;> assumption

-- Sketch: Apply the full physical natural simulation, then
-- reinterpret its terminal halt as a callable exit. The natural
-- result, runtime base, contiguous real region and both real
-- payload channels retain the identical represented memory.
theorem region_simulate {p : NatProg} {B W maxMem maxTape k : Nat} {s f : NatState}
    (run : NatRun p W maxMem maxTape s f k) {t : Memory} (ht : Rep B s t) :
    ∃ u n, (region p s.pc).Runs sem t u n ∧ n ≤ instructionFee W*k ∧ Rep B f u ∧
      PreservesOutside t u (structuralCell B) := by
  obtain ⟨u,n,hrep,hframe,hbound,hrun⟩ := simulate (B:=B) run t ht
  have hterm : isReturn p (start p f.pc) = true := by
    change (match fetch p (index p f.pc) with | .halt => true | _ => false) = true
    rw [fetch_eq (source_halt run)]
  obtain ⟨n',hn',hregion⟩ := region_trace (init:=s.pc) hrun hterm
  exact ⟨u,n',hregion,hn'.trans hbound,hrep,hframe⟩

end MachineKit.RealExpanded
