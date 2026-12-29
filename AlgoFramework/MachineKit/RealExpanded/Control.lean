import MachineKit.RealExpanded.Step
import Mathlib.Data.Fintype.Sigma

/-!
# Compose finite real instruction regions into a program

Use the source control point together with the local fragment's
control point. Ordinary fragment exits transfer to the next
source point, while a branch's one native equality test selects
its destination. The natural division region may have many
executed steps but only one finite local control graph.
-/
namespace MachineKit.RealExpanded
open Formalgo Formalgo.Lib.IR Engine Engine.NativeReal

abbrev Index (p : NatProg) := Fin (p.length+1)

def index (p : NatProg) (i : Nat) : Index p := ⟨min i p.length,Nat.lt_succ_of_le (min_le_right _ _)⟩

def fetch (p : NatProg) (i : Index p) : NatInstr := p[i.val]?.getD .halt

-- Sketch: The current valid source instruction is the fetched one;
-- the extra program index corresponds to out-of-range halt.
theorem fetch_eq {p : NatProg} {pc : Nat} {i : NatInstr} (h : p[pc]? = some i) :
    fetch p (index p pc) = i := by
  obtain ⟨hlt,_⟩ := List.getElem?_eq_some_iff.mp h
  simp [fetch,index,min_eq_left hlt.le,h]

-- Sketch: A present source instruction is in range so the clamped
-- index has its original value.
theorem index_val {p : NatProg} {pc : Nat} {i : NatInstr} (h : p[pc]? = some i) :
    (index p pc).val = pc := min_eq_left (List.getElem?_eq_some_iff.mp h).1.le

noncomputable def block (p : NatProg) (i : Index p) : Code := lower (fetch p i)

/-- Dependent control point: finitely many source indices, each
with its own finite native instruction graph. -/
def PC (p : NatProg) := Σ i : Index p, (block p i).PC

noncomputable instance (p : NatProg) : Fintype (PC p) := by
  letI : ∀ i : Index p, Fintype (block p i).PC := fun i => (block p i).finite
  unfold PC
  infer_instance

/-- Entry point of a single lowered instruction. -/
noncomputable def localEntry (i : NatInstr) : (lower i).PC :=
  (lower i).entry.get (lower_hasEntry i)

/-- Entry point of a source instruction region. -/
noncomputable def start (p : NatProg) (i : Nat) : PC p :=
  ⟨index p i, localEntry (fetch p (index p i))⟩

/-- Transfer a local exit to the entry of the following region. -/
noncomputable def resume (p : NatProg) (i : Index p) (next : Nat) (pc : Option (block p i).PC) : PC p :=
  match pc with
  | none => start p next
  | some q => ⟨i,q⟩

/-- The expanded physical program. Its instruction set is exactly
RealRAM.withDivision, including the native indirect accesses,
real arithmetic and equality tests from every fragment. -/
noncomputable def program (p : NatProg) : Program (PC p) Instruction Bool where
  init := start p 0
  instruction := fun pc => (block p pc.1).instruction pc.2
  next := fun pc b => resume p pc.1 (destination pc.1.val (fetch p pc.1) b)
    ((block p pc.1).next pc.2 b)

-- Sketch: The selected local control point is the global entry
-- whenever the fragment begins execution.
theorem resume_entry (p : NatProg) (i j : Nat) :
    resume p (index p i) j (block p (index p i)).entry = start p i := by
  have h : (block p (index p i)).entry = some (localEntry (fetch p (index p i))) :=
    (Option.coe_get (lower_hasEntry (fetch p (index p i)))).symm
  rw [h]
  rfl

-- Sketch: Induct on the actual native fragment trace. For every
-- intermediate instruction the control point remains in the same
-- region. Its exit goes to the specified next source entry, and
-- the arbitrary target suffix can execute immediately.
theorem resume_trace {p : NatProg} {i : Index p} {pc : Option (block p i).PC}
    {t u : Memory} {k : Nat} (h : (block p i).Trace sem pc t u k) (j n : Nat)
    (hj : ∀ b, destination i.val (fetch p i) b = j) :
    (program p).run sem (k+n) ⟨resume p i j pc,t⟩ =
      (program p).run sem n ⟨start p j,u⟩ := by
  induction h with
  | exit => simp only [Nat.zero_add,resume]
  | @step pc t mid u b k hs tail ih =>
    rw [Nat.add_right_comm k 1 n,Program.run]
    simp only [Program.step,resume,program,hs]
    change (program p).run sem (k+n) ⟨resume p i (destination i.val (fetch p i) b)
      ((block p i).next pc b),mid⟩ = _
    rw [hj b]
    exact ih

-- Sketch: A translated ordinary instruction has a common exit
-- destination for both possible native reply bits. Substitute its
-- actual fetched fragment and compose the trace with any suffix.
theorem advance {p : NatProg} {pc j : Nat} {i : NatInstr} {t u : Memory} {k : Nat}
    (hf : p[pc]? = some i) (h : (lower i).Runs sem t u k)
    (hdest : ∀ b, destination pc i b = j) (n : Nat) :
    (program p).run sem (k+n) ⟨start p pc,t⟩ =
      (program p).run sem n ⟨start p j,u⟩ := by
  have hh : (block p (index p pc)).Runs sem t u k := by
    unfold block
    rwa [fetch_eq hf]
  have hd : ∀ b, destination (index p pc).val (fetch p (index p pc)) b = j := by
    intro b
    rw [fetch_eq hf,index_val hf]
    exact hdest b
  have htrace := resume_trace hh j n hd
  rw [resume_entry] at htrace
  exact htrace

-- Sketch: A single-instruction fragment's entry emits precisely that
-- instruction and both outcomes lead directly to the local exit.
theorem single_entry (c : Code) (ins : Instruction) (hc : c.entry.isSome)
    (he : c = CodeFragment.single ins) (b : Bool) :
    c.instruction (c.entry.get hc) = ins ∧ c.next (c.entry.get hc) b = none := by
  subst c
  exact ⟨rfl,rfl⟩

-- Sketch: At an entry whose fragment consists of a single native
-- instruction, the observed Boolean outcome determines the destination.
theorem advance_single {p : NatProg} {pc : Nat} {i : NatInstr} (hf : p[pc]? = some i)
    (ins : Instruction) (hi : lower i = CodeFragment.single ins) (t u : Memory) (b : Bool)
    (h : sem.exec ins t = (some b,u)) (n : Nat) :
    (program p).run sem (n+1) ⟨start p pc,t⟩ =
      (program p).run sem n ⟨start p (destination pc i b),u⟩ := by
  have hlocal (i : NatInstr) (h : lower i = CodeFragment.single ins) :
      (lower i).instruction (localEntry i) = ins :=
    (single_entry (lower i) ins (lower_hasEntry i) h b).1
  have hlast (i : NatInstr) (h : lower i = CodeFragment.single ins) :
      (lower i).next (localEntry i) b = none :=
    (single_entry (lower i) ins (lower_hasEntry i) h b).2
  rw [Program.run]
  have he : (program p).instruction (start p pc) = ins := by
    change (lower (fetch p (index p pc))).instruction (localEntry (fetch p (index p pc))) = ins
    rw [fetch_eq hf]
    exact hlocal i hi
  have hn : (program p).next (start p pc) b = start p (destination pc i b) := by
    change resume p (index p pc) (destination (index p pc).val (fetch p (index p pc)) b)
      ((lower (fetch p (index p pc))).next (localEntry (fetch p (index p pc))) b) = _
    have hlast' := hlast (fetch p (index p pc)) ((congrArg lower (fetch_eq hf)).trans hi)
    rw [hlast']
    change start p (destination (index p pc).val (fetch p (index p pc)) b) = _
    rw [fetch_eq hf,index_val hf]
  simp only [Program.step,he,h,hn]

-- Sketch: The source halt lowers to the native halt instruction.
theorem stop {p : NatProg} {pc : Nat} (hf : p[pc]? = some .halt) (t : Memory) :
    (program p).run sem 1 ⟨start p pc,t⟩ = .halted ⟨start p pc,t⟩ := by
  have he : (program p).instruction (start p pc) = RAM.Instruction.halt := by
    change (lower (fetch p (index p pc))).instruction (localEntry (fetch p (index p pc))) = _
    rw [fetch_eq hf]
    rfl
  simp [Program.run,Program.step,he,sem,RAM.semantics]

end MachineKit.RealExpanded
