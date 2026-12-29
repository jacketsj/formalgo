import MachineKit.Portable
import Engine.NativeRealQuotient.Run

/-!
# Natural state on the expanded exact real target

Leave the sixteen source registers at their original addresses.
An eight-cell scratch interval supports the native natural quotient
routine. Cell 24 holds a protected run-time base B≥25. A contiguous real
payload region can precede the two natural address channels, and
the other two channels may also hold arbitrary real payloads.
The source's natural arithmetic is represented by exact casts,
while the hardware cells and operations are those of the real RAM.
-/
namespace MachineKit.RealExpanded
open Formalgo Formalgo.Lib.IR Engine.NativeReal
open MachineKit.Portable (regAddr)

/-- Logical tape addresses in the first channel after a dynamic base. -/
def tapeAddr (B i : Nat) := B+4*i

/-- Logical heap addresses in the second channel. -/
def memAddr (B i : Nat) := B+4*i+1

/-- Writable natural cells: the register/scratch prefix and the
first two channels after B. The protected base and all real
payload addresses are outside this set. -/
def structuralCell (B a : Nat) : Prop := a < 24 ∨ ∃ i, a = tapeAddr B i ∨ a = memAddr B i

/-- Two interleaved channels available for real payload. -/
def valueAddr (B i : Nat) := B+4*i+2

def auxAddr (B i : Nat) := B+4*i+3

-- Sketch: The first real payload channel has a distinct residue
-- modulo four and lies beyond the protected scratch prefix.
theorem valueAddr_outside (B i : Nat) (hB : 25 ≤ B) : ¬structuralCell B (valueAddr B i) := by
  rintro (h | ⟨j,h | h⟩) <;> simp only [valueAddr,tapeAddr,memAddr] at * <;> omega

-- Sketch: The second payload channel likewise has its own residue.
theorem auxAddr_outside (B i : Nat) (hB : 25 ≤ B) : ¬structuralCell B (auxAddr B i) := by
  rintro (h | ⟨j,h | h⟩) <;> simp only [auxAddr,tapeAddr,memAddr] at * <;> omega

-- Sketch: The contiguous real allocation and protected base cell
-- precede every natural channel address and follow the scratch.
theorem interval_outside {B a : Nat} (ha : 24 ≤ a) (hb : a < B) : ¬structuralCell B a := by
  rintro (h | ⟨i,h | h⟩) <;> (try simp only [tapeAddr,memAddr] at *) <;> omega

-- Sketch: A direct write to a structural address preserves all
-- cells outside the structural write set.
theorem structural_write (B : Nat) (t : Memory) (a : Nat) (v : ℝ) (ha : structuralCell B a) :
    PreservesOutside t (t.write a v) (structuralCell B) :=
  (PreservesOutside.write t a v).mono (fun j h => h.symm ▸ ha)

-- Sketch: The shared external frame is transitive across fragments.
theorem structural_trans {B : Nat} {t u v : Memory}
    (h₁ : PreservesOutside t u (structuralCell B)) (h₂ : PreservesOutside u v (structuralCell B)) :
    PreservesOutside t v (structuralCell B) := fun a ha => (h₂ a ha).trans (h₁ a ha)

/-- The full natural state is represented independently of its pc;
all eight scratch cells are unconstrained. -/
structure Rep (B : Nat) (s : NatState) (t : Memory) : Prop where
  reg : ∀ r, t.read (regAddr r) = (s.reg r:ℝ)
  mem : ∀ i, t.read (memAddr B i) = (s.mem i:ℝ)
  tape : ∀ i, t.read (tapeAddr B i) = (s.tape i:ℝ)
  floor : 25 ≤ B
  base : t.read 24 = (B:ℝ)

namespace Rep
variable {B : Nat} {s : NatState} {t : Memory}

-- Sketch: Write the selected register and retain every other
-- register, interleaved tape cell and heap cell by address disjointness.
theorem reg_write (h : Rep B s t) (r : NReg) (v : Nat) :
    Rep B {s with reg := Function.update s.reg r v} (t.write (regAddr r) (v:ℝ)) := by
  have hB := h.floor
  constructor
  · intro q
    by_cases he : q = r
    · subst q
      simp [Tape.write]
    · have hn : regAddr q ≠ regAddr r := fun e => he (Fin.ext e)
      simp [Tape.write,hn,he,h.reg q]
  · intro i
    have hn : memAddr B i ≠ regAddr r := by have := r.isLt; unfold memAddr regAddr; omega
    simp [Tape.write,hn,h.mem i]
  · intro i
    have hn : tapeAddr B i ≠ regAddr r := by have := r.isLt; unfold tapeAddr regAddr; omega
    simp [Tape.write,hn,h.tape i]
  · exact hB
  · simpa [Tape.write,show 24 ≠ regAddr r by have := r.isLt; unfold regAddr; omega] using h.base

-- Sketch: Distinct heap cells are injectively addressed, and
-- parity distinguishes their addresses from all tape addresses.
theorem mem_write (h : Rep B s t) (i v : Nat) :
    Rep B {s with mem := Function.update s.mem i v} (t.write (memAddr B i) (v:ℝ)) := by
  have hB := h.floor
  constructor
  · intro r
    have hn : regAddr r ≠ memAddr B i := by have := r.isLt; unfold regAddr memAddr; omega
    simp [Tape.write,hn,h.reg r]
  · intro j
    by_cases he : j = i
    · subst j
      simp [Tape.write]
    · have hn : memAddr B j ≠ memAddr B i := by unfold memAddr; omega
      simp [Tape.write,hn,he,h.mem j]
  · intro j
    have hn : tapeAddr B j ≠ memAddr B i := by unfold tapeAddr memAddr; omega
    simp [Tape.write,hn,h.tape j]
  · exact hB
  · simpa [Tape.write,show 24 ≠ memAddr B i by unfold memAddr; omega] using h.base

-- Sketch: The same injection and parity argument applies to a
-- logical tape update, leaving the heap and registers untouched.
theorem tape_write (h : Rep B s t) (i v : Nat) :
    Rep B {s with tape := Function.update s.tape i v} (t.write (tapeAddr B i) (v:ℝ)) := by
  have hB := h.floor
  constructor
  · intro r
    have hn : regAddr r ≠ tapeAddr B i := by have := r.isLt; unfold regAddr tapeAddr; omega
    simp [Tape.write,hn,h.reg r]
  · intro j
    have hn : memAddr B j ≠ tapeAddr B i := by unfold memAddr tapeAddr; omega
    simp [Tape.write,hn,h.mem j]
  · intro j
    by_cases he : j = i
    · subst j
      simp [Tape.write]
    · have hn : tapeAddr B j ≠ tapeAddr B i := by unfold tapeAddr; omega
      simp [Tape.write,hn,he,h.tape j]
  · exact hB
  · simpa [Tape.write,show 24 ≠ tapeAddr B i by unfold tapeAddr; omega] using h.base

-- Sketch: Physical scratch addresses are disjoint from all
-- logical state cells.
theorem scratch (h : Rep B s t) (i : Nat) (v : ℝ) (lo : 16 ≤ i) (hi : i < 24) :
    Rep B s (t.write i v) := by
  have hB := h.floor
  constructor
  · intro r
    have hn : regAddr r ≠ i := by have := r.isLt; unfold regAddr; omega
    simp [Tape.write,hn,h.reg r]
  · intro j
    have hn : memAddr B j ≠ i := by unfold memAddr; omega
    simp [Tape.write,hn,h.mem j]
  · intro j
    have hn : tapeAddr B j ≠ i := by unfold tapeAddr; omega
    simp [Tape.write,hn,h.tape j]
  · exact hB
  · simpa [Tape.write,show 24 ≠ i by omega] using h.base

-- Sketch: Natural-state pc updates are invisible to the cell view.
theorem atPC (h : Rep B s t) (pc : Nat) : Rep B {s with pc := pc} t := ⟨h.reg,h.mem,h.tape,h.floor,h.base⟩

-- Sketch: A complete native quotient changes only the destination
-- register and the eight scratch cells. The quotient's explicit
-- output equation supplies the changed register value.
theorem quotient_write (h : Rep B s t) (dst : NReg) (v : Nat) (u : Memory)
    (hv : u.read (regAddr dst) = (v:ℝ))
    (hf : PreservesOutside t u (fun a => Quotient.reserved 16 a ∨ a=regAddr dst)) :
    Rep B {s with reg := Function.update s.reg dst v} u := by
  have hB := h.floor
  constructor
  · intro q
    by_cases he : q = dst
    · subst q
      simpa using hv
    · change u.read (regAddr q) = (Function.update s.reg dst v q:ℝ)
      rw [Function.update_of_ne he]
      refine (hf _ ?_).trans (h.reg q)
      intro hh
      rcases hh with hh | hh
      · have hq := q.isLt
        unfold Quotient.reserved regAddr at hh
        omega
      · exact he (Fin.ext hh)
  · intro i
    refine (hf _ ?_).trans (h.mem i)
    intro hh
    rcases hh with hh | hh <;>
      have hd := dst.isLt <;> unfold Quotient.reserved memAddr regAddr at * <;> omega
  · intro i
    refine (hf _ ?_).trans (h.tape i)
    intro hh
    rcases hh with hh | hh <;>
      have hd := dst.isLt <;> unfold Quotient.reserved tapeAddr regAddr at * <;> omega

  · exact hB
  · refine (hf 24 ?_).trans h.base
    intro hh
    rcases hh with hh | hh
    · unfold Quotient.reserved at hh
      omega
    · have hd := dst.isLt
      unfold regAddr at hh
      omega

end Rep
end MachineKit.RealExpanded
