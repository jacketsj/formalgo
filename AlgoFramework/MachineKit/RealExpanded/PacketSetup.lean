import MachineKit.RealExpanded.PacketScan

/-!
# Physical packet-scan controls and register reset

The caller supplies the source base and encoded word count in two
scratch cells. Six native instructions initialize the actual scan
from the protected runtime arena base. A separate fixed sequence
clears the sixteen source registers, so packet import can initialize
an original portable program without a hidden state reset.
-/
namespace MachineKit.RealExpanded.PacketScan
open Formalgo Engine Engine.NativeReal

/-- Copy the caller's source base 22, add length 23, and form the
first physical marker address B+12 from base cell 24. -/
def setup : Code :=
  (((((copy 16 22).thenDo (binary .add 17 16 23)).thenDo (constant 18 12)).thenDo
    (binary .add 18 24 18)).thenDo (constant 19 1)).thenDo (constant 20 4)

-- Sketch: The source base and count are consumed by actual
-- pointer arithmetic. The arena base remains in its protected
-- cell. The six stores affect only the scratch prefix.
theorem setup_runs (S n B : Nat) (t : Memory) (hs : t.read 22 = (S:ℝ))
    (hn : t.read 23 = (n:ℝ)) (hb : t.read 24 = (B:ℝ)) :
    ∃ u, setup.Runs sem t u 6 ∧ u.read 16 = (S:ℝ) ∧
      u.read 17 = ((S+n:Nat):ℝ) ∧ u.read 18 = ((B+12:Nat):ℝ) ∧
      u.read 19 = 1 ∧ u.read 20 = 4 ∧ PreservesOutside t u (fun a => a<24) := by
  let t₁ := t.write 16 (S:ℝ)
  have h₁ : (copy 16 22).Runs sem t t₁ 1 := by simpa only [t₁,hs] using copy_runs t 16 22
  have hsum : evalOp .add (t₁.read 16) (t₁.read 23) = ((S+n:Nat):ℝ) := by
    simp [t₁,Tape.write,hn,evalOp,Nat.cast_add]
  let t₂ := t₁.write 17 ((S+n:Nat):ℝ)
  have h₂ : (binary .add 17 16 23).Runs sem t₁ t₂ 1 := by
    simpa only [t₂,hsum] using binary_runs t₁ .add 17 16 23
  let t₃ := t₂.write 18 12
  have haddr : evalOp .add (t₃.read 24) (t₃.read 18) = ((B+12:Nat):ℝ) := by
    simp [t₃,t₂,t₁,Tape.write,hb,evalOp,Nat.cast_add]
  let t₄ := t₃.write 18 ((B+12:Nat):ℝ)
  have h₄ : (binary .add 18 24 18).Runs sem t₃ t₄ 1 := by
    simpa only [t₄,haddr] using binary_runs t₃ .add 18 24 18
  let t₅ := t₄.write 19 1
  let u := t₅.write 20 4
  refine ⟨u,(((((h₁.thenDo h₂).thenDo (constant_runs t₂ 18 12)).thenDo h₄).thenDo
    (constant_runs t₄ 19 1)).thenDo (constant_runs t₅ 20 4)),?_,?_,?_,?_,?_,?_⟩
  all_goals try simp [u,t₅,t₄,t₃,t₂,t₁,Tape.write]
  intro a ha
  change ¬a<24 at ha
  simp [u,t₅,t₄,t₃,t₂,t₁,Tape.write,show a ≠ 16 by omega,show a ≠ 17 by omega,
    show a ≠ 18 by omega,show a ≠ 19 by omega,show a ≠ 20 by omega]

/-- A statically sized range of constant zero writes. The caller
uses this only for the fixed sixteen source registers. -/
def clearRange (start : Nat) : Nat → Code
  | 0 => CodeFragment.skip Instruction
  | n+1 => (constant start 0).thenDo (clearRange (start+1) n)

-- Sketch: Each actual scalar constant clears one cell. The suffix
-- write range is disjoint from the head, preserving that zero.
theorem clearRange_runs (start n : Nat) (t : Memory) :
    ∃ u, (clearRange start n).Runs sem t u n ∧
      (∀ a, start ≤ a → a < start+n → u.read a=0) ∧
      PreservesOutside t u (fun a => start ≤ a ∧ a < start+n) := by
  induction n generalizing start t with
  | zero => exact ⟨t,CodeFragment.runs_skip sem t,fun a ha hb => (by omega : False).elim,
      fun _ _ => rfl⟩
  | succ n ih =>
    let v := t.write start 0
    obtain ⟨u,hu,hvals,hframe⟩ := ih (start+1) v
    refine ⟨u,?_,?_,?_⟩
    · simpa only [clearRange,show 1+n=n+1 by omega] using (constant_runs t start 0).thenDo hu
    · intro a ha hb
      by_cases he : a=start
      · subst a
        rw [hframe start (by omega)]
        simp [v,Tape.write]
      · exact hvals a (by omega) (by omega)
    · intro a ha
      refine (hframe a (by omega)).trans ?_
      exact PreservesOutside.write t start 0 a (by omega)

/-- Fixed source register initialization, independent of input size. -/
def clearRegisters : Code := clearRange 0 16

-- Sketch: The fixed range is precisely the source's register bank.
theorem clearRegisters_runs (t : Memory) :
    ∃ u, clearRegisters.Runs sem t u 16 ∧ (∀ a<16, u.read a=0) ∧
      PreservesOutside t u (fun a => a<16) := by
  obtain ⟨u,hu,hvals,hframe⟩ := clearRange_runs 0 16 t
  exact ⟨u,hu,(fun a ha => hvals a (by omega) (by simpa using ha)),
    (fun a ha => hframe a (by omega))⟩

end MachineKit.RealExpanded.PacketScan
