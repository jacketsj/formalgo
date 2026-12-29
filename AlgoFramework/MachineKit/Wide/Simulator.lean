import Engine.Wide.Replay
import Engine.Wide.ArithmeticConcrete
import MachineKit.VerifiedMoving
import MachineKit.VerifiedWord

/-! # Compile the small-word interpreter and expose its bank

No program growth or arithmetic assumptions remain. The output
bank keeps its original layout, and its tape range contains the
encoded result of the simulated program.
-/
namespace MachineKit.Wide
open Engine Engine.Wide MachineKit.Control Formalgo

noncomputable def simulate (x : VM.State) := (VM.run VM.binaryArithmetic x).2

noncomputable def finish := verified_moving_action(fun x : VM.State => x.2)
noncomputable def machine : VerifiedRegion simulate :=
  (VM.region VM.binaryArithmetic).thenDo finish

theorem compiled :
    ∃ C : Nat, (tdWordRAM Portable.wordArithmetic).SolvableWithin
      ⟨fun (x : VM.State) (y : List Nat) => y = simulate x⟩
      (fun x => C * total machine.plan.cost x) :=
  machine.word

-- Sketch: Replay charges one bounded transition per instruction,
-- one trailing stop test and the output projection.
theorem execute {K d : Nat} (ha : VM.Priced VM.binaryArithmetic K d)
    {L T pc k : Nat} {q xs : List Nat} {f g : Nat → Nat}
    (ht : VM.Trace L T q pc f g k) (hf : VM.Fits L f)
    (hr : Bank.Rep L (VM.slots T) f xs) (hk : k ≤ T) :
    let x := VM.frame T 0 pc L T q xs
    Bank.Rep L (VM.slots T) g (simulate x) ∧
      machine.plan.cost x ≤ T*(VM.fee K d L+2)+2 := by
  obtain ⟨h,hw⟩ := VM.replay ha ht hf hr T hk
  intro x
  refine ⟨h,?_⟩
  change VM.cost VM.binaryArithmetic T x + 1 ≤ _
  have hh := Nat.mul_le_mul_right (VM.fee K d L+2) hk
  change VM.cost VM.binaryArithmetic T x ≤ _ at hw
  omega

end MachineKit.Wide
