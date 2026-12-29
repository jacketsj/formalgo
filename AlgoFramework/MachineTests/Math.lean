import MachineKit.Model

/-! A mathematical proof file with no compiler or RAM imports. -/
namespace MathClient
open Formalgo MachineKit

def update (_ x old : ℕ) := if old < x then x else old

def protocol : IOSpec Input (List ℕ) :=
  ⟨fun p y => y.length = p.2.length⟩

theorem correct (p : Input) : protocol.valid p (run update p) := by
  suffices ∀ (xs : Requests) (a : Array ℕ), (trace update a xs).length = xs.length from
    this p.2 _
  intro xs
  induction xs with
  | nil => intro a; rfl
  | cons q xs ih =>
    intro a
    simp only [trace]
    split <;> simp [ih]

end MathClient
