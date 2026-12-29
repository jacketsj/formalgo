import Engine.WorkEstimate
import MachineKit.Domain

/-! A completed frontend certificate may be restated with a simpler
asymptotic work estimate, including the same input reading cost. -/

namespace MachineKit.Portable
open Formalgo Formalgo.Lib.IR

theorem Certificate.estimate {A B : Type} [Code A Nat] [Code B Nat]
    {p : Prog} {goal : IOSpec A B} (actual advertised : A → Nat)
    (h : Engine.Dominated actual advertised)
    (cert : Certificate p goal (Control.total actual)) :
    Certificate p goal (Control.total advertised) := by
  obtain ⟨C, hc⟩ := h
  apply cert.bound
  refine ⟨C + 1, fun x => ?_⟩
  unfold Control.total
  rw [Nat.add_mul, Nat.one_mul]
  have hlarge : advertised x + 1 ≤ advertised x + (Control.words x).length + 1 := by omega
  have hactual := (hc x).trans (Nat.mul_le_mul_left C hlarge)
  omega

/-- For a domain certificate the comparison can be stated entirely on
the representation's input budgets. -/
theorem Certificate.estimateOn {A X B : Type} [Code X Nat] [Code B Nat]
    {p : Prog} {goal : IOSpec A B} (d : Engine.Domain A X) (actual advertised : X → Nat)
    (h : Engine.Dominated actual advertised)
    (cert : @Certificate A B (d.code Nat) _ p goal (fun x => Control.total actual (d.encode x))) :
    @Certificate A B (d.code Nat) _ p goal (fun x => Control.total advertised (d.encode x)) := by
  letI : Code A Nat := d.code Nat
  exact Certificate.estimate (fun x => actual (d.encode x)) (fun x => advertised (d.encode x))
    (h.comp d.encode) cert

end MachineKit.Portable
