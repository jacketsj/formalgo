import MachineKit.Focus
import MachineKit.Expanding

/-! Word-sized array operations can evaluate expressions at an enlarged
numeric cap. Their envelope is precisely the cap needed by those expressions. -/
namespace MachineKit.Control.Location
open Engine
variable {A : Type} [Layout A] {limit : Nat} {p : Focus A (List Nat)} {ix val : A → Nat}

/-- Read with a computed index, retaining exactly its growth envelope. -/
def readValue (r : Location limit p) (i : Value limit ix) :
    Pass (Kernel.act (p.read ix)) limit :=
  let implementation := r.readFrom (i.promote i.range (fun _ => le_rfl)) (atResident (r := i.range))
  { stmt := implementation.stmt
    formed := implementation.formed
    factor := implementation.factor
    range := i.range
    sound := by
      intro W x y k st h hr
      change y = p.read ix x ∧ k = 1 at h
      obtain ⟨rfl, rfl⟩ := h
      exact implementation.sound ⟨rfl, rfl⟩ ⟨W, hr, rfl⟩ }

/-- Compute the index and value in the same enlarged cap, then update the
focused array using its exact writeback proof. -/
def writeValue (r : Location limit p) (i : Value limit ix) (v : Value limit val) :
    Pass (Kernel.act (p.set ix val)) limit :=
  let range := i.range.join v.range
  let pair := i.together v range (fun _ => le_rfl)
  let implementation := r.writeFrom pair.1 pair.2 (atResident (r := range))
  { stmt := implementation.stmt
    formed := implementation.formed
    factor := implementation.factor
    range := i.range.join v.range
    sound := by
      intro W x y k st h hr
      change y = p.set ix val x ∧ k = 1 at h
      obtain ⟨rfl, rfl⟩ := h
      exact implementation.sound ⟨rfl, rfl⟩ ⟨W, hr, rfl⟩ }

end MachineKit.Control.Location
