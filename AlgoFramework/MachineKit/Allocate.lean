import Engine.Allocate
import MachineKit.Workspace
import MachineKit.Expanding

/-! Allocation that extends the resident layout with storage owned by the
result. The initialization cost pays for the concrete allocation. -/

namespace MachineKit.Control
open Engine Formalgo.Lib.IR Layout

variable {A : Type} [Layout A] {limit : Nat} {f g : A → Nat}

/-- A stable allocation appends one owned buffer and records its length. -/
def Compiled.allocate (len : Scalar (ready A limit) f) (init : Scalar (ready A limit) g)
    (space : count (A := A) ≤ limit) : Compiled (Kernel.allocate f g) limit where
  stmt := Workspace.allocate (width (A := A)) len.expr init.expr
  formed := Workspace.allocate_formed ..
  factor := 5
  sound := by
    intro W x y k st h hr
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨out, he, hs⟩ := Workspace.allocate_sound len init space hr
    exact ⟨out, f x + 5, he, hs, by omega⟩

/-- The length and initial value are evaluated at the common enlarged
cap before either can affect the original local fields. -/
def Pass.allocate (len : Value limit f) (init : Value limit g)
    (space : count (A := A) ≤ limit) : Pass (Kernel.allocate f g) limit :=
  let range := len.range.join init.range
  let args := Value.together len init range (fun _ => le_rfl)
  { stmt := Workspace.allocate (width (A := A)) len.expr init.expr
    formed := Workspace.allocate_formed ..
    factor := 5
    range := range
    sound := by
      intro W x y k st h hr
      obtain ⟨rfl, rfl⟩ := h
      have hcap : At limit range (range.eval W 1) x st := ⟨W, hr, rfl⟩
      obtain ⟨out, he, hs⟩ := Workspace.allocate_sound_from args.1 args.2 atResident space hcap
      have hle := range.mono (show W ≤ W from le_rfl) (show 1 ≤ f x + 1 by omega)
      exact ⟨out, f x + 5, widen_exec he hle, hs.widen hle, by omega⟩ }

end MachineKit.Control
