import MachineKit.Represented
import Engine.Call

/-! A time estimate can be computed from a representation directly.
Agreement on encoded inputs suffices for exact recoding and for the
public correctness certificate. -/
namespace Engine.Kernel.Recode
variable {A B X Y D : Type} {p : Kernel A B} {q : Kernel X Y}

/-- Recoding a priced call preserves the result and its exact charge
on every input in the chosen domain. -/
theorem call (a : Domain A X) (b : Domain B Y) (f : A → B) (time : A → Nat)
    (g : X → Y) (price : X → Nat)
    (same : ∀ x, g (a.encode x) = b.encode (f x)) (agree : ∀ x, price (a.encode x) = time x) :
    Recode a.encode b.encode (Kernel.call f time) (Kernel.call g price) where
  run := by
    intro x y k h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(same x).symm, congrArg (· + 1) (agree x).symm⟩

/-- Transfer a mathematical specification with a directly observed
physical time estimate. -/
theorem observed (a : Domain A X) (b : Domain B Y) (h : Recode a.encode b.encode p q)
    {spec : A → B → Prop} {time : A → Nat} (s : p.Solves spec time)
    (price : X → Nat) (agree : ∀ x, price (a.encode x) = time x) :
    q.SolvesOn a (fun x y => ∃ r, y = b.encode r ∧ spec x r) price := by
  intro x
  change q.Meets (a.encode x) (fun y => ∃ r, y = b.encode r ∧ spec x r) (price (a.encode x))
  rw [agree]
  exact h.meets (s x) (fun r hr => ⟨r, rfl, hr⟩)

/-- The same transfer when the mathematical proof already restricts its
input to an earlier domain. -/
theorem observedOn (a : Domain A X) (b : Domain B Y) (h : Recode a.encode b.encode p q)
    {d : Domain D A} {spec : D → B → Prop} {time : A → Nat} (s : p.SolvesOn d spec time)
    (price : X → Nat) (agree : ∀ x, price (a.encode x) = time x) :
    q.SolvesOn (d.comp a) (fun x y => ∃ r, y = b.encode r ∧ spec x r) price := by
  intro x
  change q.Meets (a.encode (d.encode x)) (fun y => ∃ r, y = b.encode r ∧ spec x r)
    (price (a.encode (d.encode x)))
  rw [agree]
  exact h.meets (s x) (fun r hr => ⟨r, rfl, hr⟩)

end Engine.Kernel.Recode

namespace MachineKit.Portable
open Engine Formalgo Formalgo.Lib.IR
variable {A B X Y : Type} [Code X Nat] [Code Y Nat]

/-- Recover the public time estimate from the directly observed physical
estimate. The encoded input contributes the identical I/O allowance. -/
theorem Certificate.observedTime (a : Domain A X) (b : Domain B Y)
    (time : A → Nat) (price : X → Nat) (agree : ∀ x, price (a.encode x) = time x)
    {p : Prog} {spec : A → B → Prop}
    (cert : @Certificate A Y (a.code Nat) _ p ⟨fun x y => ∃ r, y = b.encode r ∧ spec x r⟩
      (fun x => Control.total price (a.encode x))) :
    @Certificate A B (a.code Nat) (b.code Nat) p ⟨spec⟩ (@Control.total A (a.code Nat) time) := by
  have eq : (fun x => Control.total price (a.encode x)) = @Control.total A (a.code Nat) time := by
    funext x
    change price (a.encode x) + (Code.encode (Value := Nat) (a.encode x)).length + 1 =
      time x + (Code.encode (Value := Nat) (a.encode x)).length + 1
    rw [agree]
  rw [← eq]
  exact Certificate.represented a b cert

/-- Recover the mathematical time on a previously encoded public domain. -/
theorem Certificate.observedTimeOn {D : Type} (d : Domain D A) (a : Domain A X) (b : Domain B Y)
    (time : A → Nat) (price : X → Nat) (agree : ∀ x, price (a.encode x) = time x)
    {p : Prog} {spec : D → B → Prop}
    (cert : @Certificate D Y ((d.comp a).code Nat) _ p ⟨fun x y => ∃ r, y = b.encode r ∧ spec x r⟩
      (fun x => Control.total price ((d.comp a).encode x))) :
    @Certificate D B ((d.comp a).code Nat) (b.code Nat) p ⟨spec⟩
      (fun x => @Control.total A (a.code Nat) time (d.encode x)) := by
  have eq : (fun x => Control.total price ((d.comp a).encode x)) =
      (fun x => @Control.total A (a.code Nat) time (d.encode x)) := by
    funext x
    change price (a.encode (d.encode x)) +
        (Code.encode (Value := Nat) (a.encode (d.encode x))).length + 1 =
      time (d.encode x) + (Code.encode (Value := Nat) (a.encode (d.encode x))).length + 1
    rw [agree]
  rw [← eq]
  exact Certificate.represented (d.comp a) b cert

end MachineKit.Portable
