import MachineKit.QuoteChanges
import MachineKit.Protected
import MachineKit.Effect

/-! Bound the net change of an action using only selected input fields.
The merge can restore the other fields from any state. This lets the same
expression laws bound a single action and a call inside nested iteration. -/
namespace MachineKit.Control.Effect
open Engine
variable {A B : Type} [Layout A] [Layout B]

/-- Restore the missing fields from the current state. The resulting
fixed-field invariant supplies exactly the context of the action. -/
def action [Inhabited A] (keep : A → A) (out : B → B) (f : A → B)
    (merge : A → A → A) (restore : ∀ x, merge x (keep x) = x)
    (estimate : ∀ x, Change (merge x) f)
    (uniform : ∀ x, (estimate x).delta = (estimate default).delta)
    (save : Protected keep (fun x => out (f x))) :
    Effect keep out (Kernel.act f) where
  delta := (estimate default).delta.once
  sound := by
    intro m n x y k hm hmn hx hk hr
    obtain ⟨rfl,rfl⟩ := hr
    have fixed : Fixed (merge x) m x := by
      have h := (Fixed.start (u := merge x) hk).step
      rwa [restore] at h
    have le := (estimate x).sound hm hmn hx fixed
    rw [uniform] at le
    exact ⟨le,save.sound hm hk⟩

def narrow {p : Kernel A B} {keep : A → A} {out : B → B}
    (h : Effect keep out p) (target : B → B) (ok : Protected out target) :
    Effect keep target p := h.restrict target (fun hm hb => ok.sound hm hb)

def weakenInput {p : Kernel A B} {keep : A → A} {out : B → B}
    (h : Effect keep out p) (source : A → A) (ok : Protected source keep) :
    Effect source out p where
  delta := h.delta
  sound hm hle hs hkeep := h.sound hm hle hs (ok.sound hm hkeep)

def asDrift {p : Kernel A A} {keep : A → A}
    (h : Effect keep keep p) (ok : Protected id keep) : Drift p :=
  h.drift (fun hm hx => ok.start hm hx)

end MachineKit.Control.Effect
