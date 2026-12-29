import Engine.Protocol

/-! The chosen value must be the value returned on the next request.
The observer may depend on the entire sequence of these values. -/
namespace History
open Engine

abbrev Reply (n : Nat) := {x : Nat // x ≤ n}

def delay : Object Reply (Nat × Nat) Nat Nat where
  initial := 0
  update input old := do
    let next ← Method.ask input.2
    return (old,next.val)

def delayed : Protocol (Nat × Nat) Nat Nat :=
  ⟨0,fun input old y next => y = old ∧ next ≤ input.2⟩

theorem delay_ok : delay.Realizes delayed := by
  apply Object.via Eq rfl
  rintro input old _ rfl
  exact fun next => ⟨next.val,⟨rfl,next.property⟩,rfl⟩

def peak : Object Reply Nat Nat Nat :=
  ⟨0,fun x old => pure (max old x,max old x)⟩

def greatest (xs : List Nat) := xs.foldr (fun x old => max old x) 0

theorem peak_ok : peak.Realizes (.history fun xs y => y = greatest xs) :=
  Object.summarize greatest rfl fun _ _ => ⟨rfl,rfl⟩

theorem correct : (delay.pipe peak).Realizes
    (delayed.pipe (.history fun xs y => y = greatest xs)) := delay_ok.pipe peak_ok
end History
