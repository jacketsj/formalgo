import Engine.Fields
import Engine.RuleSpec

/-! A deterministic transducer on a fixed product of natural numbers.
No map operations are needed in the update function. -/
namespace Engine
variable {S : Type} [F : Fields S]

abbrev Transition (S : Type) := ℕ → ℕ → S → ℕ × S

def streamStep (f : Transition S) : Transition (ℕ × S) := fun i x a =>
  if a.1 < F.width then (0,a)
  else
    let r := f i x a.2
    (r.1, (a.1,r.2))

/-- Start with all components zero. With insufficient capacity each request
returns zero without changing the state. -/
def stream (f : Transition S) :=
  Access.model (fun n => (n,F.zero)) (fun _ => streamStep f)

def pack (f : Transition S) : Rule := fun i x s =>
  if s.size < F.width then (0,s)
  else
    let r := f i x (F.load 0 s)
    (r.1, F.store 0 r.2 s)

theorem pack_correct (f : Transition S) : MachineKit.Refines (pack f).spec (stream f) := by
  suffices h : (pack f).Implements (fun n => (n,F.zero)) (streamStep f) from h.refines
  apply Rule.Implements.of_abstraction (fun s => (s.size, F.load 0 s))
  · intro n
    simp [F.empty]
  · intro i x s
    by_cases h : s.size < F.width
    · simp [pack, streamStep, h]
    · have enough : 0 + F.width ≤ s.size := by omega
      simp [pack, streamStep, h, F.size, F.roundtrip _ _ _ enough]

end Engine
