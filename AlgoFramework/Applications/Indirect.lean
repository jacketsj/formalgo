import Engine.AccessFacts
import Engine.AccessCompiler

namespace Applications.Indirect
open Engine.Access

def impl : Request := fun _ i x => do
  let j ← read i
  write j x
  read i

def start (_ : ℕ) : ℕ → ℕ := fun _ => 0

def step (n i x : ℕ) (s : ℕ → ℕ) : ℕ × (ℕ → ℕ) :=
  let j := if i < n then s i else 0
  let t := fun k => if j < n ∧ k = j then x else s k
  (if i < n then t i else 0, t)

def rep (n : ℕ) (a : Array ℕ) (s : ℕ → ℕ) : Prop :=
  a.size = n ∧ ∀ i, cell a i = if i < n then s i else 0

theorem correct : MachineKit.Refines (spec impl) (model start step) := by
  apply simulate rep
  · intro n
    simp [rep, start]
  · intro n i x a s h
    rcases h with ⟨hs, hr⟩
    access_step [impl, step, rep]
    simp only [hs, hr, true_and]
    grind

derive_machine fast from correct

end Applications.Indirect
