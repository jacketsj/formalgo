import MachineKit.Changes
import Mathlib.Logic.Function.Iterate

/-! A polynomial estimate may involve both a bound on the initial
values and the number of updates so far. A proven estimate can be used
to pay for increments of other fields. -/
namespace MachineKit.Control

/-- Bound an observation made after any number of updates. -/
structure Along {A B : Type} [Layout A] [Layout B] (u : A → A) (f : A → B) where
  bound : Envelope
  sound : ∀ {m x}, 1 < m → SizeOK m x → ∀ k, SizeOK (bound.eval m k) (f (u^[k] x))

/-- An expression can keep one copy of the current field plus a
polynomial allowance. Its other arguments may refer to any already
bounded observation, including changed fields. -/
structure Increment {A B C : Type} [Layout A] [Layout B] [Layout C]
    (u : A → A) (field : A → B) (f : A → C) where
  delta : Envelope
  sound : ∀ {m x}, 1 < m → SizeOK m x → ∀ k n, m ≤ n → SizeOK n (field (u^[k] x)) →
    SizeOK (n + delta.eval m k) (f (u^[k] x))

end MachineKit.Control
