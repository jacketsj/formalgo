import Engine.Materialize

namespace Derivation
open Engine

structure Rule (Symbol : Type) where
  target : Symbol
  floor : Nat
  factor : Nat
  fee : Nat
  positive : 1 ≤ factor

def Rule.value (rule : Rule Symbol) (value : Nat) : Nat :=
  max rule.floor (rule.factor * value + rule.fee)

structure System (Symbol : Type) where
  axioms : List (Symbol × Nat)
  rules : Symbol → List (Rule Symbol)

inductive Derives (system : System Symbol) : Symbol → Nat → Prop
  | initial {symbol value} : (symbol, value) ∈ system.axioms → Derives system symbol value
  | applyRule {symbol value rule} :
      Derives system symbol value → rule ∈ system.rules symbol →
      Derives system rule.target (rule.value value)

def System.routing (system : System Symbol) : Routing Symbol Nat (Rule Symbol) where
  seeds := system.axioms
  rules := system.rules
  fire := fun value rule => (rule.target, rule.value value)

theorem System.realizes (system : System Symbol) :
    system.routing.Realizes id (Derives system) := by
  apply Routing.Realizes.of_induction
  · intro a b rule hab
    exact ⟨rfl, max_le_max (Nat.le_refl _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hab) _)⟩
  · intro v rule
    change v ≤ max rule.floor (rule.factor * v + rule.fee)
    calc
      v = 1 * v := (Nat.one_mul v).symm
      _ ≤ rule.factor * v := Nat.mul_le_mul_right v rule.positive
      _ ≤ rule.factor * v + rule.fee := Nat.le_add_right _ _
      _ ≤ _ := le_max_right _ _
  · exact Derives.initial
  · exact Derives.applyRule
  · intro P seed step symbol value derivation
    induction derivation with
    | initial membership => exact seed membership
    | applyRule _ membership ih => exact step ih membership

section Finite
variable {Symbol : Type} [Fintype Symbol] [DecidableEq Symbol]

def System.minimum (system : System Symbol) (store : Routing.Store Symbol Nat) :
    Symbol → Option Nat :=
  system.routing.output id store (.heap _)

theorem System.minimum_correct (system : System Symbol) (store : Routing.Store Symbol Nat) :
    Optimum (Derives system) Nat.le (system.minimum store) :=
  (system.realizes.heap store).1

theorem System.heap_bound (system : System Symbol) (store : Routing.Store Symbol Nat) :
    system.routing.Measured store (system.routing.run id store (.heap _)) :=
  (system.realizes.heap store).2

end Finite

def exampleSystem : System (Fin 4) where
  axioms := [(0, 9), (0, 2), (1, 8)]
  rules
    | 0 => [⟨1, 6, 2, 1, by decide⟩, ⟨2, 0, 3, 2, by decide⟩]
    | 1 => [⟨0, 0, 1, 1, by decide⟩, ⟨2, 0, 1, 1, by decide⟩]
    | _ => []

def exampleOutput : List (Option Nat) :=
  [0, 1, 2, 3].map (exampleSystem.minimum (Dictionary.treeMap compare))

#guard exampleOutput == [some 2, some 6, some 7, none]

end Derivation
