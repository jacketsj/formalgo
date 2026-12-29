import Engine.Kernel

/-! An unordered collection with a constrained choice of the next element.
The logical contents and the work bound are visible to clients. Elements,
their order within a tie, and the private representation are unrestricted. -/

namespace Engine

structure Pool (A : Type) where
  State : Type
  empty : State
  more : State → Prop
  push : Kernel (State × A) State
  pop : Kernel State (State × A)

namespace Pool
variable {A : Type}

/-- A valid store represents a bag, displayed as a list. For a removal
the implementation may select any preferred member of that bag. A price
at a capacity bounds both operations on all smaller populations. -/
structure Implements (p : Pool A) (preferred : A → A → Prop) (price : Nat → Nat) where
  rep : p.State → List A → Prop
  seed : rep p.empty []
  ready : ∀ s xs, rep s xs → (p.more s ↔ xs ≠ [])
  add : ∀ s xs a n, rep s xs → xs.length ≤ n →
    p.push.Meets (s,a) (fun t => rep t (a :: xs)) (price n)
  take : ∀ s xs n, rep s xs → xs.length ≤ n → xs ≠ [] →
    p.pop.Meets s (fun z => ∃ rest, xs.Perm (z.2 :: rest) ∧
      (∀ y ∈ rest, preferred z.2 y) ∧ rep z.1 rest) (price n)

/-- The implementation constant is local to a supplier. -/
def Supports (p : Pool A) (preferred : A → A → Prop) (rate : Nat → Nat) : Prop :=
  ∃ c : Nat, Nonempty (p.Implements preferred (fun n => c * (rate n + 1)))

def byKey (key : A → Nat) (x y : A) := key x ≤ key y

end Pool
end Engine
