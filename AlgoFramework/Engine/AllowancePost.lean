import Engine.Allowance

/-!
# Pricing continuations under a postcondition

For instance, an indexing algorithm's result can certify the sparsity
needed to bound a subsequent traversal. The continuation only has to
meet its charge on actually reachable results.
-/

namespace Engine.Method

variable {Q A B : Type} {R : Q → Type} {p : Method R A} {fee : Q → Nat}
  {P : A → Prop} {F : A → Nat → Prop} {n m : Nat}

-- Sketch: Thread both postconditions down the very same reply branch.
theorem Accounts.and_ensures (bill : p.Accounts fee F) (post : p.Ensures P) :
    p.Accounts fee (fun a t => F a t ∧ P a) := by
  induction p generalizing F with
  | done a => exact ⟨bill, post⟩
  | call q k ih =>
    exact fun x => ih x (F := fun a t => F a (fee q + t)) (bill x) (post x)

-- Sketch: Combine the prefix allowance with its postcondition before
-- instantiating the continuation bound at the returned result.
theorem Within.bind_ensures (bill : p.Within fee n) (post : p.Ensures P)
    {f : A → Method R B} (next : ∀ a, P a → (f a).Within fee m) :
    (p >>= f).Within fee (n + m) := by
  apply (accounts_bind _ _ _ _).mpr
  exact (Accounts.and_ensures bill post).weaken fun a _ h =>
    Accounts.weaken (next a h.2) fun _ _ hc => Nat.add_le_add h.1 hc

end Engine.Method
