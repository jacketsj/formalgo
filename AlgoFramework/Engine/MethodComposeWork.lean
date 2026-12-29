import Engine.MethodFoldWork

/-!
# Sequential composition of measured methods

Combine a measured result with a continuation at its numerical
value and retain both charges. Exact value projection commutes with
the composition, so modular pathwise work estimates can be chained
without changing the arithmetic request tree.
-/

namespace Engine.Method

open Engine

variable {Q A B : Type} {R : Q → Type}

/-- Execute the measured continuation at the observed result. -/
def bindWork (p : Method R (Charged A)) (f : A → Method R (Charged B)) :
    Method R (Charged B) := do
  let a ← p
  let b ← f a.value
  pure ⟨b.value, a.cost + b.cost⟩

/-- Value erasure commutes with measured sequential composition. -/
-- Sketch: Both sides perform the same two methods in sequence.
theorem bindWork_erase (p : Method R (Charged A)) (f : A → Method R (Charged B)) :
    Charged.value <$> bindWork p f =
      ((Charged.value <$> p) >>= fun a => Charged.value <$> f a) := by
  simp only [bindWork, ← bind_pure_comp, bind_assoc, pure_bind]

/-- Sequentially compose uniform work allowances. -/
-- Sketch: The two actual charges add at the returned result.
theorem bindWork_cost (p : Method R (Charged A)) (f : A → Method R (Charged B))
    (a b : ℕ) (hp : p.Ensures (fun z => z.cost ≤ a))
    (hf : ∀ x, (f x).Ensures (fun z => z.cost ≤ b)) :
    (bindWork p f).Ensures (fun z => z.cost ≤ a + b) := by
  simp only [bindWork, ensures_bind, ensures_pure]
  exact hp.weaken fun x hx => (hf x.value).weaken fun _ hy => Nat.add_le_add hx hy

/-- Use a conditional allowance on the measured continuation
from the actual first-stage postcondition. -/
-- Sketch: The first result provides both its fee and the data
-- invariant selecting the next allowance.
theorem bindWork_cost_of (p : Method R (Charged A)) (f : A → Method R (Charged B))
    (a b : ℕ) (P : A → Prop) (hp : p.Ensures (fun z => z.cost ≤ a ∧ P z.value))
    (hf : ∀ x, P x → (f x).Ensures (fun z => z.cost ≤ b)) :
    (bindWork p f).Ensures (fun z => z.cost ≤ a + b) := by
  simp only [bindWork, ensures_bind, ensures_pure]
  exact hp.weaken fun x hx => (hf x.value hx.2).weaken fun _ hy => Nat.add_le_add hx.1 hy

/-- Attach a fixed already computed charge to a measured method. -/
def addWork (c : ℕ) (p : Method R (Charged A)) : Method R (Charged A) :=
  (fun z => ⟨z.value, c + z.cost⟩) <$> p

/-- A charge affects neither numerical value nor requests. -/
theorem addWork_erase (c : ℕ) (p : Method R (Charged A)) :
    Charged.value <$> addWork c p = Charged.value <$> p := by
  rw [addWork, Functor.map_map]

/-- Increase the existing allowance by the fixed local charge. -/
theorem addWork_cost (c b : ℕ) (p : Method R (Charged A))
    (h : p.Ensures (fun z => z.cost ≤ b)) :
    (addWork c p).Ensures (fun z => z.cost ≤ c + b) := by
  rw [addWork, ensures_map]
  exact h.weaken fun _ hz => Nat.add_le_add_left hz _

end Engine.Method
