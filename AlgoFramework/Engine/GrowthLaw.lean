import Engine.OperationLaw

/-! From a precise local price to the uniform size bound needed by
a stream. The charged work remains the original sum of local prices. -/
namespace Engine.Growth

variable {S M I O : Type} {rel : S → M → Prop} {update : M × I → M × O}
    {measure size : S → Nat} {step inc : Nat}

/-- Expose the measure applied to an actual state. Named bounds can
then be used in simplification and arithmetic like anonymous functions. -/
@[simp] theorem iff_steps :
    Growth rel update measure step ↔
      ∀ i s m t, rel s m → rel t (update (m, i)).1 → measure t ≤ measure s + step :=
  Iff.rfl

/-- Replace a size bound using a pointwise equation, even when the
target measure is given by an opaque definition. -/
theorem reprice (h : Growth rel update measure step) (a b : Nat)
    (price : ∀ s, size s = a * measure s + b) (increase : a * step ≤ inc) :
    Growth rel update size inc := by
  intro i s m t hs ht
  rw [price, price]
  exact (h.affine a b i s m t hs ht).trans (Nat.add_le_add_left increase _)

/-- Use one proof of growth across all implementations of the same
logical change. The contract may give a sharper price for each request. -/
theorem transitions [Subsingleton O] {start : S} {op : I → S → Charged (S × O)}
    {init : M} {price : I → S → Nat}
    (h : Growth rel update measure step) (initial : rel start init)
    (localLaw : ∀ i s m, rel s m → (op i s).Ensures fun y k =>
      rel y.1 (update (m, i)).1 ∧ k ≤ price i s)
    (bound : ∀ i s, price i s ≤ measure s) :
    PricedSimulation start op (Protocol.action init update) rel measure step := by
  apply PricedSimulation.transition initial h
  intro i s m hs
  exact (localLaw i s m hs).weaken fun _ _ p => ⟨p.1, p.2.trans (bound i s)⟩

theorem actions {start : S} {op : I → S → Charged (S × O)}
    {init : M} {price : I → S → Nat}
    (h : Growth rel update measure step) (initial : rel start init)
    (localLaw : ∀ i s m, rel s m → (op i s).Ensures fun y k =>
      rel y.1 (update (m, i)).1 ∧ y.2 = (update (m, i)).2 ∧ k ≤ price i s)
    (bound : ∀ i s, price i s ≤ measure s) :
    PricedSimulation start op (Protocol.action init update) rel measure step := by
  apply PricedSimulation.action initial h
  intro i s m hs
  exact (localLaw i s m hs).weaken fun _ _ p =>
    ⟨p.1, p.2.1, p.2.2.trans (bound i s)⟩

end Engine.Growth
