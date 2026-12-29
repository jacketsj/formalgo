import Engine.RecursiveContract

/-! Local reasoning for composite operations. Pass the promised result to
the next proof and add the charge exactly once. A bound on the size of a
representation is proved separately from the operation using it. -/

namespace Engine

variable {A B C I O S M : Type}

namespace Charged

variable {p : Charged A} {f : A → Charged B} {post : A → Prop}
    {goal : B → Nat → Prop} {cost : Nat}

/-- An exact price and a result contract can be used without expanding
the call in either the value or the cost of the enclosing computation. -/
theorem use (h : p.Ensures (fun y k => post y ∧ k = cost))
    (next : ∀ y, post y → (f y).Ensures fun z j => goal z (cost + j)) :
    (p >>= f).Ensures goal := by
  refine h.bind ?_
  rintro y _ ⟨hy, rfl⟩
  exact next y hy

/-- Split independent functional and numerical arguments for one call. -/
theorem Ensures.pair {price : Nat → Prop}
    (ok : post p.value) (pay : price p.cost) :
    p.Ensures (fun y k => post y ∧ price k) := ⟨ok, pay⟩

end Charged

/-- Give a call's postcondition to the continuation with no mention of
the evaluator. The caller only sees the subroutine's mathematical rank. -/
theorem Recursive.Correct.bind {q : Recursive A B} [Inhabited B]
    {valid : A → Prop} {post : A → B → Prop}
    (h : q.Correct valid post) {x : A} (hx : valid x) {f : B → Charged C}
    {goal : C → Nat → Prop}
    (next : ∀ y, post x y → (f y).Ensures fun z k => goal z (q.rank x + k)) :
    (q.call x >>= f).Ensures goal :=
  Charged.use (h.call hx) next

/-- A bound on how much a single *logical* update can increase a
measure. This property can be shared between implementations. -/
def Growth (rel : S → M → Prop) (update : M × I → M × O)
    (size : S → Nat) (step : Nat) : Prop :=
  ∀ i s m t, rel s m → rel t (update (m, i)).1 → size t ≤ size s + step

namespace Growth

variable {rel : S → M → Prop} {update : M × I → M × O}
    {size size' : S → Nat} {step step' : Nat}

theorem affine (h : Growth rel update size step) (a b : Nat) :
    Growth rel update (fun s => a * size s + b) (a * step) := by
  intro i s m t hs ht
  have le := Nat.mul_le_mul_left a (h i s m t hs ht)
  rw [Nat.mul_add] at le
  dsimp only
  omega

theorem add (h : Growth rel update size step) (g : Growth rel update size' step') :
    Growth rel update (fun s => size s + size' s) (step + step') := by
  intro i s m t hs ht
  have hs₁ := h i s m t hs ht
  have hs₂ := g i s m t hs ht
  dsimp only
  omega

theorem max (h : Growth rel update size step) (g : Growth rel update size' step') :
    Growth rel update (fun s => Max.max (size s) (size' s)) (Max.max step step') := by
  intro i s m t hs ht
  have hs₁ := h i s m t hs ht
  have hs₂ := g i s m t hs ht
  dsimp only
  omega

end Growth

/-- For a functional specification, the state and reply of each request
are fixed. Only the simulation and its charge remain to be proved. -/
theorem PricedSimulation.action {start : S} {op : I → S → Charged (S × O)}
    {init : M} {update : M × I → M × O} {rel : S → M → Prop}
    {size : S → Nat} {step : Nat} (initial : rel start init)
    (growth : Growth rel update size step)
    (move : ∀ i s m, rel s m → (op i s).Ensures fun y k =>
      rel y.1 (update (m, i)).1 ∧ y.2 = (update (m, i)).2 ∧ k ≤ size s) :
    PricedSimulation start op (Protocol.action init update) rel size step := by
  refine ⟨initial, ?_⟩
  intro i s m hs
  obtain ⟨ht, reply, price⟩ := move i s m hs
  exact ⟨⟨_, Prod.ext rfl reply, ht⟩, price, growth i s m _ hs ht⟩

/-- A transition-only service still has a full state simulation. When
all replies coincide, omit the vacuous reply equality in the local proof. -/
theorem PricedSimulation.transition [Subsingleton O]
    {start : S} {op : I → S → Charged (S × O)}
    {init : M} {update : M × I → M × O} {rel : S → M → Prop}
    {size : S → Nat} {step : Nat} (initial : rel start init)
    (growth : Growth rel update size step)
    (move : ∀ i s m, rel s m → (op i s).Ensures fun y k =>
      rel y.1 (update (m, i)).1 ∧ k ≤ size s) :
    PricedSimulation start op (Protocol.action init update) rel size step := by
  refine PricedSimulation.action initial growth ?_
  intro i s m hs
  exact (move i s m hs).weaken (fun _ _ h => ⟨h.1, Subsingleton.elim _ _, h.2⟩)

end Engine
