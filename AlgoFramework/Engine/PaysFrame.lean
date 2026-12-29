import Engine.Pays

/-! Credit assertions combine additively on independent components.
Framing a component preserves its logical assertion and credit through
the concrete operation on the other component. -/

namespace Engine.Kernel
variable {X A B C D : Type}

/-- Two assertions on a pair share a logical context and split the
available credit into separate amounts. -/
def Sep (P : X → A → Nat → Prop) (Q : X → B → Nat → Prop)
    (x : X) (v : A × B) (k : Nat) : Prop :=
  ∃ i j, P x v.1 i ∧ Q x v.2 j ∧ k = i + j

namespace Pays
variable {p : Kernel A B} {P : X → A → Nat → Prop} {Q : X → B → Nat → Prop}
  {cost time : X → Nat}

/-- A call on the first component preserves the framed second component
and its credit. -/
theorem first (h : p.Pays P Q cost) (frame : X → C → Nat → Prop) :
    (p.first C).Pays (Sep P frame) (Sep Q frame) cost := by
  obtain ⟨K, hk⟩ := h
  refine ⟨K, ?_⟩
  rintro x ⟨a, c⟩ k ⟨i, j, ha, hf, rfl⟩
  obtain ⟨b, work, l, hp, hb, hw⟩ := hk x a i ha
  exact ⟨(b, c), work, l + j, ⟨hp, rfl⟩, ⟨l, j, hb, hf, rfl⟩, by omega⟩

/-- A call on the second component preserves the framed first component
and its credit. -/
theorem second (h : p.Pays P Q cost) (frame : X → C → Nat → Prop) :
    (p.second C).Pays (Sep frame P) (Sep frame Q) cost := by
  obtain ⟨K, hk⟩ := h
  refine ⟨K, ?_⟩
  rintro x ⟨c, a⟩ k ⟨i, j, hf, ha, rfl⟩
  obtain ⟨b, work, l, hp, hb, hw⟩ := hk x a j ha
  exact ⟨(c, b), work, i + l, ⟨hp, rfl⟩, ⟨i, l, hf, hb, rfl⟩, by omega⟩

/-- Compose independent operations on the two components of a pair.
Each operation may use only the credit in its own assertion. -/
theorem both {q : Kernel C D} {R : X → C → Nat → Prop} {S : X → D → Nat → Prop}
    (h : p.Pays P Q cost) (next : q.Pays R S time) :
    ((p.first C).thenDo (q.second B)).Pays (Sep P R) (Sep Q S)
      (fun x => cost x + time x) :=
  (h.first R).thenDo (next.second Q)

/-- An action transfers the assertion at the same credit. Its constant
unit work is included by the additive unit of the asymptotic estimate. -/
theorem action (f : A → B) (post : ∀ x a i, P x a i → Q x (f a) i) :
    (Kernel.act f).Pays P Q (fun _ => 0) := by
  refine ⟨1, ?_⟩
  intro x a i ha
  exact ⟨f a, 1, i, ⟨rfl, rfl⟩, post x a i ha, by omega⟩

/-- A pure output transformation preserves the asymptotic cost when its
postcondition transfer preserves the credit. -/
theorem map {R : X → C → Nat → Prop} (h : p.Pays P Q cost) (f : B → C)
    (post : ∀ x b i, Q x b i → R x (f b) i) :
    (p.map f).Pays P R cost := by
  simpa only [Kernel.map, Nat.add_zero] using h.thenDo (action f post)

/-- A pure input preparation likewise preserves the asymptotic cost. -/
theorem prepare {U : X → C → Nat → Prop} (h : p.Pays P Q cost) (f : C → A)
    (pre : ∀ x a i, U x a i → P x (f a) i) :
    (p.prepare f).Pays U Q cost := by
  simpa only [Kernel.prepare, Nat.zero_add] using (action f pre).thenDo h

end Pays
end Engine.Kernel
