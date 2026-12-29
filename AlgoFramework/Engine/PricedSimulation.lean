import Engine.Procedure

/-! Local contracts for priced procedures. An operation can change its
representation, return a reply and spend a state-dependent amount. Its
proof need only describe one request on related states. -/
namespace Engine
namespace Charged
variable {A B : Type} {p : Charged A} {f : A → Charged B}
    {P : A → Nat → Prop} {Q : B → Nat → Prop}

/-- A joint postcondition on an answer and the work used for it.
The bound may depend on the actual answer. -/
def Ensures (p : Charged A) (post : A → Nat → Prop) : Prop := post p.value p.cost

theorem Ensures.weaken {R : A → Nat → Prop} (h : p.Ensures P)
    (imp : ∀ a k, P a k → R a k) : p.Ensures R := imp _ _ h

theorem Ensures.bind (h : p.Ensures P)
    (next : ∀ a k, P a k → (f a).Ensures (fun b j => Q b (k + j))) :
    (p >>= f).Ensures Q := next _ _ h

theorem Ensures.map (g : A → B) (h : p.Ensures P)
    (imp : ∀ a k, P a k → Q (g a) k) : (g <$> p).Ensures Q := imp _ _ h

@[simp] theorem ensures_pure (a : A) : (pure a : Charged A).Ensures P ↔ P a 0 := Iff.rfl

@[simp] theorem ensures_pay (k : Nat) (a : A) : (pay k a).Ensures P ↔ P a k := Iff.rfl

end Charged

variable {S I O M : Type}

/-- One local simulation with a budget. The relation is arbitrary, so
several different internal states can model the same object and vice
versa. The size controls one request and grows by at most a constant.
The exported time is the sum of actual charges, not the size bound. -/
structure PricedSimulation (start : S) (op : I → S → Charged (S × O))
    (spec : Protocol I O M) (rel : S → M → Prop)
    (size : S → Nat) (growth : Nat) : Prop where
  initial : rel start spec.initial
  move : ∀ i s m, rel s m → (op i s).Ensures fun out k =>
    (∃ n, spec.step i m out.2 n ∧ rel out.1 n) ∧ k ≤ size s ∧ size out.1 ≤ size s + growth

namespace PricedSimulation

variable {start : S} {op : I → S → Charged (S × O)} {spec : Protocol I O M}
    {rel : S → M → Prop} {size : S → Nat} {growth : Nat}
    (h : PricedSimulation start op spec rel size growth)

/-- A function interpreting the state turns a relational simulation into
one check on the actual output of an operation. -/
theorem ofView (view : S → M) (init : view start = spec.initial)
    (step : ∀ i s, (op i s).Ensures fun out k =>
      spec.step i (view s) out.2 (view out.1) ∧ k ≤ size s ∧ size out.1 ≤ size s + growth) :
    PricedSimulation start op spec (fun s m => view s = m) size growth := by
  refine ⟨init, ?_⟩
  rintro i s _ rfl
  obtain ⟨hs, hk, ht⟩ := step i s
  exact ⟨⟨_, hs, rfl⟩, hk, ht⟩

include h in
/-- Every implementation has the prescribed interface. -/
theorem refines :
    (Protocol.action start (fun x => (op x.2 x.1).value)).Refines spec := by
  apply Protocol.represents rel h.initial
  exact fun s m i hr => (h.move i s m hr).1

/-- Keep the precise sum of all procedure charges visible. -/
def work (_h : PricedSimulation start op spec rel size growth) : List I → Nat :=
  perform.work start op

theorem work_eq : h.work = perform.work start op := rfl

theorem controlled : PolynomialIn List.length h.work := by
  refine perform.controlled size growth (fun s => ∃ m, rel s m) ⟨_, h.initial⟩ ?_
  rintro i s ⟨m, hm⟩
  obtain ⟨⟨n, _, hn⟩, paid, small⟩ := h.move i s m hm
  exact ⟨⟨n, hn⟩, paid, small⟩

instance : PolynomialIn List.length h.work := h.controlled

theorem runs : (perform start op).RunsIn spec.accepts h.work :=
  respond.refines h.refines

end PricedSimulation
end Engine
