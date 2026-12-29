import Engine.RecursiveRule

/-! Use a result guarantee and a public upper bound at each call.
The continuation refers to an arbitrary valid answer. It need not name
the evaluation, the actual charge, or the data representation. -/

namespace Engine
variable {A B C : Type}

namespace Charged

/-- A result with a budget. The optional last argument records charges
already incurred by the caller. Starting a separate proof resets it to zero. -/
def Within (p : Charged A) (post : A → Prop) (budget : Nat) (spent : Nat := 0) : Prop :=
  post p.value ∧ spent + p.cost ≤ budget

variable {p : Charged A} {f : A → Charged B} {P R : A → Prop} {Q : B → Prop}
    {budget spent fee : Nat}

theorem Within.of_ensures (h : p.Ensures (fun y k => P y ∧ k ≤ fee)) :
    p.Within P fee :=
  ⟨h.1, by rw [Nat.zero_add]; exact h.2⟩

theorem Within.ensures (h : p.Within P fee) : p.Ensures (fun y k => P y ∧ k ≤ fee) :=
  ⟨h.1, by simpa only [Nat.zero_add] using h.2⟩

theorem Within.of_exact (h : p.Ensures (fun y k => P y ∧ k = fee)) :
    p.Within P fee :=
  of_ensures (h.weaken fun _ _ u => ⟨u.1, u.2.le⟩)

/-- Use the operation's answer in the next call. Only its public fee
is added to the current charge, even when its implementation changes. -/
theorem Within.bind (h : p.Within P fee)
    (next : ∀ y, P y → (f y).Within Q budget (spent + fee)) :
    (p >>= f).Within Q budget spent := by
  have hw := next _ h.1
  have hc : p.cost ≤ fee := h.ensures.2
  refine ⟨hw.1, ?_⟩
  rw [bind_cost, ← Nat.add_assoc]
  exact (Nat.add_le_add_right (Nat.add_le_add_left hc _) _).trans hw.2

/-- A tail call ends the calculation with a mathematical implication
and one inequality on the accumulated charges. -/
theorem Within.finish (h : p.Within P fee)
    (result : ∀ y, P y → R y) (cost : spent + fee ≤ budget) :
    p.Within R budget spent :=
  ⟨result _ h.1, (Nat.add_le_add_left h.ensures.2 _).trans cost⟩

theorem Within.map (h : p.Within P fee) {g : A → B}
    (result : ∀ y, P y → Q (g y)) (cost : spent + fee ≤ budget) :
    (g <$> p).Within Q budget spent :=
  ⟨result _ h.1, (Nat.add_le_add_left h.ensures.2 _).trans cost⟩

theorem within_pure {a : A} :
    (pure a : Charged A).Within P budget spent ↔ P a ∧ spent ≤ budget := Iff.rfl

theorem within_pay {a : A} :
    (pay fee a).Within P budget spent ↔ P a ∧ spent + fee ≤ budget := Iff.rfl

end Charged

namespace Recursive

variable {q : Recursive A B} {pre : A → Prop} {post : A → B → Prop}

theorem Correct.within [Inhabited B] (h : q.Correct pre post) {x : A} (hx : pre x) :
    (q.call x).Within (post x) (q.rank x) :=
  Charged.Within.of_exact (h.call hx)

variable {r : Recursive (A × B) C} [Inhabited C] {valid : A → B → Prop}
    {answer : A → B → C → Prop}

theorem Correct₂.within (h : r.Correct₂ valid answer) {a : A} {b : B} (hx : valid a b) :
    (r.call (a, b)).Within (answer a b) (r.rank (a, b)) :=
  Charged.Within.of_exact (h.call hx)

end Recursive

namespace PricedSimulation
variable {S M I O : Type} {start : S} {op : I → S → Charged (S × O)}
    {init : M} {update : M × I → M × O} {rel : S → M → Prop}
    {size : S → Nat} {step : Nat}

/-- A reusable operation proof gives simulation on every request stream. -/
theorem within (initial : rel start init) (growth : Growth rel update size step)
    (move : ∀ i s m, rel s m → (op i s).Within
      (fun y => rel y.1 (update (m, i)).1 ∧ y.2 = (update (m, i)).2) (size s)) :
    PricedSimulation start op (Protocol.action init update) rel size step := by
  refine action initial growth ?_
  intro i s m hs
  have h := (move i s m hs).ensures
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- For a state-only operation the answer carries no additional information. -/
theorem withinTransition [Subsingleton O]
    (initial : rel start init) (growth : Growth rel update size step)
    (move : ∀ i s m, rel s m → (op i s).Within
      (fun y => rel y.1 (update (m, i)).1) (size s)) :
    PricedSimulation start op (Protocol.action init update) rel size step :=
  transition initial growth fun i s m hs => (move i s m hs).ensures

end PricedSimulation
end Engine
