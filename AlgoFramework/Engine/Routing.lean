import Engine.Events

namespace Engine

/-- A routing system supplies initial facts, the rules available at each key,
and the fact produced by applying a rule to a value. -/
structure Routing (K V E : Type) where
  seeds : List (K × V)
  rules : K → List E
  fire : V → E → K × V

namespace Routing

variable {K V E : Type} (r : Routing K V E)

def events : Events K (K × V) where
  slot := Prod.fst
  seeds := r.seeds
  issue := fun a => (r.rules a.1).map (r.fire a.2)

/-- Improving a value preserves each rule's destination and improves its output. -/
def Monotone (score : V → Nat) : Prop :=
  ∀ a b e, score a ≤ score b →
    (r.fire a e).1 = (r.fire b e).1 ∧ score (r.fire a e).2 ≤ score (r.fire b e).2

def Inflationary (score : V → Nat) : Prop :=
  ∀ v e, score v ≤ score (r.fire v e).2

theorem compatible (score : V → Nat) (h : r.Monotone score) :
    r.events.Compatible (fun x => score x.2) := by
  intro a b same better y hy
  change a.1 = b.1 at same
  change y ∈ (r.rules b.1).map (r.fire b.2) at hy
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
  refine ⟨r.fire a.2 e, ?_, h a.2 b.2 e better⟩
  exact List.mem_map.mpr ⟨e, same ▸ he, rfl⟩

theorem ordered (score : V → Nat) (h : r.Inflationary score) :
    r.events.Ordered (fun x => score x.2) := by
  intro a y hy
  change y ∈ (r.rules a.1).map (r.fire a.2) at hy
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hy
  exact h a.2 e

theorem fanout (a : K × V) :
    (r.events.issue a).length ≤ (r.rules (r.events.slot a)).length := by
  simp [events]

/-- A source-level relation describes precisely the generated facts if it
contains all seeds, is closed under firing rules, and admits induction over
those seeds and rules. -/
theorem generated_iff (R : K → V → Prop)
    (seed : ∀ {k v}, (k, v) ∈ r.seeds → R k v)
    (step : ∀ {k v e}, R k v → e ∈ r.rules k →
      R (r.fire v e).1 (r.fire v e).2)
    (induct : ∀ (P : K → V → Prop),
      (∀ {k v}, (k, v) ∈ r.seeds → P k v) →
      (∀ {k v e}, P k v → e ∈ r.rules k → P (r.fire v e).1 (r.fire v e).2) →
      ∀ {k v}, R k v → P k v)
    {k : K} {v : V} : r.events.Generated (k, v) ↔ R k v := by
  constructor
  · have sound {a : K × V} (generated : r.events.Generated a) : R a.1 a.2 := by
      induction generated with
      | seed hs => exact seed hs
      | next _ hm ih =>
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
        exact step ih he
    exact sound
  · apply induct (fun k v => r.events.Generated (k, v))
    · exact fun hs => .seed hs
    · intro k v e hp he
      exact .next hp (List.mem_map.mpr ⟨e, he, rfl⟩)

end Routing
end Engine
