import Engine.Routing
import Engine.Optimum

/-! Proof interface for implementations of an independently specified relation. -/
namespace Engine.Routing

variable {K V E : Type} (r : Routing K V E) (score : V → Nat) (R : K → V → Prop)

/-- Only mathematical laws appear here. Implementations of the event system
can be supplied later by a separate module. -/
structure Realizes : Prop where
  monotone : r.Monotone score
  inflationary : r.Inflationary score
  model : ∀ k v, r.events.Generated (k,v) ↔ R k v

variable {r score R}

theorem Realizes.of_induction (mono : r.Monotone score) (inc : r.Inflationary score)
    (seed : ∀ {k v}, (k,v) ∈ r.seeds → R k v)
    (step : ∀ {k v e}, R k v → e ∈ r.rules k → R (r.fire v e).1 (r.fire v e).2)
    (induct : ∀ (P : K → V → Prop),
      (∀ {k v}, (k, v) ∈ r.seeds → P k v) →
      (∀ {k v e}, P k v → e ∈ r.rules k → P (r.fire v e).1 (r.fire v e).2) →
      ∀ {k v}, R k v → P k v) : r.Realizes score R :=
  ⟨mono, inc, fun _ _ => r.generated_iff R seed step induct⟩

theorem Realizes.optimal (h : r.Realizes score R) {m : Events.View K (K × V)}
    (certificate : r.events.Closed (fun x => score x.2) m) :
    Optimum R (fun x y => score x ≤ score y) (fun k => (m k).map Prod.snd) :=
  (certificate.best (r.compatible score h.monotone)).optimum rfl h.model

end Engine.Routing
