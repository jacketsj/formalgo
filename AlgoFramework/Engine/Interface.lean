import Engine.Client
import Engine.PricedService
import Engine.ChargedService

/-! A client sees a protocol, its admissible calls and its prices.
An implementation can maintain private credit and choose its own constant.
The same interface applies after replacing the state representation. -/
namespace Engine

/-- P is the configuration supplied once when opening the component.
The default is constant setup and constant amortized price for every call.
An extra unit per call is always included in the accounting. -/
structure Interface (P I O M : Type) where
  spec : P → Protocol I O M
  legal : P → M → I → Prop := fun _ _ _ => True
  build : P → Nat := fun _ => 0
  fee : P → M → I → Nat := fun _ _ _ => 0

namespace Interface
variable {P I O M S : Type} {a : Interface P I O M} {d : Component P I O}

/-- The implementation constant is independent of the configuration,
the sequence of requests and the path actually taken. -/
def Accepts (a : Interface P I O M) (d : Component P I O) : Prop :=
  ∃ k : Nat, d.ProvidesOn a.spec a.legal (fun p => k * (a.build p + 1))
    (fun p m i => k * (a.fee p m i + 1))

/-- Use an existing service proof. Setup and request estimates need
only dominate its costs within a common constant. -/
theorem accepts {b : P → Nat} {f : P → M → I → Nat}
    (h : d.ProvidesOn a.spec a.legal b f) (k : Nat)
    (init : ∀ p, b p ≤ k * (a.build p + 1))
    (pay : ∀ p m i, a.legal p m i → f p m i ≤ k * (a.fee p m i + 1)) :
    a.Accepts d := by
  refine ⟨k, fun p => ?_⟩
  obtain ⟨rep, credit, s, j, op, run, rel, paid⟩ := h p
  refine ⟨rep, credit, s, j, ?_, run, rel, paid.trans (init p)⟩
  intro i t m ht legal
  obtain ⟨u, o, c, n, step, ok, hu, hc⟩ := op i t m ht legal
  exact ⟨u, o, c, n, step, ok, hu, hc.trans (Nat.add_le_add_right (pay p m i legal) _)⟩

/-- A plain update needs just an ordinary per-configuration refinement. -/
theorem simple {init : P → S} {update : S × I → S × O}
    (h : ∀ p, (Protocol.action (init p) update).Refines (a.spec p)) :
    a.Accepts (.simple init update) := by
  refine accepts (b := fun _ => 1) (f := fun _ _ _ => 1) ?_ 1 ?_ ?_
  · intro p
    obtain ⟨rep, hr, op⟩ := (h p).operation
    exact ⟨rep, fun _ _ => 0, init p, 1, op.on _, ⟨rfl, rfl⟩, hr, le_rfl⟩
  · intro p
    simp
  · intro p m i _
    simp

/-- Unrestricted requests at a constant amortized price. -/
def flat (spec : P → Protocol I O M) : Interface P I O M where
  spec := spec

/-- The interface of a stream whose replies depend on its entire history. -/
def history (answer : P → List I → O → Prop) : Interface P I O (List I) :=
  flat (fun p => Protocol.history (answer p))

/-- A history-dependent interface can be served by a single summary.
The history is mathematical and never passed to an update. -/
theorem summary {init : P → S} {update : S × I → S × O}
    {answer : P → List I → O → Prop} (view : P → List I → S)
    (empty : ∀ p, init p = view p [])
    (step : ∀ p xs i, let next := update (view p xs, i)
      next.1 = view p (i :: xs) ∧ answer p (i :: xs) next.2) :
    (history answer).Accepts (.simple init update) :=
  simple (fun p => Protocol.summarizes (view p) (empty p) (step p))

/-- A charged update can pay a state-dependent price with a private
amortization argument. The credit need not be known by the caller. -/
theorem amortized {start : P → Charged S} {step : S → I → Charged (S × O)}
    (rep : P → S → M → Prop) (credit : P → S → M → Nat)
    (init : ∀ p, rep p (start p).value (a.spec p).initial ∧
      (start p).cost + credit p (start p).value (a.spec p).initial ≤ a.build p)
    (move : ∀ p s m i, rep p s m → a.legal p m i → let next := step s i
      ∃ n, (a.spec p).step i m next.value.2 n ∧ rep p next.value.1 n ∧
        next.cost + credit p next.value.1 n ≤ a.fee p m i + credit p s m) :
    a.Accepts (service start step) := by
  refine ⟨1, fun p => ?_⟩
  simp only [Nat.one_mul]
  refine ⟨rep p, credit p, (start p).value, (start p).cost + 1, ?_, ⟨rfl, rfl⟩,
    (init p).1, ?_⟩
  · apply Kernel.ServesOn.of_call
    exact fun i s m => move p s m i
  · have := (init p).2
    omega

end Interface
end Engine
