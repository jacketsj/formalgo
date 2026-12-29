import Engine.ClientAdapter
import Engine.InterfaceRefinement
import Engine.PricedSimulation

/-! Use the same local simulation to answer adaptive requests. A client sees
only its chosen interface. Installing the proof changes the dependency of
the client without changing its statement, including its time bound. -/

namespace Engine

variable {P S I O M N : Type}

/-- Advertise a configuration-independent protocol at a public price per call. -/
def Protocol.offer (spec : Protocol I O M) (P : Type)
    (fee : M → I → Nat := fun _ _ => 0) : Interface P I O M where
  spec := fun _ => spec
  fee := fun _ => fee

/-- Changing an interface changes no code. -/
def Interface.Refines.adapter {a : Interface P I O M} {b : Interface P I O N}
    (h : a.Refines b) : Client.Adapter b.Accepts a.Accepts :=
  ⟨id, h⟩

/-- Open a device once. Its private state stays with the component across calls. -/
def Device.asComponent (P : Type) (d : Device I O) : Component P I O :=
  ⟨d.State, .act (fun _ => d.start), d.call⟩

/-- Each device supplies the interface with its own exact mathematical
states and prices. The device itself can use a different representation. -/
def Device.adapter (P : Type) (start : S) (step : I → S → S × O)
    (price : I → S → Nat) :
    Client.Adapter ((Protocol.action start (fun x => step x.2 x.1)).offer P
      (fun s i => price i s)).Accepts (Implements start step price) := by
  refine ⟨asComponent P, ?_⟩
  rintro d ⟨c, rep, first, calls⟩
  refine ⟨c + 1, fun _ => ⟨rep, fun _ _ => 0, d.start, 1, ?_,
    ⟨rfl, rfl⟩, first, by simp [Protocol.offer]⟩⟩
  intro i x s hx _
  obtain ⟨⟨y, o⟩, j, run, ⟨hy, ho⟩, hj⟩ := calls i x s hx
  refine ⟨y, o, j, (step i s).1, run, ?_, hy, ?_⟩
  · change o = (step i s).2 at ho
    exact Prod.ext rfl ho
  · exact hj.trans (Nat.mul_le_mul_right _ (Nat.le_succ c))

/-- Use charged procedures as an implementation of an arbitrary interface.
For an adaptive client one local step pays the public price. Neither a
whole-stream bound nor a bound on state growth is required. -/
def Interface.procedure {a : Interface P I O M}
    (start : S) (op : I → S → Charged (S × O))
    (rel : P → S → M → Prop) (credit : P → S → M → Nat)
    (init : ∀ p, let m := (a.spec p).initial
      rel p start m ∧ credit p start m ≤ a.build p)
    (move : ∀ p s m i, rel p s m → a.legal p m i →
      (op i s).Ensures fun y k => ∃ n, (a.spec p).step i m y.2 n ∧
        rel p y.1 n ∧ k + credit p y.1 n ≤ a.fee p m i + credit p s m) :
    Client.Adapter a.Accepts
      (Device.Implements start (fun i s => (op i s).value) (fun i s => (op i s).cost)) := by
  let raw := Device.adapter P start (fun i s => (op i s).value) (fun i s => (op i s).cost)
  refine Client.Adapter.trans (Interface.Refines.adapter ?_) raw
  refine Interface.amortizes rel credit 1 ?_ (fun _ _ _ _ _ _ => trivial) ?_
  · intro p
    obtain ⟨hr, hc⟩ := init p
    refine ⟨hr, ?_⟩
    simp only [Protocol.offer, Protocol.action, Nat.one_mul]
    omega
  · intro p s m i o t hr legal step
    change (t, o) = (op i s).value at step
    obtain ⟨n, hs, hn, paid⟩ := move p s m i hr legal
    rw [← step] at hs hn paid
    refine ⟨n, hs, hn, ?_⟩
    simp only [Protocol.offer, Nat.one_mul]
    dsimp only at paid
    omega

namespace PricedSimulation

variable {start : S} {op : I → S → Charged (S × O)}
    {spec : Protocol I O M} {rel : S → M → Prop} {size : S → Nat}
    {growth : Nat} {fee : M → I → Nat}

/-- Hide the representation and amortize the charges of a recursive
procedure. Private credit need only be defined on the source state. -/
def amortized (h : PricedSimulation start op spec rel size growth)
    (credit : S → Nat) (initial : credit start = 0)
    (pay : ∀ i s m, rel s m → (op i s).cost + credit (op i s).value.1 ≤
      fee m i + credit s) :
    Client.Adapter (spec.offer P fee).Accepts
      (Device.Implements start (fun i s => (op i s).value) (fun i s => (op i s).cost)) := by
  refine Interface.procedure start op (fun _ => rel) (fun _ s _ => credit s)
    (fun _ => ⟨h.initial, by simp [initial]⟩) ?_
  intro _ s m i hr _
  obtain ⟨n, hs, hn⟩ := (h.move i s m hr).1
  exact ⟨n, hs, hn, pay i s m hr⟩

/-- Supply a procedure directly when the public price covers every call. -/
def adapt (h : PricedSimulation start op spec rel size growth)
    (pay : ∀ i s m, rel s m → (op i s).cost ≤ fee m i) :
    Client.Adapter (spec.offer P fee).Accepts
      (Device.Implements start (fun i s => (op i s).value) (fun i s => (op i s).cost)) :=
  h.amortized (fun _ => 0) rfl pay

end PricedSimulation
end Engine
