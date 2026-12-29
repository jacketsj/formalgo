import Engine.Interaction

/-! A component owns its representation. Clients use one public protocol
and two prices, one for construction and one per request. The setup
parameter may determine capacity, the initial logical state and both prices. -/
namespace Engine

structure Component (P I O : Type) where
  State : Type
  setup : Kernel P State
  call : Kernel (State × I) (State × O)

namespace Component
variable {A B C I J M N O P Q S : Type}

/-- The private potential is paid for once during setup. The witness may
depend on the construction input even if the logical model does not. -/
def Provides (d : Component P I O) (spec : P → Protocol I O M)
    (build : P → Nat) (fee : P → I → Nat) : Prop :=
  ∀ x, ∃ rep credit s k, d.call.Serves (spec x) rep credit (fee x) ∧
    d.setup.run x s k ∧ rep s (spec x).initial ∧ k + credit s ≤ build x

/-- A component with a single-action constructor and transition. -/
def simple (init : P → S) (update : S × I → S × O) : Component P I O :=
  ⟨S, .act init, .act update⟩

/-- Use exactly the state and operation of a functional protocol. -/
def function (init : P → S) (update : I → S → O × S) : Component P I O :=
  simple init (fun x => (update x.2 x.1).swap)

theorem function_ok (init : P → S) (update : I → S → O × S) :
    (function init update).Provides (fun x => Protocol.function (init x) update)
      (fun _ => 1) (fun _ _ => 1) := by
  intro x
  refine ⟨Eq, fun _ => 0, init x, 1, ?_, ⟨rfl, rfl⟩, rfl, le_rfl⟩
  apply Kernel.Serves.of_function (fun z => (update z.2 z.1).swap)
  rintro i s _ rfl
  exact ⟨rfl, rfl⟩

/-- A history summary only needs the initial value and its one-step law.
The unbounded history is kept entirely in the specification. -/
theorem summarize (init : P → S) (update : S × I → S × O)
    (summary : P → List I → S) {answer : P → List I → O → Prop}
    (initial : ∀ x, init x = summary x [])
    (step : ∀ x xs i, let next := update (summary x xs, i)
      next.1 = summary x (i :: xs) ∧ answer x (i :: xs) next.2) :
    (simple init update).Provides (fun x => .history (answer x)) (fun _ => 1)
      (fun _ _ => 1) := by
  intro x
  refine ⟨fun s xs => s = summary x xs, fun _ => 0, init x, 1, ?_,
    ⟨rfl,rfl⟩, initial x, le_rfl⟩
  apply Kernel.Serves.of_action update
  rintro i s xs rfl
  exact ⟨i :: xs, ⟨(step x xs i).2, rfl⟩, (step x xs i).1⟩

/-- Initialize independently, then let each reply of the left component
become the request of the right one. -/
def pipe (d : Component P I J) (e : Component Q J O) : Component (P × Q) I O where
  State := d.State × e.State
  setup := (d.setup.first Q).thenDo (e.setup.second d.State)
  call := d.call.pipe e.call

/-- Use the entire reply stream as the public result. -/
def batch (d : Component P I O) : Kernel (List I × P) (List O) :=
  ((d.setup.second (List I)).thenDo d.call.batch).map Prod.fst

/-- Allow the next request to depend on any earlier reply via client state. -/
def interact (d : Component P I O) (g : C → Prop) (ask : C → I)
    (respond : C → O → C) (result : C → B) : Kernel (P × C) B :=
  ((d.setup.first C).thenDo (d.call.interact g ask respond)).map (fun x => result x.2)

namespace Provides

variable {d : Component P I O} {spec : P → Protocol I O M} {build : P → Nat}
    {fee : P → I → Nat} {c : P → Nat}

/-- Change the logical model, including all invisible state, once per
operation. Every client of the new protocol can now use the old component. -/
theorem refine {target : P → Protocol I O N} (h : d.Provides spec build fee)
    (order : ∀ x, (spec x).Refines (target x)) : d.Provides target build fee := by
  intro x
  obtain ⟨rep, credit, s, k, call, setup, initial, paid⟩ := h x
  obtain ⟨view, first, move⟩ := order x
  refine ⟨fun t n => ∃ m, rep t m ∧ view m n, credit, s, k, ?_, setup,
    ⟨_,initial,first⟩, paid⟩
  rintro i t n ⟨m, ht, hn⟩
  obtain ⟨u, o, j, m', run, step, related, cost⟩ := call i t m ht
  obtain ⟨n', step', view'⟩ := move _ _ _ _ _ hn step
  exact ⟨u, o, j, n', run, step', ⟨m',related,view'⟩, cost⟩

theorem pipe {d : Component P I J} {e : Component Q J O}
    {left : P → Protocol I J M} {right : Q → Protocol J O N}
    {cost : Q → Nat} {price : Q → Nat}
    (h : d.Provides left build fee) (j : e.Provides right cost (fun x _ => price x)) :
    (d.pipe e).Provides (fun x => (left x.1).pipe (right x.2))
      (fun x => build x.1 + cost x.2) (fun x i => fee x.1 i + price x.2 + 3) := by
  rintro ⟨x,y⟩
  obtain ⟨r, a, s, k, hp, hs, hr, hk⟩ := h x
  obtain ⟨t, b, u, l, hq, hu, ht, hl⟩ := j y
  exact ⟨_, _, (s,u), k+l, hp.pipe hq,
    ⟨(s,y), k, l, ⟨hs,rfl⟩, ⟨hu,rfl⟩, rfl⟩, ⟨hr,ht⟩,
    show k + l + (a s + b u) ≤ build x + cost y by omega⟩

/-- The caller sees the setup price and the sum of the per-request
prices. The state, credit and representation have all disappeared. -/
theorem batch (h : d.Provides spec build fee) :
    d.batch.Solves (fun x y => (spec x.2).accepts x.1 y)
      (fun x => build x.2 + (x.1.map (fun i => 1 + fee x.2 i)).sum + 2) := by
  rintro ⟨xs,x⟩
  obtain ⟨rep, credit, s, k, call, setup, initial, paid⟩ := h x
  obtain ⟨z, j, run, post, cost⟩ := call.accepts initial xs
  change j ≤ (xs.map (fun i => 1 + fee x i)).sum + credit s + 1 at cost
  exact ⟨z.1, k+j+1, ⟨z, k+j, 1, ⟨(xs,s), k, j, ⟨setup,rfl⟩, run, rfl⟩,
    ⟨rfl,rfl⟩, rfl⟩, post, show k+j+1 ≤ build x + _ + 2 by dsimp; omega⟩

theorem uniform (h : d.Provides spec build (fun x _ => c x)) :
    d.batch.Solves (fun x y => (spec x.2).accepts x.1 y)
      (fun x => build x.2 + (1 + c x.2) * x.1.length + 2) := by
  apply h.batch.bound
  rintro ⟨xs,x⟩
  simp only
  have eq := Kernel.batchBudget_constant (c x) (fun _ : Unit => 0) xs ()
  simp only [Kernel.batchBudget, Nat.add_zero, Nat.add_right_cancel_iff] at eq
  exact le_of_eq (by rw [eq])

/-- Substitute a component into a caller that only knows its protocol.
Neither the client invariant nor the accounting can see the representation. -/
theorem interact (h : d.Provides spec build fee)
    (g : C → Prop) (ask : C → I) (respond : C → O → C) (result : C → B)
    (inv : P → C → C → M → Prop) (potential : P → C → C → M → Nat)
    (initial : ∀ x a, inv x a a (spec x).initial)
    (advance : ∀ x a z m o n, inv x a z m → g z → (spec x).step (ask z) m o n →
      inv x a (respond z o) n ∧
      fee x (ask z) + 3 + potential x a (respond z o) n ≤ potential x a z m)
    {goal : P × C → B → Prop}
    (finish : ∀ x a z m, inv x a z m → ¬ g z → goal (x, a) (result z)) :
    (d.interact g ask respond result).Solves goal
      (fun x => build x.1 + potential x.1 x.2 x.2 (spec x.1).initial + 2) := by
  rintro ⟨x,a⟩
  obtain ⟨rep, credit, s, k, call, setup, related, paid⟩ := h x
  obtain ⟨z, j, run, ⟨hg, m, _, hi⟩, time⟩ :=
    call.interact g ask respond (inv x a) (potential x a) (advance x a) related (initial x a)
  refine ⟨result z.2, k+j+1, ⟨z, k+j, 1, ⟨(s,a), k, j, ⟨setup,rfl⟩, run, rfl⟩,
    ⟨rfl,rfl⟩, rfl⟩, finish x a z.2 m hi hg, ?_⟩
  change k + j + 1 ≤ build x + potential x a a (spec x).initial + 2
  omega

end Provides
end Component
end Engine
