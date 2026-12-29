import Engine.Component

/-! A protocol may admit requests only in specified logical states and may
charge prices depending on those states. Adaptive clients establish the
legality of their next request alongside their existing invariant. -/
namespace Engine.Kernel

variable {S I O M : Type}

/-- One legal request, with credit that may depend on the private state and
its logical representation. -/
def ServesOn (p : Kernel (S × I) (S × O)) (spec : Protocol I O M)
    (legal : M → I → Prop) (rep : S → M → Prop) (credit : S → M → Nat)
    (fee : M → I → Nat) : Prop :=
  ∀ i s m, rep s m → legal m i → ∃ t o k n,
    p.run (s, i) (t, o) k ∧ spec.step i m o n ∧ rep t n ∧
      k + credit t n ≤ fee m i + credit s m

/-- A service accepting every request can be used on any restricted domain. -/
theorem Serves.on {p : Kernel (S × I) (S × O)} {spec : Protocol I O M} {rep : S → M → Prop}
    {credit : S → Nat} {fee : I → Nat} (h : p.Serves spec rep credit fee)
    (legal : M → I → Prop) :
    p.ServesOn spec legal rep (fun s _ => credit s) (fun _ i => fee i) :=
  fun i s m related _ => h i s m related

namespace ServesOn
variable {spec : Protocol I O M} {legal : M → I → Prop} {rep : S → M → Prop}
    {credit : S → M → Nat} {fee : M → I → Nat}

/-- Certify an action with an arbitrary local credit and price accounting. -/
theorem of_action_paid (f : S × I → S × O)
    (step : ∀ i s m, rep s m → legal m i → ∃ n,
      spec.step i m (f (s, i)).2 n ∧ rep (f (s, i)).1 n ∧
      1 + credit (f (s, i)).1 n ≤ fee m i + credit s m) :
    (act f).ServesOn spec legal rep credit fee := by
  intro i s m related allowed
  obtain ⟨n, hs, hr, hp⟩ := step i s m related allowed
  exact ⟨(f (s, i)).1, (f (s, i)).2, 1, n, ⟨rfl, rfl⟩, hs, hr, hp⟩

/-- A legal action with unit price needs just its transition law. -/
theorem of_action (f : S × I → S × O)
    (step : ∀ i s m, rep s m → legal m i →
      ∃ n, spec.step i m (f (s, i)).2 n ∧ rep (f (s, i)).1 n) :
    (act f).ServesOn spec legal rep (fun _ _ => 0) (fun _ _ => 1) :=
  of_action_paid f (fun i s m hr ha => by
    obtain ⟨n, hs, hrep⟩ := step i s m hr ha
    exact ⟨n, hs, hrep, le_rfl⟩)

end ServesOn
end Engine.Kernel

namespace Engine.Component
variable {P I O M C B : Type}

/-- The component constructs a related initial state and pays its initial
credit. Both admissibility and public prices may depend on its logical model. -/
def ProvidesOn (d : Component P I O) (spec : P → Protocol I O M)
    (legal : P → M → I → Prop) (build : P → Nat) (fee : P → M → I → Nat) : Prop :=
  ∀ x, ∃ rep credit s k, d.call.ServesOn (spec x) (legal x) rep credit (fee x) ∧
    d.setup.run x s k ∧ rep s (spec x).initial ∧ k + credit s (spec x).initial ≤ build x

/-- Existing unrestricted components also meet restricted protocols at
their original prices. -/
theorem Provides.on {d : Component P I O} {spec : P → Protocol I O M} {build : P → Nat}
    {fee : P → I → Nat} (h : d.Provides spec build fee) (legal : P → M → I → Prop) :
    d.ProvidesOn spec legal build (fun x _ i => fee x i) := by
  intro x
  obtain ⟨rep, credit, s, k, call, setup, related, paid⟩ := h x
  exact ⟨rep, fun t _ => credit t, s, k, call.on (legal x), setup, related, paid⟩

namespace ProvidesOn
variable {d : Component P I O} {spec : P → Protocol I O M} {legal : P → M → I → Prop}
    {build : P → Nat} {fee : P → M → I → Nat}

/-- An adaptive client chooses only admitted requests. Its potential pays
for state-dependent fees and interaction overhead, while the component's
private credit cancels throughout the call sequence. -/
theorem interact (h : d.ProvidesOn spec legal build fee)
    (g : C → Prop) (ask : C → I) (respond : C → O → C) (result : C → B)
    (inv : P → C → C → M → Prop) (potential : P → C → C → M → Nat)
    (initial : ∀ x a, inv x a a (spec x).initial)
    (admissible : ∀ x a z m, inv x a z m → g z → legal x m (ask z))
    (advance : ∀ x a z m o n, inv x a z m → g z → (spec x).step (ask z) m o n →
      inv x a (respond z o) n ∧
      fee x m (ask z) + 3 + potential x a (respond z o) n ≤ potential x a z m)
    {goal : P × C → B → Prop}
    (finish : ∀ x a z m, inv x a z m → ¬ g z → goal (x, a) (result z)) :
    (d.interact g ask respond result).Solves goal
      (fun x => build x.1 + potential x.1 x.2 x.2 (spec x.1).initial + 2) := by
  rintro ⟨x, a⟩
  obtain ⟨rep, credit, s, k, call, setup, related, paid⟩ := h x
  have looped : (d.call.interact g ask respond).Meets (s, a)
      (fun y => ¬ g y.2 ∧ ∃ n, rep y.1 n ∧ inv x a y.2 n)
      (credit s (spec x).initial + potential x a a (spec x).initial + 1) := by
    refine Kernel.meets_loop_with_witness (g := fun y : d.State × C => g y.2)
      (body := Kernel.interactStep d.call ask respond) (fun y m => rep y.1 m ∧ inv x a y.2 m)
      (fun y m => credit y.1 m + potential x a y.2 m) ?_
      (x := (s, a)) (m := (spec x).initial) ⟨related, initial x a⟩
    rintro ⟨u, z⟩ m ⟨hr, hi⟩ hg
    obtain ⟨v, o, j, n, hrun, hs, hn, hc⟩ := call (ask z) u m hr (admissible x a z m hi hg)
    obtain ⟨hnext, hpot⟩ := advance x a z m o n hi hg hs
    refine ⟨(v, respond z o), n, 1 + j + 1, Kernel.interactStep_run hrun, ⟨hn, hnext⟩, ?_⟩
    change 1 + (1 + j + 1) + (credit v n + potential x a (respond z o) n) ≤
      credit u m + potential x a z m
    omega
  obtain ⟨z, j, run, ⟨hg, m, _, hi⟩, time⟩ := looped
  refine ⟨result z.2, k + j + 1, ⟨z, k + j, 1, ⟨(s, a), k, j, ⟨setup, rfl⟩, run, rfl⟩,
    ⟨rfl, rfl⟩, rfl⟩, finish x a z.2 m hi hg, ?_⟩
  change k + j + 1 ≤ build x + potential x a a (spec x).initial + 2
  omega

end ProvidesOn
end Engine.Component
