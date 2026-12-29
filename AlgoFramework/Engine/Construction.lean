import Engine.Component
import Engine.Allocate

/-! Local certificates for construction and individual component actions.
Public callers may weaken prices or prove progress using only a protocol. -/
namespace Engine.Component

variable {P I O S M C B : Type}

/-- Compose a constructor with a locally certified operation. Construction
pays both for its execution and the initial private credit. -/
theorem provides (setup : Kernel P S) (call : Kernel (S × I) (S × O))
    (rep : P → S → M → Prop) (credit : P → S → Nat)
    {spec : P → Protocol I O M} {build : P → Nat} {fee : P → I → Nat}
    (constructed : ∀ x, ∃ s k,
      setup.run x s k ∧ rep x s (spec x).initial ∧ k + credit x s ≤ build x)
    (serves : ∀ x, call.Serves (spec x) (rep x) (credit x) (fee x)) :
    (⟨S, setup, call⟩ : Component P I O).Provides spec build fee := by
  intro x
  obtain ⟨s, k, hs, hr, hc⟩ := constructed x
  exact ⟨rep x, credit x, s, k, serves x, hs, hr, hc⟩

/-- A component with zero credit uses an ordinary bounded constructor proof. -/
theorem provides_zero (setup : Kernel P S) (call : Kernel (S × I) (S × O))
    (rep : P → S → M → Prop) {spec : P → Protocol I O M}
    {build : P → Nat} {fee : P → I → Nat}
    (constructed : setup.Solves (fun x s => rep x s (spec x).initial) build)
    (serves : ∀ x, call.Serves (spec x) (rep x) (fun _ => 0) (fee x)) :
    (⟨S, setup, call⟩ : Component P I O).Provides spec build fee := by
  refine provides setup call rep (fun _ _ => 0) ?_ serves
  intro x
  obtain ⟨s, k, hs, hr, hc⟩ := constructed x
  exact ⟨s, k, hs, hr, by simpa using hc⟩

/-- For unit-work operations it suffices to prove the mathematical
transition law and a separate bounded construction theorem. Constructors
may allocate and initialize arbitrarily many owned arrays. -/
theorem of_actions (setup : Kernel P S) (update : S × I → S × O)
    (rep : P → S → M → Prop) {spec : P → Protocol I O M} {build : P → Nat}
    (constructed : setup.Solves (fun x s => rep x s (spec x).initial) build)
    (step : ∀ x i s m, rep x s m →
      ∃ n, (spec x).step i m (update (s, i)).2 n ∧ rep x (update (s, i)).1 n) :
    (⟨S, setup, .act update⟩ : Component P I O).Provides spec build (fun _ _ => 1) :=
  provides_zero setup (.act update) rep constructed
    (fun x => Kernel.Serves.of_action update (step x))

namespace Provides

variable {d : Component P I O} {spec : P → Protocol I O M} {build : P → Nat}
    {fee : P → I → Nat}

/-- Public construction and operation allowances can be increased without
changing the implementation or exposing its private representation. -/
theorem weaken {build' : P → Nat} {fee' : P → I → Nat}
    (h : d.Provides spec build fee) (build_le : ∀ x, build x ≤ build' x)
    (fee_le : ∀ x i, fee x i ≤ fee' x i) : d.Provides spec build' fee' := by
  intro x
  obtain ⟨rep, credit, s, k, call, setup, initial, paid⟩ := h x
  refine ⟨rep, credit, s, k, ?_, setup, initial, Nat.le_trans paid (build_le x)⟩
  intro i t m related
  obtain ⟨u, o, j, n, run, legal, next, cost⟩ := call i t m related
  exact ⟨u, o, j, n, run, legal, next, Nat.le_trans cost (Nat.add_le_add_right (fee_le x i) _)⟩

/-- With a uniform per-request price, the client's natural-valued rank
pays for its interaction. The private component state is absent from the
invariant, progress obligation and public cost. -/
theorem interact_rank {c : P → Nat} (h : d.Provides spec build (fun x _ => c x))
    (g : C → Prop) (ask : C → I) (respond : C → O → C) (result : C → B)
    (inv : P → C → C → M → Prop) (rank : P → C → C → M → Nat)
    (initial : ∀ x a, inv x a a (spec x).initial)
    (advance : ∀ x a z m o n, inv x a z m → g z → (spec x).step (ask z) m o n →
      inv x a (respond z o) n ∧ rank x a (respond z o) n < rank x a z m)
    {goal : P × C → B → Prop}
    (finish : ∀ x a z m, inv x a z m → ¬ g z → goal (x, a) (result z)) :
    (d.interact g ask respond result).Solves goal
      (fun x => build x.1 + (c x.1 + 3) * rank x.1 x.2 x.2 (spec x.1).initial + 2) := by
  apply h.interact g ask respond result inv (fun x a z m => (c x + 3) * rank x a z m)
    initial _ finish
  intro x a z m o n hi hg hs
  obtain ⟨hnext, hdrop⟩ := advance x a z m o n hi hg hs
  have hpay := Nat.mul_le_mul_left (c x + 3) (Nat.succ_le_of_lt hdrop)
  rw [Nat.mul_succ] at hpay
  exact ⟨hnext, by omega⟩

end Provides
end Engine.Component
