import Engine.Call
import Engine.Operation
import Engine.PartialService

/-! Deterministic services can express mathematical state updates and
input-dependent prices directly. Their executable kernels may subsequently
be supplied by independent expansions of those priced calls. -/
namespace Engine

namespace Kernel.ServesOn
variable {S I O M : Type} {spec : Protocol I O M} {legal : M → I → Prop}
  {rep : S → M → Prop} {credit : S → M → Nat} {fee : M → I → Nat}

/-- A single priced call pays for its transition and the change in credit. -/
theorem of_call (f : S × I → S × O) (time : S × I → Nat)
    (step : ∀ i s m, rep s m → legal m i → ∃ n,
      spec.step i m (f (s, i)).2 n ∧ rep (f (s, i)).1 n ∧
      time (s, i) + credit (f (s, i)).1 n ≤ fee m i + credit s m) :
    (Kernel.call f time).ServesOn spec legal rep credit (fun m i => fee m i + 1) := by
  intro i s m hr ha
  obtain ⟨n, hs, hn, hp⟩ := step i s m hr ha
  exact ⟨(f (s, i)).1, (f (s, i)).2, time (s, i) + 1, n,
    ⟨Prod.eta _, rfl⟩, hs, hn, by dsimp; omega⟩

end Kernel.ServesOn

namespace Component
variable {P S I O M : Type}

/-- A deterministic service with separate mathematical prices for setup
and each operation. -/
def priced (start : P → S) (build : P → Nat) (f : S × I → S × O)
    (time : S × I → Nat) : Component P I O :=
  ⟨S, Kernel.call start build, Kernel.call f time⟩

/-- Certify a priced component on its legal requests, accounting for
private credit in setup and in the local transition inequality. -/
theorem priced_providesOn (start : P → S) (build : P → Nat) (f : S × I → S × O)
    (time : S × I → Nat) (rep : P → S → M → Prop) (credit : P → S → M → Nat)
    {spec : P → Protocol I O M} {legal : P → M → I → Prop} {fee : P → M → I → Nat}
    (initial : ∀ x, rep x (start x) (spec x).initial)
    (step : ∀ x i s m, rep x s m → legal x m i → ∃ n,
      (spec x).step i m (f (s, i)).2 n ∧ rep x (f (s, i)).1 n ∧
      time (s, i) + credit x (f (s, i)).1 n ≤ fee x m i + credit x s m) :
    (priced start build f time).ProvidesOn spec legal
      (fun x => build x + credit x (start x) (spec x).initial + 1)
      (fun x m i => fee x m i + 1) := by
  intro x
  refine ⟨rep x, credit x, start x, build x + 1, Kernel.ServesOn.of_call f time (step x),
    Kernel.call_run start build x, initial x, ?_⟩
  dsimp
  omega

/-- Without private credit the local price need only cover the current
operation, including when prices vary with the logical state. -/
theorem priced_providesOn_zero (start : P → S) (build : P → Nat) (f : S × I → S × O)
    (time : S × I → Nat) (rep : P → S → M → Prop)
    {spec : P → Protocol I O M} {legal : P → M → I → Prop} {fee : P → M → I → Nat}
    (initial : ∀ x, rep x (start x) (spec x).initial)
    (step : ∀ x i s m, rep x s m → legal x m i → ∃ n,
      (spec x).step i m (f (s, i)).2 n ∧ rep x (f (s, i)).1 n ∧ time (s, i) ≤ fee x m i) :
    (priced start build f time).ProvidesOn spec legal (fun x => build x + 1)
      (fun x m i => fee x m i + 1) := by
  simpa only [Nat.add_zero] using
    priced_providesOn start build f time rep (fun _ _ _ => 0) initial
      (by simpa only [Nat.add_zero] using step)

/-- When the price depends only on the request, a protocol refinement
supplies the entire certification of an unrestricted priced component. -/
theorem priced_provides (start : P → S) (build : P → Nat) (f : S × I → S × O)
    (fee : I → Nat) {spec : P → Protocol I O M}
    (h : ∀ x, (Protocol.action (start x) f).Refines (spec x)) :
    (priced start build f (fun z => fee z.2)).Provides spec (fun x => build x + 1)
      (fun _ i => fee i + 1) := by
  intro x
  obtain ⟨rep, hi, step⟩ := h x
  refine ⟨rep, fun _ => 0, start x, build x + 1, ?_, Kernel.call_run start build x, hi, by simp⟩
  intro i s m hs
  obtain ⟨n, hstep, hn⟩ := step i s m _ _ hs (Prod.eta _)
  exact ⟨(f (s, i)).1, (f (s, i)).2, fee i + 1, n, ⟨Prod.eta _, rfl⟩, hstep, hn, le_rfl⟩

end Component
end Engine
