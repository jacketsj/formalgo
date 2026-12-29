import Engine.Charged
import Engine.PricedService

/-! A service can be specified by mathematical charged values for its
setup and each request. Local credit proofs account for an entire stream. -/
namespace Engine

variable {P S I O M : Type}

/-- A charged initializer and transition determine a priced component. -/
def service (start : P → Charged S) (step : S → I → Charged (S × O)) : Component P I O :=
  Component.priced (fun p => (start p).value) (fun p => (start p).cost)
    (fun x => (step x.1 x.2).value) (fun x => (step x.1 x.2).cost)

private theorem chargedServes (step : S → I → Charged (S × O)) (rep : S → M → Prop)
    (credit : S → Nat) {spec : Protocol I O M} {fee : Nat}
    (move : ∀ s m i, rep s m → let t := step s i; ∃ n,
      spec.step i m t.value.2 n ∧ rep t.value.1 n ∧ t.cost + credit t.value.1 ≤ fee + credit s) :
    (Kernel.call (fun x => (step x.1 x.2).value) (fun x => (step x.1 x.2).cost)).Serves
      spec rep credit (fun _ => fee + 1) := by
  intro i s m hr
  obtain ⟨n, hs, hn, hp⟩ := move s m i hr
  refine ⟨(step s i).value.1, (step s i).value.2, (step s i).cost + 1, n,
    ⟨Prod.eta _, rfl⟩, hs, hn, ?_⟩
  dsimp
  omega

namespace service

variable {start : P → Charged S} {step : S → I → Charged (S × O)}
    {spec : P → Protocol I O M} {build fee : P → Nat}

/-- Certify a charged service against an arbitrary representation relation,
accounting for the initial and remaining private credit. -/
theorem realizes (rep : P → S → M → Prop) (credit : P → S → Nat)
    (init : ∀ p, rep p (start p).value (spec p).initial ∧
      (start p).cost + credit p (start p).value ≤ build p)
    (move : ∀ p s m i, rep p s m → let t := step s i; ∃ n,
      (spec p).step i m t.value.2 n ∧ rep p t.value.1 n ∧
        t.cost + credit p t.value.1 ≤ fee p + credit p s) :
    (service start step).Provides spec (fun p => build p + 1) (fun p _ => fee p + 1) := by
  intro p
  obtain ⟨hi, hp⟩ := init p
  refine ⟨rep p, credit p, (start p).value, (start p).cost + 1,
    chargedServes step (rep p) (credit p) (move p), ⟨rfl, rfl⟩, hi, ?_⟩
  change (start p).cost + 1 + credit p (start p).value ≤ build p + 1
  omega

/-- A functional view with an invariant suffices to prove the local
representation and potential obligations. -/
theorem amortized (view : P → S → M) (inv : P → S → Prop) (credit : P → S → Nat)
    (init : ∀ p, inv p (start p).value ∧ view p (start p).value = (spec p).initial ∧
      (start p).cost + credit p (start p).value ≤ build p)
    (move : ∀ p s i, inv p s → let t := step s i; inv p t.value.1 ∧
      (spec p).step i (view p s) t.value.2 (view p t.value.1) ∧
        t.cost + credit p t.value.1 ≤ fee p + credit p s) :
    (service start step).Provides spec (fun p => build p + 1) (fun p _ => fee p + 1) := by
  apply realizes (fun p s m => inv p s ∧ view p s = m) credit
  · intro p
    obtain ⟨hi, hv, hp⟩ := init p
    exact ⟨⟨hi, hv⟩, hp⟩
  · rintro p s _ i ⟨hi, rfl⟩
    obtain ⟨hn, hs, hp⟩ := move p s i hi
    exact ⟨_, hs, ⟨hn, rfl⟩, hp⟩

/-- For a deterministic mathematical protocol, it suffices to prove the
single equality of the successor view and reply. -/
theorem action (view : P → S → M) (inv : P → S → Prop) (credit : P → S → Nat)
    (initial : P → M) (update : P → M × I → M × O)
    (init : ∀ p, inv p (start p).value ∧ view p (start p).value = initial p ∧
      (start p).cost + credit p (start p).value ≤ build p)
    (move : ∀ p s i, inv p s → let t := step s i; inv p t.value.1 ∧
      (view p t.value.1, t.value.2) = update p (view p s, i) ∧
        t.cost + credit p t.value.1 ≤ fee p + credit p s) :
    (service start step).Provides (fun p => Protocol.action (initial p) (update p))
      (fun p => build p + 1) (fun p _ => fee p + 1) :=
  amortized view inv credit init move

end service

/-- Serve a complete request list from a fixed initial state, with no
separate setup charge. -/
def serve (s : S) (step : S → I → Charged (S × O)) : Kernel (List I) (List O) :=
  (Kernel.call (fun x => (step x.1 x.2).value) (fun x => (step x.1 x.2).cost)).serve s

namespace serve

variable {s : S} {step : S → I → Charged (S × O)} {spec : Protocol I O M} {fee : Nat}

/-- A constant amortized charge per request yields linear work for the
complete stream, including its final guard and projection. -/
theorem amortized (view : S → M) (inv : S → Prop) (credit : S → Nat)
    (init : inv s ∧ view s = spec.initial ∧ credit s = 0)
    (move : ∀ s i, inv s → let t := step s i; inv t.value.1 ∧
      spec.step i (view s) t.value.2 (view t.value.1) ∧
        t.cost + credit t.value.1 ≤ fee + credit s) :
    (serve s step).RunsIn spec.accepts List.length := by
  have call := chargedServes (spec := spec) (fee := fee) step
    (fun s m => inv s ∧ view s = m) credit (by
      rintro s _ i ⟨hi, rfl⟩
      obtain ⟨hn, hs, hp⟩ := move s i hi
      exact ⟨_, hs, ⟨hn, rfl⟩, hp⟩)
  have solved := call.serve (start := s) ⟨init.1, init.2.1⟩
  let C := 1 + (fee + 1) + 3
  refine ⟨C, solved.bound ?_⟩
  intro xs
  rw [init.2.2, Nat.add_zero, Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (Nat.le_add_left _ _)

/-- For a function as specification, show one commutative square for
the state and reply together. A per-request bound hides all traversal
work from clients. -/
theorem action (fee : Nat) (view : S → M) (inv : S → Prop) (credit : S → Nat)
    {initial : M} {update : M × I → M × O}
    (init : inv s ∧ view s = initial ∧ credit s = 0)
    (move : ∀ s i, inv s → let t := step s i; inv t.value.1 ∧
      (view t.value.1, t.value.2) = update (view s, i) ∧
      t.cost + credit t.value.1 ≤ fee + credit s) :
    (serve s step).RunsIn (Protocol.action initial update).accepts List.length :=
  amortized (fee := fee) view inv credit init move

end serve
end Engine
