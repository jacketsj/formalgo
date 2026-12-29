import Engine.Replicas

/-! A local correctness proof can include an account of the logical
resources exchanged by an operation. Independent replicas then inherit
both correctness and the sum of their accounts. -/

namespace Engine.Protocol

variable {I O M V : Type}

/-- Strengthen a protocol with a local account, leaving its logical state
and initial value unchanged. -/
def withAccount (s : Protocol I O M) (cost receive : O → Nat) (reserve : M → Nat) :
    Protocol I O M where
  initial := s.initial
  step i m o n := s.step i m o n ∧ cost o + reserve n ≤ receive o + reserve m

/-- Forget the account while retaining the legality of every operation. -/
theorem withAccount_refines (s : Protocol I O M) (cost receive : O → Nat)
    (reserve : M → Nat) : (s.withAccount cost receive reserve).Refines s := by
  refine ⟨Eq, rfl, ?_⟩
  rintro i m _ o n rfl h
  exact ⟨n, h.1, rfl⟩

variable [Inhabited V]

/-- Refine each independently addressed object and sum the local accounts
across the interleaved requests. -/
theorem Refines.replicatedAccount {f : V × I → V × O} {s : Protocol I O M}
    {cost receive : O → Nat} {reserve : M → Nat}
    (h : (action default f).Refines (s.withAccount cost receive reserve))
    (zero : reserve s.initial = 0) :
    (replicas f).batch.RunsFor within
      (fun x ys => (each (fun _ : Nat => s)).accepts x.1 ys ∧
        (ys.map cost).sum ≤ (ys.map receive).sum) volume := by
  apply h.replicated.refine
  intro x ys _ path
  have sub := each_refines (fun _ : Nat => withAccount_refines s cost receive reserve)
  refine ⟨sub.accepts path, ?_⟩
  exact each_account path cost receive (fun _ => reserve) (fun _ => zero)
    (fun _ _ _ _ _ hs => hs.2)

/-- For a direct logical implementation, a single local step proof supplies
both the protocol correctness and the account for every replicated object. -/
theorem replicateAccount {f : V × I → V × O} (s : Protocol I O V)
    (cost receive : O → Nat) (reserve : V → Nat)
    (initial : s.initial = default) (zero : reserve s.initial = 0)
    (step : ∀ i m, s.step i m (f (m, i)).2 (f (m, i)).1 ∧
      cost (f (m, i)).2 + reserve (f (m, i)).1 ≤ receive (f (m, i)).2 + reserve m) :
    (replicas f).batch.RunsFor within
      (fun x ys => (each (fun _ : Nat => s)).accepts x.1 ys ∧
        (ys.map cost).sum ≤ (ys.map receive).sum) volume := by
  have h : (action default f).Refines (s.withAccount cost receive reserve) := by
    apply represents (spec := s.withAccount cost receive reserve) Eq initial.symm
    intro a b i hab
    subst b
    exact ⟨_, step i a, rfl⟩
  exact h.replicatedAccount zero

end Engine.Protocol
