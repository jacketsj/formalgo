import Engine.Traversal

namespace Engine.Access.Traversal

def Linear (p : Traversal) := ∃ C : ℕ, ∀ q : MachineKit.Input,
  p.budget q ≤ C * (q.1 + q.2.length + 1)

theorem total_le_potential (f : Request) (count : Count)
    (invariant : ℕ → Array ℕ → Prop) (potential : ℕ → Array ℕ → ℕ) (K : ℕ)
    (step : ∀ n i x a, invariant n a →
      invariant n ((f n i x).run a).2 ∧
      count n i x a + potential n ((f n i x).run a).2 ≤ potential n a + K)
    (n : ℕ) (qs : MachineKit.Requests) (a : Array ℕ) (h : invariant n a) :
    total f count n a qs ≤ potential n a + K * qs.length := by
  induction qs generalizing a with
  | nil => simp [total]
  | cons pair qs ih =>
    obtain ⟨i, x⟩ := pair
    obtain ⟨hi, hs⟩ := step n i x a h
    have ht := ih _ hi
    simp only [total, List.length_cons, Nat.mul_succ] at *
    omega

theorem byPotential (p : Traversal) (invariant : ℕ → Array ℕ → Prop)
    (potential : ℕ → Array ℕ → ℕ) (K : ℕ)
    (init : ∀ n, invariant n (Array.replicate n 0) ∧
      potential n (Array.replicate n 0) ≤ K * (n+1))
    (step : ∀ n i x a, invariant n a →
      invariant n ((p.request n i x).run a).2 ∧
      p.count n i x a + potential n ((p.request n i x).run a).2 ≤ potential n a + K) :
    p.Linear := by
  refine ⟨K + 1, ?_⟩
  intro q
  obtain ⟨hi, hp⟩ := init q.1
  have ht := total_le_potential p.request p.count invariant potential K step q.1 q.2 _ hi
  unfold budget work
  have he : (K + 1) * (q.1 + q.2.length + 1) =
      K * (q.1 + 1) + K * q.2.length + (q.1 + q.2.length + 1) := by
    simp [Nat.mul_add, Nat.add_mul]
    omega
  rw [he]
  omega

end Engine.Access.Traversal
