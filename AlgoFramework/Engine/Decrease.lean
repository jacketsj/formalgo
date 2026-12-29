import Engine.Potential

namespace Engine.Access.Traversal

private theorem walk_potential (p : Traversal) (potential : Array ℕ → ℕ) (K : ℕ)
    (step : ∀ n i x a, i ≠ 0 → let r := (p.step n i x).run a;
      potential r.2 ≤ potential a + K ∧ (r.1 ≠ 0 → potential r.2 < potential a))
    (n x k i : ℕ) (a : Array ℕ) :
    visits p.step n x k i a + potential ((walk p.step n x k i).run a).2 ≤ potential a + K + 1 := by
  induction k generalizing i a with
  | zero => simp [visits, walk, StateT.run, pure, Pure.pure, StateT.pure]; omega
  | succ k ih =>
    by_cases hz : i = 0
    · simp [visits, walk, hz, StateT.run, pure, Pure.pure, StateT.pure]; omega
    · have hs := step n i x a hz
      have hh := ih ((p.step n i x).run a).1 ((p.step n i x).run a).2
      by_cases hr : ((p.step n i x).run a).1 = 0
      · simp only [visits, walk, hz, if_false, StateT.run_bind] at ⊢
        simp only [Bind.bind] at ⊢
        have bound : potential (p.step n i x a).2 ≤ potential a + K := hs.1
        have hr' : (p.step n i x a).1 = 0 := hr
        cases k <;> simp [hr', visits, walk, StateT.run, StateT.pure, Pure.pure] <;> omega
      · simp only [visits, walk, hz, if_false, StateT.run_bind]
        simp only [Bind.bind] at ⊢
        have hd := hs.2 hr
        omega

theorem byProgress (p : Traversal) (potential : Array ℕ → ℕ) (K : ℕ)
    (init : ∀ n, potential (Array.replicate n 0) ≤ K * (n+1))
    (start : ∀ n i x a, potential ((p.start n i x).run a).2 ≤ potential a + K)
    (step : ∀ n i x a, i ≠ 0 → let r := (p.step n i x).run a;
      potential r.2 ≤ potential a + K ∧ (r.1 ≠ 0 → potential r.2 < potential a))
    (finish : ∀ n i x a, potential ((p.finish n i x).run a).2 ≤ potential a + K) :
    p.Linear := by
  apply byPotential p (fun _ _ => True) (fun _ a => potential a) (3*K+1)
  · intro n
    constructor
    · trivial
    · have h := init n
      exact Nat.le_trans h (Nat.mul_le_mul_right _ (by omega))
  · intro n i x a _
    constructor
    · trivial
    · have hs := start n i x a
      have hw := walk_potential p potential K step n x n ((p.start n i x).run a).1 ((p.start n i x).run a).2
      have hf := finish n ((walk p.step n x n ((p.start n i x).run a).1).run ((p.start n i x).run a).2).1 x ((walk p.step n x n ((p.start n i x).run a).1).run ((p.start n i x).run a).2).2
      simp only [count, request, StateT.run_bind]
      simp only [Bind.bind] at ⊢
      omega

theorem byDecrease (p : Traversal) (potential : Array ℕ → ℕ) (K : ℕ)
    (init : ∀ n, potential (Array.replicate n 0) ≤ K * (n+1))
    (start : ∀ n i x a, potential ((p.start n i x).run a).2 ≤ potential a + K)
    (step : ∀ n i x a, i ≠ 0 → let r := (p.step n i x).run a;
      potential r.2 ≤ potential a ∧ (r.1 ≠ 0 → potential r.2 < potential a))
    (finish : ∀ n i x a, potential ((p.finish n i x).run a).2 ≤ potential a + K) :
    p.Linear := by
  apply byProgress p potential K init start _ finish
  intro n i x a hi
  obtain ⟨hle, hlt⟩ := step n i x a hi
  exact ⟨Nat.le_trans hle (Nat.le_add_right _ _), hlt⟩

end Engine.Access.Traversal
