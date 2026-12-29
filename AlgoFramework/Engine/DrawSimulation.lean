import Engine.Likely

/-! Approximate simulation on a common tape of independent draws. -/

namespace Engine.Stochastic.Process

open Engine.Independent
open scoped BigOperators

variable {Ω S T : Type*}

/-- A stopped state is absorbing, so taking one transition and then running the
tail yields the same state as running the entire tape. -/
theorem run_cons_transition (p : Process Ω S) (x : Ω) (xs : List Ω) (s : S) :
    p.run (x :: xs) s = p.run xs (p.transition s x) := by
  simp only [run_fold, List.foldl_cons]

variable [Fintype Ω]

/-- If each shared draw breaks a relation with probability at most `e` from
related states, the final states are related except with probability at most
`n * e`. The local condition uses absorbing transitions for both processes. -/
theorem likely_simulation (p : Process Ω S) (q : Process Ω T) (d : Law Ω)
    (R : S → T → Prop) (e : ℚ) (he : 0 ≤ e)
    (local_step : ∀ s t, R s t →
      d.event (fun x => ¬ R (p.transition s x) (q.transition t x)) ≤ e)
    (n : Nat) (s : S) (t : T) (h : R s t) :
    d.Likely n (n * e) (fun xs => R (p.run xs s) (q.run xs t)) := by
  induction n generalizing s t with
  | zero =>
    simp [Law.Likely, run, h]
  | succ n ih =>
    rw [Law.Likely, d.probability_succ]
    simp only [run_cons_transition]
    calc
      _ ≤ ∑ x, d.mass x * ((n : ℚ) * e +
          Law.indicator (¬ R (p.transition s x) (q.transition t x))) := by
        apply Finset.sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (d.nonneg x)
        by_cases hx : R (p.transition s x) (q.transition t x)
        · simpa [Law.Likely, hx] using ih (p.transition s x) (q.transition t x) hx
        · rw [Law.indicator_true hx]
          exact (d.probability_le_one n _).trans
            (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg n) he))
      _ = (n : ℚ) * e + d.event
          (fun x => ¬ R (p.transition s x) (q.transition t x)) := by
        rw [Law.event]
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, d.total, one_mul]
      _ ≤ (n : ℚ) * e + e := add_le_add_right (local_step s t h) _
      _ = _ := by push_cast; ring

/-- Transport a likely final-state property through the simulation, adding the
probability budget for loss of the relation to the original error. -/
theorem likely_transport (p : Process Ω S) (q : Process Ω T) (d : Law Ω)
    (R : S → T → Prop) (e : ℚ) (he : 0 ≤ e)
    (local_step : ∀ s t, R s t →
      d.event (fun x => ¬ R (p.transition s x) (q.transition t x)) ≤ e)
    (n : Nat) (s : S) (t : T) (h : R s t)
    (P : S → Prop) (Q : T → Prop) (f : ℚ)
    (transfer : ∀ s t, R s t → P s → Q t)
    (hp : d.Likely n f (fun xs => P (p.run xs s))) :
    d.Likely n (f + n * e) (fun xs => Q (q.run xs t)) := by
  have hr : d.Likely n (n * e) (fun xs => R (p.run xs s) (q.run xs t)) :=
    p.likely_simulation q d R e he local_step n s t h
  have hb : d.Likely n (f + n * e)
      (fun xs => P (p.run xs s) ∧ R (p.run xs s) (q.run xs t)) := hp.both hr
  apply Law.Likely.mono hb
  intro xs _ hx
  exact transfer _ _ hx.2 hx.1

end Engine.Stochastic.Process
