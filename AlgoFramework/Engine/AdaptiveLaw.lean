import Engine.LawComposition
import Engine.DrawSimulation

/-! Finite state-dependent draws and transfer to a process with independent draws. -/

namespace Engine.Stochastic

open Engine.Independent

/-- The law of the next draw depends on the current state.
Stopping can be modeled by making the step absorbing. -/
structure Adaptive (Ω S : Type*) [Fintype Ω] where
  draw : S → Law Ω
  step : S → Ω → S

namespace Adaptive

variable {Ω S : Type*} [Fintype Ω]

/-- Expected terminal score after a fixed number of state-dependent draws. -/
def payoff (p : Adaptive Ω S) : Nat → (S → ℚ) → S → ℚ
  | 0, f, s => f s
  | n + 1, f, s => (p.draw s).mean (fun a => p.payoff n f (p.step s a))

@[simp] theorem payoff_zero (p : Adaptive Ω S) (f : S → ℚ) (s : S) :
    p.payoff 0 f s = f s := rfl

@[simp] theorem payoff_succ (p : Adaptive Ω S) (n : Nat) (f : S → ℚ) (s : S) :
    p.payoff (n + 1) f s = (p.draw s).mean (fun a => p.payoff n f (p.step s a)) := rfl

theorem payoff_mono (p : Adaptive Ω S) (n : Nat) {f g : S → ℚ}
    (h : ∀ s, f s ≤ g s) (s : S) : p.payoff n f s ≤ p.payoff n g s := by
  induction n generalizing s with
  | zero => exact h s
  | succ n ih =>
    simp only [payoff_succ]
    exact (p.draw s).mean_mono (fun a => ih (p.step s a))

@[simp] theorem payoff_const (p : Adaptive Ω S) (n : Nat) (c : ℚ) (s : S) :
    p.payoff n (fun _ => c) s = c := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [payoff_succ, ih, Law.mean_const]

theorem payoff_range (p : Adaptive Ω S) (n : Nat) (f : S → ℚ)
    (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1) (s : S) :
    0 ≤ p.payoff n f s ∧ p.payoff n f s ≤ 1 := by
  constructor
  · simpa only [payoff_const] using p.payoff_mono n (f := fun _ => 0) (fun t => (hf t).1) s
  · simpa only [payoff_const] using p.payoff_mono n (g := fun _ => 1) (fun t => (hf t).2) s

/-- Probability that the terminal state fails the predicate. -/
noncomputable def failure (p : Adaptive Ω S) (n : Nat) (P : S → Prop) (s : S) : ℚ :=
  p.payoff n (fun u => Law.indicator (¬ P u)) s

@[simp] theorem failure_zero (p : Adaptive Ω S) (P : S → Prop) (s : S) :
    p.failure 0 P s = Law.indicator (¬ P s) := rfl

@[simp] theorem failure_succ (p : Adaptive Ω S) (n : Nat) (P : S → Prop) (s : S) :
    p.failure (n + 1) P s = (p.draw s).mean (fun a => p.failure n P (p.step s a)) := rfl

theorem failure_range (p : Adaptive Ω S) (n : Nat) (P : S → Prop) (s : S) :
    0 ≤ p.failure n P s ∧ p.failure n P s ≤ 1 := by
  apply p.payoff_range
  intro u
  by_cases hu : P u <;> simp [hu]

variable {Θ T : Type*} [Fintype Θ]

/-- A local coupling at each related pair of states controls the probability
of failure of the second process by that of the adaptive process plus the
accumulated error in preserving the relation. -/
theorem failure_transfer (p : Adaptive Ω S) (q : Process Θ T) (d : Law Θ)
    (R : S → T → Prop) (e : ℚ) (he : 0 ≤ e)
    (local_step : ∀ s t, R s t →
      ∃ c : Law (Ω × Θ),
        (∀ g : Ω → ℚ, c.mean (fun z => g z.1) = (p.draw s).mean g) ∧
        (∀ g : Θ → ℚ, c.mean (fun z => g z.2) = d.mean g) ∧
        c.event (fun z => ¬ R (p.step s z.1) (q.transition t z.2)) ≤ e)
    (n : Nat) (s : S) (t : T) (h : R s t)
    (P : S → Prop) (Q : T → Prop)
    (preserve : ∀ s t, R s t → P s → Q t) :
    d.probability n (fun xs => ¬ Q (q.run xs t)) ≤ p.failure n P s + n * e := by
  induction n generalizing s t with
  | zero =>
    simp only [Law.probability_zero, Process.run, failure_zero, Nat.cast_zero, zero_mul, add_zero]
    by_cases hp : P s
    · simp [hp, preserve s t h hp]
    · by_cases hq : Q t <;> simp [hp, hq]
  | succ n ih =>
    obtain ⟨c, hfirst, hsecond, herror⟩ := local_step s t h
    rw [Law.probability_succ, failure_succ]
    simp only [Process.run_cons_transition]
    change d.mean (fun b => d.probability n (fun xs => ¬ Q (q.run xs (q.transition t b)))) ≤
      (p.draw s).mean (fun a => p.failure n P (p.step s a)) + (n + 1 : Nat) * e
    rw [← hsecond (fun b => d.probability n (fun xs => ¬ Q (q.run xs (q.transition t b)))),
      ← hfirst (fun a => p.failure n P (p.step s a))]
    calc
      _ ≤ c.mean (fun z => p.failure n P (p.step s z.1) + (n : ℚ) * e +
          Law.indicator (¬ R (p.step s z.1) (q.transition t z.2))) := by
        apply c.mean_mono
        intro z
        by_cases hz : R (p.step s z.1) (q.transition t z.2)
        · simpa [hz] using ih (p.step s z.1) (q.transition t z.2) hz
        · simp only [Law.indicator_true hz]
          apply (d.probability_le_one n _).trans
          have hf := (p.failure_range n P (p.step s z.1)).1
          have hn := mul_nonneg (Nat.cast_nonneg (α := ℚ) n) he
          linarith
      _ = c.mean (fun z => p.failure n P (p.step s z.1)) + (n : ℚ) * e +
          c.event (fun z => ¬ R (p.step s z.1) (q.transition t z.2)) := by
        simp only [Law.mean_add, Law.mean_const]
        rfl
      _ ≤ c.mean (fun z => p.failure n P (p.step s z.1)) + (n : ℚ) * e + e :=
        add_le_add_right herror _
      _ = _ := by push_cast; ring

/-- Transport a terminal-state property to an independent-draw process with
an additional failure budget of at most `n * e`. -/
theorem transfer (p : Adaptive Ω S) (q : Process Θ T) (d : Law Θ)
    (R : S → T → Prop) (e : ℚ) (he : 0 ≤ e)
    (local_step : ∀ s t, R s t →
      ∃ c : Law (Ω × Θ),
        (∀ g : Ω → ℚ, c.mean (fun z => g z.1) = (p.draw s).mean g) ∧
        (∀ g : Θ → ℚ, c.mean (fun z => g z.2) = d.mean g) ∧
        c.event (fun z => ¬ R (p.step s z.1) (q.transition t z.2)) ≤ e)
    (n : Nat) (s : S) (t : T) (h : R s t)
    (P : S → Prop) (Q : T → Prop) (f : ℚ)
    (preserve : ∀ s t, R s t → P s → Q t)
    (hp : p.failure n P s ≤ f) :
    d.Likely n (f + n * e) (fun xs => Q (q.run xs t)) :=
  (p.failure_transfer q d R e he local_step n s t h P Q preserve).trans
    (add_le_add_left hp _)

end Adaptive
end Engine.Stochastic
