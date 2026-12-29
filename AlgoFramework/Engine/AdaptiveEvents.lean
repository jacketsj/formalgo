import Engine.AdaptiveLaw

/-! Simultaneous terminal-state properties of a finite adaptive process. -/

namespace Engine.Stochastic.Adaptive

open Engine.Independent
open scoped BigOperators

variable {Ω S : Type*} [Fintype Ω]

theorem payoff_add (p : Adaptive Ω S) (n : Nat) (f g : S → ℚ) (s : S) :
    p.payoff n (fun u => f u + g u) s = p.payoff n f s + p.payoff n g s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [payoff_succ, ih, Law.mean_add]

theorem payoff_sum {ι : Type*} (p : Adaptive Ω S) (n : Nat) (t : Finset ι)
    (f : ι → S → ℚ) (s : S) :
    p.payoff n (fun u => ∑ i ∈ t, f i u) s = ∑ i ∈ t, p.payoff n (f i) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [payoff_succ, ih, Law.mean_sum]

/-- A weaker terminal-state condition has at most the same failure probability. -/
theorem failure_mono (p : Adaptive Ω S) (n : Nat) {P Q : S → Prop}
    (h : ∀ u, P u → Q u) (s : S) : p.failure n Q s ≤ p.failure n P s := by
  apply p.payoff_mono
  intro u
  by_cases hp : P u
  · simp [hp, h u hp]
  · by_cases hq : Q u <;> simp [hp, hq]

theorem failure_and_le (p : Adaptive Ω S) (n : Nat) (P Q : S → Prop) (s : S) :
    p.failure n (fun u => P u ∧ Q u) s ≤ p.failure n P s + p.failure n Q s := by
  unfold failure
  rw [← p.payoff_add]
  apply p.payoff_mono
  intro u
  by_cases hp : P u <;> by_cases hq : Q u <;> simp [hp, hq]

/-- Union bound for terminal-state conditions on the same adaptive process. -/
theorem failure_all_le {ι : Type*} (p : Adaptive Ω S) (n : Nat) (t : Finset ι)
    (P : ι → S → Prop) (s : S) :
    p.failure n (fun u => ∀ i ∈ t, P i u) s ≤ ∑ i ∈ t, p.failure n (P i) s := by
  classical
  unfold failure
  rw [← p.payoff_sum]
  apply p.payoff_mono
  intro u
  have nonneg (i : ι) : 0 ≤ Law.indicator (¬ P i u) := by
    by_cases h : P i u <;> simp [h]
  by_cases h : ∀ i ∈ t, P i u
  · rw [Law.indicator_false (not_not.mpr h)]
    exact Finset.sum_nonneg (fun i _ => nonneg i)
  · rw [Law.indicator_true h]
    push Not at h
    obtain ⟨i, hi, hfail⟩ := h
    simpa [hfail] using
      (Finset.single_le_sum (f := fun j => Law.indicator (¬ P j u))
        (fun j _ => nonneg j) hi)

theorem failure_iAll_le {ι : Type*} [Fintype ι] (p : Adaptive Ω S) (n : Nat)
    (P : ι → S → Prop) (s : S) :
    p.failure n (fun u => ∀ i, P i u) s ≤ ∑ i, p.failure n (P i) s := by
  simpa using p.failure_all_le n Finset.univ P s

/-- Preservation on the support of each state-dependent law suffices for
certainty at every horizon. -/
theorem failure_zero_of_stable (p : Adaptive Ω S) (n : Nat) (P : S → Prop)
    (stable : ∀ u, P u → ∀ a, 0 < (p.draw u).mass a → P (p.step u a))
    (s : S) (hs : P s) : p.failure n P s = 0 := by
  induction n generalizing s with
  | zero => simp [hs]
  | succ n ih =>
    rw [failure_succ, Law.mean]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : 0 < (p.draw s).mass a
    · simp [ih _ (stable s hs a ha)]
    · have hz := le_antisymm (le_of_not_gt ha) ((p.draw s).nonneg a)
      simp [hz]

/-- The terminal state satisfies the condition with failure budget `ε`. -/
def Likely (p : Adaptive Ω S) (n : Nat) (ε : ℚ) (P : S → Prop) (s : S) : Prop :=
  p.failure n P s ≤ ε

namespace Likely

variable {p : Adaptive Ω S} {n : Nat} {P Q : S → Prop} {s : S} {e f : ℚ}

theorem weaken (h : p.Likely n e P s) (step : ∀ u, P u → Q u) :
    p.Likely n e Q s :=
  (p.failure_mono n step s).trans h

theorem relax (h : p.Likely n e P s) (budget : e ≤ f) : p.Likely n f P s :=
  le_trans h budget

theorem and (hp : p.Likely n e P s) (hq : p.Likely n f Q s) :
    p.Likely n (e + f) (fun u => P u ∧ Q u) s :=
  (p.failure_and_le n P Q s).trans (add_le_add hp hq)

theorem all {ι : Type*} (t : Finset ι) {R : ι → S → Prop} {err : ι → ℚ}
    (h : ∀ i ∈ t, p.Likely n (err i) (R i) s) :
    p.Likely n (∑ i ∈ t, err i) (fun u => ∀ i ∈ t, R i u) s :=
  (p.failure_all_le n t R s).trans (Finset.sum_le_sum h)

theorem allFin {m : Nat} {R : Fin m → S → Prop} (h : ∀ i, p.Likely n e (R i) s) :
    p.Likely n (m * e) (fun u => ∀ i, R i u) s := by
  have hh := Likely.all (p := p) (n := n) (s := s) Finset.univ
    (err := fun _ : Fin m => e) (fun i _ => h i)
  simpa [Likely] using hh

theorem of_invariant
    (stable : ∀ u, P u → ∀ a, 0 < (p.draw u).mass a → P (p.step u a))
    (hs : P s) : p.Likely n 0 P s :=
  le_of_eq (p.failure_zero_of_stable n P stable s hs)

end Likely
end Engine.Stochastic.Adaptive
