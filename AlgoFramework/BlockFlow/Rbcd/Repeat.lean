import BlockFlow.Gen.UniformFun

/-!
# Repeating independent trials (paper Lemma 5.3, "Repeat O(log R) times"), task R6

Generic: a trial reads `K` uniform draws from `Fin D`, i.e. one uniform function
`Fin K → Fin D` (G13). If a trial fails with probability `≤ q`, then `t` independent trials,
run through the framework's retry process, all fail with probability `≤ q^t`
(`Process.retry_none`).

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Rbcd

open Engine.Independent Engine.Stochastic
open scoped BigOperators

private theorem uniform_event_ofFn (D K : ℕ) [NeZero D]
    (P : List (Fin D) → Prop) [DecidablePred P] :
    (Law.uniform (Fin K → Fin D)).event (fun g => P (List.ofFn g)) =
      (Law.uniform (Fin D)).probability K P := by
  induction K generalizing P with
  | zero =>
      by_cases hp : P []
      · simp [Law.probability_zero, Law.event_eq_sum, hp]
      · simp [Law.probability_zero, Law.event_eq_sum, hp]
  | succ K ih =>
      let e := Fin.consEquiv (fun _ : Fin (K + 1) => Fin D)
      have hleft :
          (Law.uniform (Fin (K + 1) → Fin D)).event
              (fun g => P (List.ofFn g)) =
            ∑ a : Fin D, ∑ f : Fin K → Fin D,
              (1 / (Fintype.card (Fin (K + 1) → Fin D) : ℚ)) *
                Law.indicator (P (a :: List.ofFn f)) := by
        rw [Law.event_eq_sum]
        simp only [Law.uniform_mass]
        rw [← Equiv.sum_comp e]
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro f _
        simp only [e]
        by_cases hp : P (a :: List.ofFn f) <;> simp [hp, Law.indicator]
      have hright :
          (Law.uniform (Fin D)).probability (K + 1) P =
            ∑ a : Fin D, ∑ f : Fin K → Fin D,
              (1 / (Fintype.card (Fin D) : ℚ)) *
                ((1 / (Fintype.card (Fin K → Fin D) : ℚ)) *
                  Law.indicator (P (a :: List.ofFn f))) := by
        rw [Law.probability_succ]
        apply Finset.sum_congr rfl
        intro a _
        simp only [Law.uniform_mass]
        rw [show (Law.uniform (Fin D)).probability K (fun xs => P (a :: xs)) =
            (Law.uniform (Fin K → Fin D)).event
              (fun f => P (a :: List.ofFn f)) by rw [ih (fun xs => P (a :: xs))]]
        rw [Law.event_eq_sum]
        simp only [Law.uniform_mass, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro f _
        by_cases hp : P (a :: List.ofFn f) <;> simp [hp, Law.indicator]
      rw [hleft, hright]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro f _
      have hcard1 : (Fintype.card (Fin (K + 1) → Fin D) : ℚ) =
          (Fintype.card (Fin D) : ℚ) * (Fintype.card (Fin K → Fin D) : ℚ) := by
        rw [Fintype.card_fun, Fintype.card_fun]
        simp only [Fintype.card_fin]
        push_cast
        rw [pow_succ]
        ring
      have hDne : (Fintype.card (Fin D) : ℚ) ≠ 0 := by
        rw [Fintype.card_fin]
        exact_mod_cast NeZero.ne D
      have hKne : (Fintype.card (Fin K → Fin D) : ℚ) ≠ 0 := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        exact_mod_cast pow_ne_zero K (NeZero.ne D)
      by_cases hp : P (a :: List.ofFn f)
      · simp only [hp, Law.indicator_true, mul_one]
        rw [hcard1]
        field_simp [hDne, hKne]
      · simp [hp, Law.indicator]

/-- One attempt: succeed with the trial's draws when `Succ` holds. -/
def attempt {D K : ℕ} (Succ : List (Fin D) → Prop) [DecidablePred Succ] (g : Fin K → Fin D) :
    Option (Fin K → Fin D) :=
  if Succ (List.ofFn g) then some g else none

-- Sketch: `Process.retry_none` gives probability = (event {attempt = none})^t. The event
-- {attempt g = none} is {¬ Succ (List.ofFn g)} (unfold attempt; split_ifs), whose probability is
-- `(Law.uniform (Fin D)).probability K (¬ Succ ·)` by `Gen.UniformFun.event_uniform_fun`;
-- then `pow_le_pow_left` with 0 ≤ event ≤ q.
/-- **Repetition**: `t` independent trials all fail with probability `≤ q^t`. -/
theorem repeat_trials (D K t : ℕ) [NeZero D] (Succ : List (Fin D) → Prop) [DecidablePred Succ]
    {q : ℚ} (hq : (Law.uniform (Fin D)).probability K (fun xs => ¬ Succ xs) ≤ q) :
    (Law.uniform (Fin K → Fin D)).probability t
        (fun gs => (Process.retry (attempt (K := K) Succ)).run gs none = none) ≤ q ^ t := by
  rw [Process.retry_none]
  have hevent :
      (Law.uniform (Fin K → Fin D)).event
          (fun g => attempt (K := K) Succ g = none) =
        (Law.uniform (Fin D)).probability K (fun xs => ¬ Succ xs) := by
    rw [← uniform_event_ofFn D K (fun xs => ¬ Succ xs)]
    congr 1
    funext g
    simp [attempt]
  rw [hevent]
  have hnonneg : 0 ≤ (Law.uniform (Fin D)).probability K (fun xs => ¬ Succ xs) := by
    unfold Law.probability
    calc
      (0 : ℚ) = (Law.uniform (Fin D)).average K (fun _ => 0) := by simp
      _ ≤ (Law.uniform (Fin D)).average K (fun xs => Law.indicator (¬ Succ xs)) := by
        apply Law.average_mono
        intro xs _
        unfold Law.indicator
        split_ifs <;> norm_num
  exact pow_le_pow_left₀ hnonneg hq t

-- Sketch: `Process.retry_support` with the local fact that `attempt g = some g'` forces
-- g' = g and Succ (List.ofFn g).
/-- Whatever the retry process returns is a successful trial. -/
theorem repeat_success {D K : ℕ} (Succ : List (Fin D) → Prop) [DecidablePred Succ]
    (gs : List (Fin K → Fin D)) (g : Fin K → Fin D)
    (h : (Process.retry (attempt (K := K) Succ)).run gs none = some g) :
    Succ (List.ofFn g) := by
  apply Process.retry_support (attempt (K := K) Succ) (fun b => Succ (List.ofFn b))
  · intro x b hx
    by_cases hs : Succ (List.ofFn x)
    · simp [attempt, hs] at hx
      subst hx
      exact hs
    · simp [attempt, hs] at hx
  · exact h

end BlockFlow.Rbcd
