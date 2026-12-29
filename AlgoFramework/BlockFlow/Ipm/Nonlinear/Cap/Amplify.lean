import BlockFlow.Ipm.Nonlinear.Cap.Markov
import BlockFlow.Ipm.Nonlinear.Refine.Process

/-! # Amplification of capped independent trials -/
namespace BlockFlow.Ipm.Nonlinear.Cap

open Engine Engine.Independent Engine.Stochastic Gen

variable {Ω C : Type} [Fintype Ω] [Nonempty Ω]

-- Sketch: Compare the three indicators before summing.
omit [Nonempty Ω] in
theorem union (d : Law Ω) {A B E : Ω → Prop} (h : ∀ x, E x → A x ∨ B x) :
    d.event E ≤ d.event A + d.event B := by
  classical
  unfold Law.event
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (d.nonneg x)
  specialize h x
  unfold Law.indicator
  split_ifs <;> norm_num
  all_goals tauto

variable (P : Process Ω C) (fee : C → Ω → ℕ) (s : C) (test : C → Prop)
  (a : ℝ) (n : ℕ)

noncomputable def attempt (g : Fin n → Ω) : Option {x // test x} := by
  classical
  exact (run P fee (List.ofFn g) s (limit n a)).bind
    (fun x => if h : test x then some ⟨x,h⟩ else none)

noncomputable def draw (t : ℕ) : PMF (Option {x // test x}) :=
  (tapePMF (Law.uniform (Fin n → Ω)) (2*t)).map fun gs =>
    (Process.retry (attempt P fee s test a n)).run gs none

-- Sketch: A quarter of the probability pays for the uncapped error
-- and another quarter pays for excess work. Two attempts per retry
-- restore the original factor of one quarter.
theorem draw_almost (ha : 0 ≤ a)
    (hf : ∀ z, P.stop z = false → ∑ x, ((Law.uniform Ω).mass x : ℝ) * fee z x ≤ a)
    (hbad : (Law.uniform (Fin n → Ω)).event
      (fun g => ¬ test (P.run (List.ofFn g) s)) ≤ 1 / 4) (t : ℕ) :
    Almost (draw P fee s test a n t) (fun o => o ≠ none)
      (ENNReal.ofReal ((1 / 4 : ℝ) ^ t)) := by
  classical
  let d := Law.uniform (Fin n → Ω)
  let f := attempt P fee s test a n
  have he := excess P fee ha hf n s
  have hp : d.event (fun g => f g = none) ≤ 1 / 2 := by
    refine (union d (A := fun g => ¬ test (P.run (List.ofFn g) s))
      (B := fun g => limit n a < spent P fee (List.ofFn g) s) ?_).trans
        ((add_le_add hbad he).trans (by norm_num))
    intro g hg
    by_contra! h
    simp [f, attempt, run_eq, h.1, h.2] at hg
  have hprob : d.probability (2*t) (fun gs => (Process.retry f).run gs none = none)
      ≤ (1 / 4 : ℚ)^t := by
    rw [Process.retry_none]
    have hn : 0 ≤ d.event (fun g => f g = none) := by
      unfold Law.event
      exact Finset.sum_nonneg fun x _ => mul_nonneg (d.nonneg x)
        (by unfold Law.indicator; split <;> norm_num)
    exact (pow_le_pow_left₀ hn hp (2*t)).trans (by rw [pow_mul]; norm_num)
  apply Almost.map
  apply tapePMF_almost
  simp only [ne_eq, not_not]
  simpa using (Rat.cast_le (K := ℝ)).mpr hprob

end BlockFlow.Ipm.Nonlinear.Cap
