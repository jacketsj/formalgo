import Engine.FiniteLaw

/-! Expected contraction for executable processes driven by independent draws
from a fixed finite rational law. -/

namespace Engine.Stochastic

open Engine.Independent
open scoped BigOperators

/-- A deterministic update given the current state and the next draw. -/
structure Process (Ω C : Type*) where
  stop : C → Bool
  step : C → Ω → C

namespace Process

variable {Ω C : Type*}

/-- Apply a list of draws in order, returning early when the stop test succeeds. -/
def run (p : Process Ω C) : List Ω → C → C
  | [], c => c
  | x :: xs, c => if p.stop c then c else p.run xs (p.step c x)

/-- The final-state failure indicator, expressed as a rational. -/
def failure (p : Process Ω C) (c : C) : ℚ :=
  if p.stop c then 0 else 1

/-- Under independent draws from the same law at every position, the average
of the failure indicator is the probability of failure. -/
def failureProbability [Fintype Ω] (p : Process Ω C) (law : Law Ω) (n : ℕ) (c : C) : ℚ :=
  law.average n (fun xs => p.failure (p.run xs c))

end Process

/-- Credit a potential only while the process is unsuccessful. -/
def masked {Ω C S : Type*} (p : Process Ω C) (project : C → S)
    (potential : S → ℚ) (c : C) : ℚ :=
  if p.stop c then 0 else potential (project c)

variable {Ω C S : Type*} [Fintype Ω]

/-- A certificate only needs the abstract potential of each successor in
expectation. The concrete update and representation may vary as long as
these local laws hold for the replacement. -/
structure Certificate (p : Process Ω C) (law : Law Ω) (S : Type*) where
  project : C → S
  potential : S → ℚ
  nonneg : ∀ s, 0 ≤ potential s
  factor : ℚ
  factor_nonneg : 0 ≤ factor
  factor_lt_one : factor < 1
  failure_floor : ∀ c, p.stop c = false → 1 ≤ potential (project c)
  step_bound : ∀ c, p.stop c = false →
    ∑ x, law.mass x * masked p project potential (p.step c x) ≤ factor * potential (project c)

namespace Certificate

variable {p : Process Ω C} {law : Law Ω}

/-- The expected masked potential after the given number of independent draws
is bounded by a geometric envelope. -/
theorem expected_potential_le (cert : Certificate p law S) (n : ℕ) (c : C) :
    law.average n (fun xs => masked p cert.project cert.potential (p.run xs c)) ≤
      masked p cert.project cert.potential c * cert.factor ^ n := by
  induction n generalizing c with
  | zero => simp [Process.run]
  | succ n ih =>
    cases hs : p.stop c with
    | true =>
      have hrun : ∀ xs, p.run xs c = c := by
        intro xs
        cases xs <;> simp [Process.run, hs]
      simp [hrun, masked, hs]
    | false =>
      rw [law.average_succ, pow_succ]
      simp only [Process.run, hs, Bool.false_eq_true, if_false]
      calc
        (∑ x, law.mass x * law.average n
            (fun xs => masked p cert.project cert.potential (p.run xs (p.step c x)))) ≤
            ∑ x, law.mass x * (masked p cert.project cert.potential (p.step c x) * cert.factor ^ n) :=
          Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (ih (p.step c x)) (law.nonneg x))
        _ = (∑ x, law.mass x * masked p cert.project cert.potential (p.step c x)) * cert.factor ^ n := by
          simp only [Finset.sum_mul, mul_assoc]
        _ ≤ (cert.factor * cert.potential (cert.project c)) * cert.factor ^ n :=
          mul_le_mul_of_nonneg_right (cert.step_bound c hs) (pow_nonneg cert.factor_nonneg n)
        _ = _ := by simp [masked, hs]; ring

/-- Failure probability is bounded by the initial masked potential times the
contraction factor raised to the number of independent draws. -/
theorem failureProbability_le_masked (cert : Certificate p law S) (n : ℕ) (c : C) :
    p.failureProbability law n c ≤ masked p cert.project cert.potential c * cert.factor ^ n := by
  apply le_trans _ (cert.expected_potential_le n c)
  apply law.average_mono
  intro xs _
  unfold Process.failure masked
  split
  · exact le_rfl
  · rename_i h
    exact cert.failure_floor _ (Bool.eq_false_iff.mpr h)

/-- A bound using the unmasked initial potential. -/
theorem failureProbability_le (cert : Certificate p law S) (n : ℕ) (c : C) :
    p.failureProbability law n c ≤ cert.potential (cert.project c) * cert.factor ^ n := by
  apply (cert.failureProbability_le_masked n c).trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg cert.factor_nonneg n)
  unfold masked
  split
  · exact cert.nonneg _
  · exact le_rfl

end Certificate
end Engine.Stochastic
