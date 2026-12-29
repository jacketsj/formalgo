import Engine.Duration
import Engine.Randomized

/-!
# Fixed-length conditional sampling for a transition system

Each good transition must preserve the precondition at the new
remaining count. Only these transitions pay for the continuation.
A step that has already failed can leave the precondition arbitrarily.
-/

namespace Engine.Dynamics

open scoped ENNReal

variable {S O : Type}

/-- Perform exactly k fresh calls, each on the current state. -/
noncomputable def sampleSteps (draw : S → PMF S) : ℕ → S → PMF S
  | 0, s => PMF.pure s
  | k + 1, s => draw s >>= sampleSteps draw k

/-- Local conditional guarantee with a countdown invariant. -/
structure Sampling (a : Dynamics S O) (draw : S → PMF S) (pre : ℕ → S → Prop)
    (δ : ℝ≥0∞) : Prop where
  next : ∀ k s, pre (k + 1) s →
    Almost (draw s) (fun t => a.step s t ∧ pre k t) δ

variable {a : Dynamics S O} {draw : S → PMF S} {pre : ℕ → S → Prop} {δ : ℝ≥0∞}

-- Sketch: On a successful draw, compose the transition with the
-- remaining valid path. Conditional errors add under bind.
theorem Sampling.path (h : a.Sampling draw pre δ) (k : ℕ) (s : S) (hs : pre k s) :
    Almost (sampleSteps draw k s) (fun t => a.Steps s t k ∧ pre 0 t)
      ((k : ℝ≥0∞) * δ) := by
  induction k generalizing s with
  | zero =>
    have hnil : a.Steps s s 0 := .nil _
    simp [sampleSteps, Almost, PMF.toOuterMeasure_pure_apply, hnil, hs]
  | succ k ih =>
    rw [sampleSteps, Nat.cast_succ, add_mul, one_mul, add_comm _ δ]
    apply (h.next k s hs).bind
    rintro t _ ⟨hst, ht⟩
    refine (ih t ht).monoOn ?_
    rintro u _ ⟨htu, hu⟩
    refine ⟨?_, hu⟩
    rw [Nat.add_comm]
    exact .cons hst htu

-- Sketch: At zero remaining steps the readout is a return.
-- Apply partial correctness to the valid path.
theorem Sampling.result (h : a.Sampling draw pre δ) (k : ℕ) (s : S) (hs : pre k s)
    (read : S → O) (done : ∀ t, pre 0 t → a.returns t (read t))
    {P : S → O → Prop} (correct : a.Correct P) :
    Almost ((sampleSteps draw k s).map read) (P s) ((k : ℝ≥0∞) * δ) := by
  apply Almost.map
  refine (h.path k s hs).monoOn ?_
  rintro t _ ⟨hp, ht⟩
  exact correct hp.reach (done t ht)

end Engine.Dynamics
