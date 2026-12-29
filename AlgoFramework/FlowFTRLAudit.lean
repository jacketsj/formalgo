import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Approximate follow-the-regularized-leader

LLM-generated; not checked by a human.

The decision space can be the type of feasible flows. The proof uses only the real-valued
objectives and an additive approximation guarantee for the leader at each prefix.
-/

namespace FlowFTRLAudit

open scoped BigOperators

variable {X : Type*}

/-- The regularized objective before round `t`. -/
def prefixObjective (R : X → ℝ) (loss : ℕ → X → ℝ) (t : ℕ) (u : X) : ℝ :=
  R u + ∑ i ∈ Finset.range t, loss i u

/-- Shifting each round to the leader after that round lets the objectives telescope. -/
private theorem shiftedLeaderCost (R : X → ℝ) (loss : ℕ → X → ℝ)
    (x : ℕ → X) (δ : ℕ → ℝ) (T : ℕ)
    (hApprox : ∀ t < T, ∀ u, prefixObjective R loss t (x t) ≤
      prefixObjective R loss t u + δ t) :
    (∑ i ∈ Finset.range T, loss i (x (i + 1))) ≤
      prefixObjective R loss T (x T) - R (x 0) + ∑ i ∈ Finset.range T, δ i := by
  induction T with
  | zero => simp [prefixObjective]
  | succ t ih =>
    have hPrevious := ih (fun i hi => hApprox i (Nat.lt_trans hi (Nat.lt_succ_self t)))
    have hStep := hApprox t (Nat.lt_succ_self t) (x (t + 1))
    have hPrefix : prefixObjective R loss (t + 1) (x (t + 1)) =
        prefixObjective R loss t (x (t + 1)) + loss t (x (t + 1)) := by
      simp only [prefixObjective, Finset.sum_range_succ, add_assoc]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hPrefix]
    linarith only [hPrevious, hStep]

/-- Regret is bounded by the regularizer difference, stability, and cumulative error. -/
theorem regret_le (R : X → ℝ) (loss : ℕ → X → ℝ) (x : ℕ → X) (δ : ℕ → ℝ)
    (T : ℕ) (u : X)
    (hApprox : ∀ t ≤ T, ∀ v, prefixObjective R loss t (x t) ≤
      prefixObjective R loss t v + δ t) :
    (∑ i ∈ Finset.range T, (loss i (x i) - loss i u)) ≤
      R u - R (x 0) +
        (∑ i ∈ Finset.range T, (loss i (x i) - loss i (x (i + 1)))) +
        ∑ i ∈ Finset.range (T + 1), δ i := by
  have hShifted := shiftedLeaderCost R loss x δ T (fun t ht => hApprox t (Nat.le_of_lt ht))
  have hFinal := hApprox T le_rfl u
  change prefixObjective R loss T (x T) ≤
    R u + (∑ i ∈ Finset.range T, loss i u) + δ T at hFinal
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_range_succ]
  linarith only [hShifted, hFinal]

/-- A uniform error guarantee `ε` contributes at most `(T + 1) * ε` to the regret bound. -/
theorem regret_le_of_uniform_error (R : X → ℝ) (loss : ℕ → X → ℝ) (x : ℕ → X)
    (T : ℕ) (u : X) (ε stability : ℝ)
    (hApprox : ∀ t ≤ T, ∀ v, prefixObjective R loss t (x t) ≤
      prefixObjective R loss t v + ε)
    (hStability : (∑ i ∈ Finset.range T, (loss i (x i) - loss i (x (i + 1)))) ≤ stability) :
    (∑ i ∈ Finset.range T, (loss i (x i) - loss i u)) ≤
      R u - R (x 0) + stability + (T + 1 : ℕ) * ε := by
  have h := regret_le R loss x (fun _ => ε) T u hApprox
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  linarith only [h, hStability]

end FlowFTRLAudit
