import BlockFlow.Ipm.Driver.FrameWork
import BlockFlow.MaxFlow.HierarchySearchWork

/-!
# Scalar work of the nested refinement calls in threshold search

D27. Add the construction and point-update charges at every action
to the trim and solver estimate. This covers scalar service fees on
all supported retry tapes. It excludes the oracle, stage and exit
work, tape generation and structural machine costs.
-/

namespace BlockFlow.MaxFlow.Input

open Engine BlockFlow.Gen BlockFlow.Ipm.Driver

/-- One coefficient for the four components across the search. -/
noncomputable def refineFactor (a hCost : ℕ) : ℝ :=
  3 * hierarchyCoreConstant a * ((hCost : ℝ) + 1) + 1356000000

-- Sketch: Each summand is nonnegative.
theorem refineFactor_nonneg (a hCost : ℕ) : 0 ≤ refineFactor a hCost :=
  add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hierarchyCoreConstant_nonneg _))
    (by positivity)) (by norm_num)

variable (P : Input)

/-- All refinement allowances of a single query. -/
noncomputable def queryAllowance (F : ℕ) (hF : F ≤ P.capSum)
    (hcap : ∀ e, 0 < P.cap e) (a hCost : ℕ) : ℝ :=
  let d := P.thresholdProblem F hF hcap
  (actionLimit d.schedule : ℝ) * d.refinementAllowance a hCost

-- Sketch: Use the actual reduced size and the same logarithm as
-- the core estimate. Absorb the third power in the twenty-ninth.
theorem queryAllowance_le (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    (a hCost : ℕ) :
    P.queryAllowance F hF hcap a hCost ≤ refineFactor a hCost *
      ((P.n : ℝ) + P.m + 2) * (scaleBits P.decisionScale : ℝ) ^ 29 := by
  let d := P.thresholdProblem F hF hcap
  have hf := d.frames_le
  have hsize : 452000000 * ((P.n : ℝ) + ((P.m + (2 * P.n + 2) : ℕ) : ℝ)) ≤
      1356000000 * ((P.n : ℝ) + P.m + 2) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) P.m]
  have hbits : (1 : ℝ) ≤ scaleBits P.decisionScale := by
    exact_mod_cast scaleBits_pos d.data.two_le
  have hpow : (scaleBits P.decisionScale : ℝ) ^ 3 ≤
      (scaleBits P.decisionScale : ℝ) ^ 29 :=
    pow_le_pow_right₀ hbits (by decide)
  simp only [queryAllowance, LinearProblem.refinementAllowance]
  rw [mul_add, refineFactor, add_mul, add_mul _ _ ((_ : ℝ) ^ 29)]
  exact add_le_add (P.thresholdCoreBudget_le F hF hcap a hCost)
    (hf.trans (mul_le_mul hsize hpow (by positivity) (by positivity)))

-- Sketch: Each paid step is a threshold decision. Multiply the uniform
-- budget by the initial rank and the risk-adjusted exponent.
theorem search_refinement_work (hcap : ∀ e, 0 < P.cap e) (c hCost : ℕ)
    {fee : P.SearchState → P.SearchState → ℕ}
    (hfee : ∀ (s : P.SearchState) (hmore : s.lo < s.hi) (reply : P.DecisionReply s.mid),
      (fee s (s.update hmore reply) : ℝ) ≤
        P.queryAllowance s.mid (s.mid_le_capSum hmore) hcap (c + 1) hCost)
    {t : P.SearchState} {n : ℕ}
    (p : P.searchDynamics.Path fee SearchState.start t n) :
    (n : ℝ) ≤ refineFactor (c + 1) hCost *
      ((P.n : ℝ) + P.m + 2) * (scaleBits P.decisionScale : ℝ) ^ 30 := by
  let W := refineFactor (c + 1) hCost *
    ((P.n : ℝ) + P.m + 2) * (scaleBits P.decisionScale : ℝ) ^ 29
  have hw : 0 ≤ W := mul_nonneg
    (mul_nonneg (refineFactor_nonneg _ _) (by positivity)) (by positivity)
  refine (P.search_work_from_start hw ?_ p).trans_eq ?_
  · intro s t hm
    obtain ⟨hmore, reply, rfl⟩ := hm
    exact (hfee s hmore reply).trans
      (P.queryAllowance_le s.mid (s.mid_le_capSum hmore) hcap (c + 1) hCost)
  · unfold W
    ring

end BlockFlow.MaxFlow.Input
