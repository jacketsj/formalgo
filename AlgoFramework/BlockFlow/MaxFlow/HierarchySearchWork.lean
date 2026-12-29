import BlockFlow.MaxFlow.HierarchyDecision
import BlockFlow.MaxFlow.SearchRisk
import BlockFlow.Ipm.Driver.HierarchyWork

/-!
# L7: covered core work of the hierarchy-based search

Every threshold invokes the actual reduced linear problem at the
common scale R and accuracy L=ε=1. Its graph size is at most
3(n+m+2). The hierarchy IPM core allowance is O(size·ℓ²⁹),
where ℓ=scaleBits R and the constant depends on the probability
exponent and scalar operation fee. The outer logarithmic rank
adds one more power of ℓ. This accounting covers the verified
trim and sparse solver operations, including retries.
-/

namespace BlockFlow.MaxFlow.Input

open Engine BlockFlow.Gen BlockFlow.Ipm.Driver

variable (P : Input)

/-- The full trim/solver allowance of a particular threshold invocation. -/
noncomputable def thresholdCoreBudget (F : ℕ) (hF : F ≤ P.capSum)
    (hcap : ∀ e, 0 < P.cap e) (a hCost : ℕ) : ℝ :=
  let d := P.thresholdProblem F hF hcap
  (actionLimit d.schedule : ℝ) *
    coreActionBudget d.R (cutQuality d.R a) d.L d.ε (cutOverlap d.R)
      hCost a (cutDegree a) (P.reduced F hcap)

/-- A uniform bound for every threshold's core allowance. -/
-- Sketch: The actual hierarchy call has L=ε=1 and reduced graph size
-- 3n+m+2≤3(n+m+2); substitute into hierarchy_core_budget.
theorem thresholdCoreBudget_le (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    (a hCost : ℕ) :
    P.thresholdCoreBudget F hF hcap a hCost ≤
      3 * hierarchyCoreConstant a * ((hCost : ℝ) + 1) *
        ((P.n : ℝ) + P.m + 2) * (scaleBits P.decisionScale : ℝ) ^ 29 := by
  let d := P.thresholdProblem F hF hcap
  have hh := d.hierarchy_core_budget a hCost
  change P.thresholdCoreBudget F hF hcap a hCost ≤
    hierarchyCoreConstant a * ((hCost : ℝ) + 1) *
      ((P.n : ℝ) + ((P.m + (2 * P.n + 2) : ℕ) : ℝ)) *
      (1 / Real.sqrt 1) * (scaleBits P.decisionScale : ℝ) ^ 29 at hh
  rw [Real.sqrt_one, div_one, mul_one] at hh
  have hsize : (P.n : ℝ) + ((P.m + (2 * P.n + 2) : ℕ) : ℝ) ≤
      3 * ((P.n : ℝ) + P.m + 2) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) P.m]
  have hc := hierarchyCoreConstant_nonneg a
  calc
    _ ≤ hierarchyCoreConstant a * ((hCost : ℝ) + 1) *
        ((P.n : ℝ) + ((P.m + (2 * P.n + 2) : ℕ) : ℝ)) *
        (scaleBits P.decisionScale : ℝ) ^ 29 := hh
    _ ≤ hierarchyCoreConstant a * ((hCost : ℝ) + 1) *
        (3 * ((P.n : ℝ) + P.m + 2)) * (scaleBits P.decisionScale : ℝ) ^ 29 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsize (mul_nonneg hc (by positivity))) (by positivity)
    _ = _ := by ring

/-- A finite search prefix with a uniform per-query fee W has charge
at most W times its initial logarithmic rank. -/
-- Sketch: Induct along the actual Dynamics.Path; its legal query
-- decreases rank by update_rank and costs at most W.
theorem search_work_of_uniform_fee {fee : P.SearchState → P.SearchState → ℕ} {W : ℝ}
    (hW : 0 ≤ W)
    (hfee : ∀ s t, P.searchDynamics.step s t → (fee s t : ℝ) ≤ W)
    {s t : P.SearchState} {n : ℕ} (p : P.searchDynamics.Path fee s t n) :
    (n : ℝ) ≤ W * s.rank := by
  induction p with
  | nil => exact_mod_cast mul_nonneg hW (Nat.cast_nonneg (α := ℝ) _)
  | @cons s t u n hm path ih =>
    have hlt : t.rank < s.rank := by
      obtain ⟨hmore, reply, rfl⟩ := hm
      exact s.update_rank hmore reply
    have hr : (t.rank : ℝ) + 1 ≤ s.rank := by exact_mod_cast Nat.succ_le_of_lt hlt
    push_cast
    calc
      _ ≤ W + W * t.rank := add_le_add (hfee s t hm) ih
      _ = W * ((t.rank : ℝ) + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr hW

/-- From the initial state, the full search prefix fits a logarithmic
number of uniform query fees. -/
-- Sketch: The initial rank equals the search budget, at most scaleBits R.
theorem search_work_from_start {fee : P.SearchState → P.SearchState → ℕ} {W : ℝ}
    (hW : 0 ≤ W)
    (hfee : ∀ s t, P.searchDynamics.step s t → (fee s t : ℝ) ≤ W)
    {t : P.SearchState} {n : ℕ}
    (p : P.searchDynamics.Path fee SearchState.start t n) :
    (n : ℝ) ≤ (scaleBits P.decisionScale : ℝ) * W := by
  have hh := P.search_work_of_uniform_fee hW hfee p
  have heq : (SearchState.start (P := P)).rank = P.searchBudget := by
    simp [SearchState.rank, SearchState.span, SearchState.start, searchBudget]
  rw [heq, mul_comm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast P.searchBudget_le_bits) hW)

/-- Every finite search prefix with the threshold core allowances satisfies
the explicit near-linear aggregate estimate. The per-query exponent
is c+1 to pay for all decision risks. -/
-- Sketch: The fee of each legal step fits thresholdCoreBudget_le with
-- the same R and exponent. Apply the logarithmic search work bound.
theorem hierarchy_search_core_work (hcap : ∀ e, 0 < P.cap e) (c hCost : ℕ)
    {fee : P.SearchState → P.SearchState → ℕ}
    (hfee : ∀ (s : P.SearchState) (hmore : s.lo < s.hi) (reply : P.DecisionReply s.mid),
      (fee s (s.update hmore reply) : ℝ) ≤
        P.thresholdCoreBudget s.mid (s.mid_le_capSum hmore) hcap (c + 1) hCost)
    {t : P.SearchState} {n : ℕ}
    (p : P.searchDynamics.Path fee SearchState.start t n) :
    (n : ℝ) ≤ 3 * hierarchyCoreConstant (c + 1) * ((hCost : ℝ) + 1) *
      ((P.n : ℝ) + P.m + 2) * (scaleBits P.decisionScale : ℝ) ^ 30 := by
  let W : ℝ := 3 * hierarchyCoreConstant (c + 1) * ((hCost : ℝ) + 1) *
      ((P.n : ℝ) + P.m + 2) * (scaleBits P.decisionScale : ℝ) ^ 29
  have hW : 0 ≤ W :=
    mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) (hierarchyCoreConstant_nonneg _)) (by positivity))
      (by positivity)) (by positivity)
  have hu : ∀ s t, P.searchDynamics.step s t → (fee s t : ℝ) ≤ W := by
    intro s t hstep
    obtain ⟨hmore, reply, rfl⟩ := hstep
    exact (hfee s hmore reply).trans
      (P.thresholdCoreBudget_le s.mid (s.mid_le_capSum hmore) hcap (c + 1) hCost)
  calc
    _ ≤ (scaleBits P.decisionScale : ℝ) * W := P.search_work_from_start hW hu p
    _ = _ := by unfold W; ring

end BlockFlow.MaxFlow.Input
