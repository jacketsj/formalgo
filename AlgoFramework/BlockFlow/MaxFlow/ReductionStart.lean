import BlockFlow.MaxFlow.Reduction

/-!
# L7: uniformly interior starting flow

The F1 starting flow halves each original capacity. On auxiliary
edges it adds one unit to the nonnegative imbalance corrections.
Their large capacity leaves at least one unit of slack. Thus every
starting coordinate has flow and slack at least 1/2.
-/

namespace BlockFlow.MaxFlow.Input

variable (P : Input)

/-- Every auxiliary starting edge carries at least one unit. -/
-- Sketch: All terms of the auxiliary flow are one plus a nonnegative maximum.
theorem auxStart_ge_one (F : ℕ) (k : Fin (2 * P.n + 2)) :
    1 ≤ P.auxStart F k := by
  unfold auxStart inVal outVal
  split_ifs <;> norm_num

/-- Every auxiliary starting edge leaves at least one unit of slack. -/
-- Sketch: The explicit Ubig dominates the imbalance/star/bypass
-- estimates with one extra unit to spare.
theorem auxStart_slack_ge_one (F : ℕ) (k : Fin (2 * P.n + 2)) :
    P.auxStart F k + 1 ≤ (P.Ubig F : ℝ) := by
  have hn : (0 : ℝ) ≤ P.n := by positivity
  have hF : (0 : ℝ) ≤ F := by positivity
  have hC := P.capSum_nonneg
  have hbig1 : (P.capSum : ℝ) / 2 + 2 ≤ (P.Ubig F : ℝ) := by
    rw [P.Ubig_cast]
    nlinarith [mul_nonneg hn hC]
  have hbig2 : (F : ℝ) + |P.preT| + 2 ≤ (P.Ubig F : ℝ) := by
    rw [P.Ubig_cast]
    nlinarith [P.preT_abs_le, mul_nonneg hn hC]
  unfold auxStart
  split_ifs with h1 h2 h3
  · linarith [P.inVal_le ⟨k.val, h1⟩]
  · linarith [P.outVal_le ⟨k.val - P.n, by omega⟩]
  · have hx : max ((F : ℝ) - P.preT) 0 ≤ (F : ℝ) + |P.preT| := by
      apply max_le
      · linarith [neg_le_abs P.preT]
      · linarith [abs_nonneg P.preT]
    linarith
  · have hx : max (P.preT - (F : ℝ)) 0 ≤ (F : ℝ) + |P.preT| := by
      apply max_le
      · linarith [le_abs_self P.preT]
      · linarith [abs_nonneg P.preT]
    linarith

/-- At every integral capacity input with positive capacities the
starting flow and slack have an absolute lower bound of 1/2. -/
-- Sketch: Original edges are at half capacity; auxiliary edges
-- satisfy the preceding unit-margin lemmas.
theorem reduced_start_margin (F : ℕ) (hcap : ∀ e, 0 < P.cap e) :
    ∀ e, (1 / 2 : ℝ) ≤ P.start F e - (P.reduced F hcap).lower e ∧
      (1 / 2 : ℝ) ≤ (P.reduced F hcap).upper e - P.start F e := by
  intro e
  refine Fin.addCases ?_ ?_ e <;> intro k
  · simp only [start_eq_addCases, reduced, Fin.addCases_left, sub_zero]
    have hk : (1 : ℝ) ≤ P.cap k := by exact_mod_cast (show 1 ≤ P.cap k from hcap k)
    constructor <;> linarith
  · simp only [start_eq_addCases, reduced, Fin.addCases_right, sub_zero]
    constructor
    · linarith [P.auxStart_ge_one F k]
    · linarith [P.auxStart_slack_ge_one F k]

end BlockFlow.MaxFlow.Input
