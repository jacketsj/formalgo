import BlockFlow.Ipm.LoopState

/-!
# L6: the stage schedule and refinement budget

Paper §6, "Starting and stopping". Keep τ fixed during H halvings of c,
drop c, then double τ at most D times. Each stage starts at Γ = 9m
(the stronger stage-start invariant established in A3k), and N
refinements halve Γ. The iteration counts here are parameters. The
inequalities determining their required values and the numerical
stage facts are supplied separately.

The phase index counts completed halvings or doublings, respectively.
The refinement count is the number still to perform in the stage.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop

variable {I : BlockInstance}

/-- The control phase and the number of scale changes so far in that phase. -/
inductive Phase
  | penalty (halved : ℕ)
  | objective (doubled : ℕ)

/-- Caps on the stage and refinement counts. -/
structure Schedule (I : BlockInstance) where
  initial : I.Stage
  halvings : ℕ
  doublings : ℕ
  refinements : ℕ

namespace Schedule

/-- Stage parameters at a phase of the schedule. -/
noncomputable def stage (a : Schedule I) : Phase → I.Stage
  | .penalty k => ⟨a.initial.tau, fun i => a.initial.c i / 2 ^ k⟩
  | .objective k => ⟨2 ^ k * a.initial.tau, fun _ => 0⟩

/-- The phase is within its permitted range. -/
def Valid (a : Schedule I) : Phase → Prop
  | .penalty k => k ≤ a.halvings
  | .objective k => k ≤ a.doublings

/-- Scheduled stage changes. The objective-phase change is only performed
after a failed certificate test, a condition checked by the driver. -/
inductive Next (a : Schedule I) : Phase → Phase → Prop
  | halve (k : ℕ) (hk : k < a.halvings) : Next a (.penalty k) (.penalty (k + 1))
  | drop : Next a (.penalty a.halvings) (.objective 0)
  | double (k : ℕ) (hk : k < a.doublings) : Next a (.objective k) (.objective (k + 1))

/-- Remaining stages, including the current one. -/
def stagesLeft (a : Schedule I) : Phase → ℕ
  | .penalty k => a.halvings - k + a.doublings + 2
  | .objective k => a.doublings - k + 1

/-- The exact accuracy parameter with r refinements left in the stage. -/
noncomputable def gamma (a : Schedule I) (r : ℕ) : ℝ :=
  9 * I.m / 2 ^ (a.refinements - r)

/-- Rank counts the remaining refinements and one stage-end action per
remaining stage, the last action being the successful exit. -/
def rank (a : Schedule I) (p : Phase) (r : ℕ) : ℕ :=
  (a.stagesLeft p - 1) * (a.refinements + 1) + r + 1

/-- A full run begins with the supplied initial stage. -/
-- Sketch: At zero halvings the divisor is 1.
theorem stage_initial (a : Schedule I) : a.stage (.penalty 0) = a.initial := by
  cases h : a.initial
  simp [stage, h]

/-- Halving the penalty produces precisely the next scheduled stage. -/
-- Sketch: Expand the next power of two.
theorem stage_halve (a : Schedule I) (k : ℕ) :
    a.stage (.penalty (k + 1)) =
      ⟨(a.stage (.penalty k)).tau, fun i => (a.stage (.penalty k)).c i / 2⟩ := by
  simp [stage, pow_succ, div_div]

/-- The transition to the objective phase drops the penalty at fixed τ. -/
-- Sketch: At zero doublings the multiplier is 1.
theorem stage_drop (a : Schedule I) (k : ℕ) :
    a.stage (.objective 0) = ⟨(a.stage (.penalty k)).tau, fun _ => 0⟩ := by
  simp [stage]

/-- Doubling the cost scale produces precisely the next scheduled stage. -/
-- Sketch: Expand the next power of two.
theorem stage_double (a : Schedule I) (k : ℕ) :
    a.stage (.objective (k + 1)) = ⟨2 * (a.stage (.objective k)).tau, fun _ => 0⟩ := by
  simp [stage, pow_succ, mul_left_comm, mul_comm]

/-- All scheduled scales are at least the initial positive scale. -/
-- Sketch: The multiplier in the objective phase is a power of two.
theorem tau_ge_initial (a : Schedule I) (ht : 0 ≤ a.initial.tau) (p : Phase) :
    a.initial.tau ≤ (a.stage p).tau := by
  cases p with
  | penalty k => exact le_rfl
  | objective k =>
    change a.initial.tau ≤ 2 ^ k * a.initial.tau
    have hpow : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    simpa using mul_le_mul_of_nonneg_right hpow ht

/-- Nonnegative penalties remain nonnegative at every phase. -/
-- Sketch: Divide a nonnegative penalty by a positive power of two, or use zero.
theorem c_nonneg (a : Schedule I) (hc : ∀ i, 0 ≤ a.initial.c i) (p : Phase) :
    ∀ i, 0 ≤ (a.stage p).c i := by
  cases p with
  | penalty k => exact fun i => div_nonneg (hc i) (by positivity)
  | objective k => exact fun _ => le_rfl

/-- Penalties in the first phase are at most their starting values. -/
-- Sketch: The positive divisor is at least 1.
theorem penalty_le_initial (a : Schedule I) (hc : ∀ i, 0 ≤ a.initial.c i) (k : ℕ) :
    ∀ i, (a.stage (.penalty k)).c i ≤ a.initial.c i := by
  intro i
  change a.initial.c i / 2 ^ k ≤ a.initial.c i
  have hpow : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  exact div_le_self (hc i) hpow

/-- A scheduled phase change stays within the caps. -/
-- Sketch: Each successor count is at most its cap, and zero starts phase two.
theorem next_valid (a : Schedule I) {p q : Phase} (h : a.Next p q) :
    a.Valid q := by
  cases h <;> simp [Valid] <;> omega

/-- Each phase change consumes exactly one remaining stage. -/
-- Sketch: Subtract the increment from the remaining count, including the
-- transition from the last penalty stage to the first objective stage.
theorem next_stagesLeft (a : Schedule I) {p q : Phase} (h : a.Next p q) :
    a.stagesLeft q + 1 = a.stagesLeft p := by
  cases h <;> simp [stagesLeft] <;> omega

/-- The count of remaining stages is positive even at the last stage. -/
-- Sketch: One stage-end action remains in either phase.
theorem stagesLeft_pos (a : Schedule I) (p : Phase) : 0 < a.stagesLeft p := by
  cases p <;> simp [stagesLeft]

/-- A fresh stage has Γ = 9m. -/
-- Sketch: No refinements have yet taken place.
theorem gamma_initial (a : Schedule I) :
    a.gamma a.refinements = 9 * I.m := by
  simp [gamma]

/-- Spending one refinement halves the accuracy parameter. -/
-- Sketch: N-r = (N-(r+1))+1 whenever r+1 ≤ N.
theorem gamma_refine (a : Schedule I) (r : ℕ) (hr : r + 1 ≤ a.refinements) :
    a.gamma r = a.gamma (r + 1) / 2 := by
  have hn : a.refinements - r = a.refinements - (r + 1) + 1 := by omega
  simp only [gamma, hn, pow_succ, div_div]

/-- The initial rank is the product of the maximum stage count and
the number of actions per stage. -/
-- Sketch: There are H+1 penalty stages and D+1 objective stages.
theorem rank_initial (a : Schedule I) :
    a.rank (.penalty 0) a.refinements = (a.halvings + a.doublings + 2) * (a.refinements + 1) := by
  simp only [rank, stagesLeft, Nat.sub_zero]
  have heq : a.halvings + a.doublings + 2 - 1 = a.halvings + a.doublings + 1 := by omega
  rw [heq]
  ring

/-- Every refinement spends one unit of rank. -/
-- Sketch: The stage index stays fixed and r decreases by one.
theorem rank_refine (a : Schedule I) (p : Phase) (r : ℕ) :
    a.rank p r + 1 = a.rank p (r + 1) := by
  simp [rank, Nat.add_assoc]

/-- A stage change spends one unit of rank, including the new refinement budget. -/
-- Sketch: The remaining-stage count decreases by one; the reset costs N.
theorem rank_change (a : Schedule I) {p q : Phase} (h : a.Next p q) :
    a.rank q a.refinements + 1 = a.rank p 0 := by
  have hpos := a.stagesLeft_pos q
  have hnext := a.next_stagesLeft h
  have hp : a.stagesLeft p - 1 = a.stagesLeft q := by omega
  have hq : a.stagesLeft q = (a.stagesLeft q - 1) + 1 := by omega
  unfold rank
  rw [hp]
  conv_rhs => rw [hq, Nat.add_mul]
  omega

/-- Every active stage has positive rank. -/
-- Sketch: Even with no refinements left the stage-end action remains.
theorem rank_pos (a : Schedule I) (p : Phase) (r : ℕ) : 0 < a.rank p r := by
  unfold rank
  omega

end Schedule
end BlockFlow.Ipm.Driver
