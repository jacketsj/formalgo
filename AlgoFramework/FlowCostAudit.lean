import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Basic

/-!
# Potential and rebuild accounting for flow algorithms

LLM-generated; not checked by a human.

These bounds apply to natural-number costs indexed by steps or rebuilds.
-/

open scoped BigOperators

namespace FlowCostAudit

/-- Local work and potential inequalities telescope on a segment starting at any index. -/
theorem work_add_final_potential_le
    (start steps : ℕ) (work charge potential : ℕ → ℕ)
    (hstep : ∀ i < steps,
      work (start + i) + potential (start + i + 1) ≤ charge (start + i) + potential (start + i)) :
    (∑ i ∈ Finset.range steps, work (start + i)) + potential (start + steps) ≤
      (∑ i ∈ Finset.range steps, charge (start + i)) + potential start := by
  induction steps with
  | zero => simp
  | succ steps ih =>
      have hprefix := ih (fun i hi => hstep i (by omega))
      have hlast := hstep steps (by omega)
      simp only [Finset.sum_range_succ, ← Nat.add_assoc]
      omega

/-- Total work is bounded by the charges and the initial potential of the segment. -/
theorem work_le_charges_add_initial_potential
    (start steps : ℕ) (work charge potential : ℕ → ℕ)
    (hstep : ∀ i < steps,
      work (start + i) + potential (start + i + 1) ≤ charge (start + i) + potential (start + i)) :
    (∑ i ∈ Finset.range steps, work (start + i)) ≤
      (∑ i ∈ Finset.range steps, charge (start + i)) + potential start :=
  le_trans (Nat.le_add_right _ _)
    (work_add_final_potential_le start steps work charge potential hstep)

/-- At dyadic level `i`, the rebuild count and work per rebuild give a total of at most
`N * unit` for the level. -/
theorem dyadic_rebuild_level_le
    (N unit i count : ℕ) (work : ℕ → ℕ)
    (hcount : count ≤ N / 2 ^ i) (hwork : ∀ j < count, work j ≤ 2 ^ i * unit) :
    (∑ j ∈ Finset.range count, work j) ≤ N * unit := by
  have hscale : 0 < 2 ^ i := Nat.pow_pos (by decide)
  have hbudget : count * 2 ^ i ≤ N := (Nat.le_div_iff_mul_le hscale).mp hcount
  calc
    (∑ j ∈ Finset.range count, work j) ≤ ∑ _j ∈ Finset.range count, 2 ^ i * unit :=
      Finset.sum_le_sum (fun j hj => hwork j (Finset.mem_range.mp hj))
    _ = (count * 2 ^ i) * unit := by simp [Nat.mul_assoc]
    _ ≤ N * unit := Nat.mul_le_mul_right unit hbudget

/-- The full schedule charges at most `N * unit` per level, plus any one-time setup cost. -/
theorem dyadic_rebuild_schedule_le
    (N unit levels setup : ℕ) (count : ℕ → ℕ) (work : ℕ → ℕ → ℕ)
    (hcount : ∀ i < levels, count i ≤ N / 2 ^ i)
    (hwork : ∀ i < levels, ∀ j < count i, work i j ≤ 2 ^ i * unit) :
    setup + (∑ i ∈ Finset.range levels, ∑ j ∈ Finset.range (count i), work i j) ≤
      setup + levels * N * unit := by
  have hsum : (∑ i ∈ Finset.range levels, ∑ j ∈ Finset.range (count i), work i j) ≤
      ∑ _i ∈ Finset.range levels, N * unit := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hlevel := Finset.mem_range.mp hi
    exact dyadic_rebuild_level_le N unit i (count i) (work i) (hcount i hlevel) (hwork i hlevel)
  simpa [Nat.mul_assoc] using Nat.add_le_add_left hsum setup

end FlowCostAudit
