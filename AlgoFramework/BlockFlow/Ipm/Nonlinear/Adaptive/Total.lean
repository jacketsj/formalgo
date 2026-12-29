import BlockFlow.Ipm.Nonlinear.Adaptive.Services
import BlockFlow.Ipm.Nonlinear.Sparse.Bounds.Total

/-! # A uniform arithmetic bound for the actual adaptive numerical program -/
namespace BlockFlow.Ipm.Nonlinear.Adaptive

open Engine Impl Driver Loop Spec Raw Gen BinaryReplay Sparse
open Rbcd BlockSolver BlockSolver.Arithmetic

variable {I : BlockInstance} {d : Problem I} {a : ℕ}

open Sparse.Bounds

variable (d : Problem I) (a : ℕ) (T : ℕ)

noncomputable def slotBudget :=
  ⌊stepCoefficient a * (mass I T : ℝ) * (d.L / Real.sqrt d.ε) * (scaleBits d.R : ℝ)^27⌋₊

theorem slotBudget_le :
    (actionLimit d.schedule : ℝ) * slotBudget d a T ≤
      totalCoefficient a * (mass I T : ℝ) * (d.L / Real.sqrt d.ε) * (scaleBits d.R : ℝ)^29 := by
  have h₁ := actionLimit_logSquare (f0 := d.f0) (L := d.L) d.data.two_le
  have h₂ : 0 ≤ d.L / Real.sqrt d.ε := zero_le_one.trans (ratio_one (d := d))
  have h₃ := stepCoefficient_nonneg a
  unfold slotBudget
  refine (mul_le_mul h₁ (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (by positivity)).trans ?_
  unfold totalCoefficient
  exact le_of_eq (by ring)

-- Sketch: Reserve one whole refinement on each action. The linked
-- method includes failed attempts, whose costs fit the same slot.
theorem total_within (src : Tape.Installed.CutSource d a) (c : Costs I) (hCost : ℕ)
    (hH : hCost ≤ Work.bitBudget d a) (hc : c.Priced hCost T) (xs : List ℕ) (i : ℕ) :
    ((program (services d a c) src xs i).link exact).Within (opFee hCost)
      ⌊totalCoefficient a * (mass I T : ℝ) * (d.L / Real.sqrt d.ε) * (scaleBits d.R : ℝ)^29⌋₊ := by
  have hb : ∀ j : Job d a, stepFee j hCost T (2 * chosenRetries d.R a) ≤ slotBudget d a T :=
    fun j => Nat.le_floor (stepFee_le j hCost T _ hH le_rfl)
  apply (program_within _ src (services_prices d a c hH hc) hb xs i).mono
  apply Nat.le_floor
  rw [Nat.cast_mul]
  exact slotBudget_le d a T

end BlockFlow.Ipm.Nonlinear.Adaptive
