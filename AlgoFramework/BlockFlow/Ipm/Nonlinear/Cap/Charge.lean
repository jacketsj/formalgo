import BlockFlow.Ipm.Nonlinear.Cap.Trial
import BlockFlow.Ipm.Nonlinear.Cap.SelectionBudget

/-! # Uniform cost of the block choices of a live trial -/
namespace BlockFlow.Ipm.Nonlinear.Cap

open Engine Engine.Independent Rbcd Rbcd.Budget Refine Spec Finset

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (k : ℕ)

noncomputable def charge (z : Iter c.saddle) (g : Draw c k) : ℕ :=
  if IsBlock c.saddle (c.saddle.sel2 (top c k) (callPlan c k).D z.1 z.2 g) then 1 else 0

-- Sketch: A uniform pair has mass one over the size of the alphabet.
-- The top-level suffix count pays for every block selection at once.
theorem charge_le (hk : 1 ≤ k)
    (resp : Response c.saddle) (z : Iter c.saddle) (hz : (process c k resp).stop z = false) :
    ∑ g, ((Law.uniform (Draw c k)).mass g : ℝ) * charge c k z g ≤ 2 / (k : ℝ) := by
  obtain ⟨_,_,_,hu⟩ := call_initial c
  have hl : (∑ a, |z.1 a|) + ∑ j, |z.2 j| < cutoff (initialBound c) := by
    simpa [process, SaddleSystem.genProcess] using hz
  have hn : 0 < (Fintype.card (Draw c k) : ℝ) := by positivity
  simp only [SaddleSystem.uniform_mass_gen, charge, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ← mul_sum]
  have h := block_count_budget hu (show 1 ≤ (2 * overlap + 1 : ℝ) by simp)
    (show 1 ≤ (k : ℝ) by exact_mod_cast hk) (callPlan_budget c k) hl
  refine (mul_le_mul_of_nonneg_left h (one_div_nonneg.mpr hn.le)).trans ?_
  apply le_of_eq
  change 1 / (Fintype.card (Draw c k) : ℝ) * (2 * Fintype.card (Draw c k) / (k : ℝ)) = _
  field_simp

end BlockFlow.Ipm.Nonlinear.Cap
