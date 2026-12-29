import BlockFlow.Approx.Fair.IterationInvariant

/-!
# Geometric stopping bound for the outer residual iteration

Li and Li §2. A residual decreases by a factor of at most 3/4 in each
round. Four rounds suffice to halve it. Positive residual is strictly
above θδ, so a dyadic number of batches ensures that saturation holds,
including when some original capacities are zero.
-/

namespace BlockFlow.Approx.Fair

open BlockFlow.Gen BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ}

/-- Continue only within the allotted calls and with positive residual remaining. -/
def iterationMore (G : Digraph n m) (c : Fin m → ℝ) (θ : ℝ) (N : ℕ)
    (a : IterationState n m) : Prop := a.count < N ∧ 0 < a.remaining G c θ

namespace IterationInv

variable {G : Digraph n m} {c : Fin m → ℝ} {cuts : List (Finset (Fin n))}
    {s t : Fin n} {θ η δ : ℝ} {a : IterationState n m}

-- Sketch: At the dyadic count the geometric potential bound is at most θδ.
-- Strict positivity of the residual would imply it is strictly larger than θδ.
theorem zero_at_budget (ha : IterationInv G c cuts s t θ η a)
    (hθ : 0 < θ) (hδ0 : 0 < δ) (hδ : ∀ e, 0 < c e → δ ≤ c e)
    (hN : iterationBudget c θ δ ≤ a.count) : a.remaining G c θ = 0 := by
  have hcap : 0 ≤ ∑ e, c e := sum_nonneg fun e _ => (abs_nonneg _).trans (ha.feasible e)
  have hg : (3 / 4 : ℝ) ^ a.count ≤ (1 / 2 : ℝ) ^ halvingsFor (∑ e, c e) (θ * δ) := by
    convert geometric_halvings (κ := 1 / 4) (by norm_num) (by norm_num)
      4 (halvingsFor (∑ e, c e) (θ * δ)) a.count (by norm_num) hN using 1
    norm_num
  have hsmall := ha.remaining_le.trans ((mul_le_mul_of_nonneg_right hg hcap).trans
    (halvingsFor_spec (mul_pos hθ hδ0)))
  have h0 : 0 ≤ a.remaining G c θ := residual_nonneg G
    (residualBox_valid G ha.feasible a.cut θ) a.cut
  rcases h0.eq_or_lt with he | hp
  · exact he.symm
  · exact (not_lt_of_ge hsmall (residualBox_positive_lower G ha.feasible a.cut hθ hδ hp)).elim

-- Sketch: A stopped iteration either exhausted the budget (so the residual
-- vanishes by geometric contraction) or has no positive residual. Both cases
-- give saturation; increase the accumulated accuracy charge to Nη.
theorem finish (ha : IterationInv G c cuts s t θ η a)
    (hθ : 0 < θ) (hδ0 : 0 < δ) (hδ : ∀ e, 0 < c e → δ ≤ c e) (hη : 0 ≤ η)
    {N : ℕ} (hN : iterationBudget c θ δ ≤ N) (hcount : a.count ≤ N)
    (hdone : ¬ iterationMore G c θ N a) : IterationSuccess G c cuts s t θ η N a := by
  have hz : a.remaining G c θ = 0 := by
    by_cases hp : 0 < a.remaining G c θ
    · have he : N ≤ a.count := by
        by_contra hlt
        exact hdone ⟨by omega, hp⟩
      exact ha.zero_at_budget hθ hδ0 hδ (hN.trans he)
    · exact le_antisymm (le_of_not_gt hp) (residual_nonneg G
        (residualBox_valid G ha.feasible a.cut θ) a.cut)
  refine ⟨ha.source, ha.sink, ha.feasible, residualBox_saturation G ha.feasible a.cut hθ.le hz,
    ?_, hcount, ha.value_nonneg⟩
  intro C hC
  exact accurate_mono G (ha.accurate C hC) (fun e => (abs_nonneg _).trans (ha.feasible e))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount) hη)

end IterationInv
end BlockFlow.Approx.Fair
