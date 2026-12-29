import BlockFlow.Approx.Level.Depth
import BlockFlow.Approx.Repair.Cut
import BlockFlow.Approx.Repair.Degree

/-!
# L10: exact split-degree accounting and volume decrease

LRW §5.4, Claim 5.13. The two children each gain at most one
copy of the new boundary in their degree weighting. A recursive
child loses at least a 1/(6T) fraction of the parent volume before
the extra boundary charge.
-/

namespace BlockFlow.Approx.Level

open BlockFlow.Gen.CutCoords BlockFlow.Approx.Repair Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

-- Sketch: Outside U in A the split degree is exactly the outer source.
theorem split_sum_right (A U : Finset (Fin n)) :
    ∑ v ∈ A \ U, splitDegree G c A U v = G.boundary (indCap G c A) U := by
  rw [← outer_sum_boundary, cutDemand]
  simp_rw [outer_eq_splitDegree]
  rw [sum_ite]
  simp [show A.filter (fun v => v ∉ U) = A \ U by ext; simp]

-- Sketch: The unit split flow transports exactly the left incidence
-- to the right incidence, so their totals coincide by conservation.
theorem split_sum_left {A U : Finset (Fin n)} (hUA : U ⊆ A) :
    ∑ v ∈ U, splitDegree G c A U v = G.boundary (indCap G c A) U := by
  have hzero : ∑ v ∈ A, G.inflow (splitFlow G c A U) v = 0 := by
    rw [← G.sum_inflow (splitFlow G c A U)]
    apply sum_subset (subset_univ _)
    intro v _ hv
    rw [splitFlow_inflow, outer_eq_splitDegree, splitDegree_outside G c A U hv]
    simp
  simp_rw [splitFlow_inflow] at hzero
  rw [sum_sub_distrib, ← mul_sum, ← sum_sdiff hUA (f := splitDegree G c A U),
      split_sum_right] at hzero
  have he : ∑ v ∈ A, outer G c A U v = G.boundary (indCap G c A) U :=
    outer_sum_boundary _ _ _ _
  linarith

variable {G c}

-- Sketch: Sum the pointwise degree bound over the child. Each side
-- contributes its exact incidence count.
theorem child_volume (p : Params G c) {A U B : Finset (Fin n)}
    (hUA : U ⊆ A) (hB : B = U ∨ B = A \ U) :
    (p.game B).volume B ≤ (p.game A).volume B + G.boundary (indCap G c A) U := by
  have hsum : ∑ v ∈ B, splitDegree G c A U v = G.boundary (indCap G c A) U := by
    rcases hB with rfl | rfl
    · exact split_sum_left G c hUA
    · exact split_sum_right G c A U
  rw [← hsum]
  unfold CMGContext.volume cutDemand
  rw [← sum_add_distrib]
  exact sum_le_sum fun v hv => (child_weight_le G c (fun e => (p.pos e).le) p.top
    hUA hB v).trans (le_of_eq (if_pos hv))

-- Sketch: The lost mass pays for both the boundary and the decrease.
theorem child_decrease (p : Params G c) {A U B : Finset (Fin n)}
    (hUA : U ⊆ A) (hB : B = U ∨ B = A \ U)
    (hbd : G.boundary (indCap G c A) U ≤ p.φ * (p.game A).volume A)
    (hsmall : (p.game A).volume B ≤ (1 - 2 * p.loss) * (p.game A).volume A) :
    (p.game B).volume B ≤ (1 - p.loss) * (p.game A).volume A := by
  refine (child_volume p hUA hB).trans ?_
  have hs := mul_le_mul_of_nonneg_right p.φ_le_loss ((p.game A).volume_nonneg A)
  linarith

end BlockFlow.Approx.Level
