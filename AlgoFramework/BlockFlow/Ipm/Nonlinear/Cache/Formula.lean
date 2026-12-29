import BlockFlow.Ipm.Nonlinear.Cache.Data

/-!
# Compressed block update identities

The vector response changes all coordinates of one block. Its
aggregate change to a price is the sum of the contributions of
all changed coordinates in that block. The b_i-dependent column
cache then changes by a single aggregate magnitude times Δb_i.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache

open BlockFlow.Rbcd SaddleSystem Finset

variable (S : SaddleSystem)

/-- The contribution accumulated at a price from one block response. -/
def delta (r w : Fin S.N → ℝ) (i : Fin S.q) (j : Fin S.p) : ℝ :=
  ∑ c with S.blk c = i, S.M c j * (w c - r c)

/-- Change in the block one-norm (hence in b_i). -/
def deltaB (r w : Fin S.N → ℝ) (i : Fin S.q) : ℝ :=
  ∑ c with S.blk c = i, (|w c| - |r c|)

/-- The dynamic column term in the price rate. -/
def colB (r : Fin S.N → ℝ) (j : Fin S.p) : ℝ := ∑ i, S.mBlock i j * S.bCoef r i

-- Sketch: Subtract the two matrix products. The summands outside the
-- changed block are zero.
theorem MT_update {r w : Fin S.N → ℝ} {i : Fin S.q}
    (hoff : ∀ c, S.blk c ≠ i → w c = r c) (j : Fin S.p) :
    S.MT w j = S.MT r j + delta S r w i j := by
  unfold MT delta
  have hsum : (∑ c with S.blk c = i, S.M c j * (w c - r c)) =
      ∑ c, S.M c j * (w c - r c) := by
    apply sum_subset (filter_subset _ _) _
    intro c _ hc
    have hci : S.blk c ≠ i := by
      intro he
      exact hc (mem_filter.mpr ⟨mem_univ _, he⟩)
    simp [hoff c hci]
  rw [hsum]
  have heq : ∑ c, S.M c j * (w c - r c) =
      (∑ c, S.M c j * w c) - ∑ c, S.M c j * r c := by
    simp_rw [mul_sub, sum_sub_distrib]
  rw [heq]
  ring

-- Sketch: Only the selected block changes its b_i value.
theorem bCoef_update {r w : Fin S.N → ℝ} {i : Fin S.q}
    (hoff : ∀ c, S.blk c ≠ i → w c = r c) (l : Fin S.q) :
    S.bCoef w l = S.bCoef r l + if l = i then deltaB S r w i else 0 := by
  unfold bCoef deltaB
  by_cases hli : l = i
  · subst l
    rw [if_pos rfl, sum_sub_distrib]
    ring
  · rw [if_neg hli, add_zero]
    congr 1
    apply sum_congr rfl
    intro c hc
    rw [hoff c ((mem_filter.mp hc).2.trans_ne hli)]

-- Sketch: Replace the unique changed block contribution to each column.
theorem colB_update {r w : Fin S.N → ℝ} {i : Fin S.q}
    (hoff : ∀ c, S.blk c ≠ i → w c = r c) (j : Fin S.p) :
    colB S w j = colB S r j + S.mBlock i j * deltaB S r w i := by
  unfold colB
  simp_rw [bCoef_update S hoff, mul_add, sum_add_distrib]
  congr 1
  rw [sum_eq_single i]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

-- Sketch: Zero aggregate column mass forces each entry of that column
-- on the block to vanish. Consequently the accumulated change is zero.
theorem delta_zero {r w : Fin S.N → ℝ} {i : Fin S.q} {j : Fin S.p}
    (h : S.mBlock i j = 0) : delta S r w i j = 0 := by
  unfold delta
  apply sum_eq_zero
  intro c hc
  have habs : |S.M c j| ≤ S.mBlock i j := by
    unfold mBlock
    exact single_le_sum (f := fun c => |S.M c j|) (fun _ _ => abs_nonneg _) hc
  rw [h] at habs
  have hz : S.M c j = 0 := abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
  simp [hz]

-- Sketch: The primal change is supported on exactly the selected block,
-- so the corrected price reads the accumulated single-block delta.
theorem block_price_update {r w : Fin S.N → ℝ} {v : Fin S.p → ℝ} {i : Fin S.q}
    (hoff : ∀ c, S.blk c ≠ i → w c = r c) (j : Fin S.p) :
    (S.blockStep r v i w).2 j =
      BlockFlow.Hinv (BlockFlow.H (v j) - delta S r w i j / S.blockRate r v i) := by
  have hsum : (∑ c with S.blk c = i, S.M c j * (w c - r c)) =
      ∑ c, S.M c j * (w c - r c) := by
    apply sum_subset (filter_subset _ _) _
    intro c _ hc
    have hci : S.blk c ≠ i := by
      intro he
      exact hc (mem_filter.mpr ⟨mem_univ _, he⟩)
    simp [hoff c hci]
  unfold blockStep delta
  rw [hsum]

-- Sketch: When the block does not touch a price, the correction is
-- zero, even for an empty block with a zero rate.
theorem block_price_unchanged {r w : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    {i : Fin S.q} {j : Fin S.p}
    (hoff : ∀ c, S.blk c ≠ i → w c = r c) (hj : S.mBlock i j = 0) :
    (S.blockStep r v i w).2 j = v j := by
  rw [block_price_update S hoff j, delta_zero S hj, zero_div, sub_zero, BlockFlow.Hinv_H]

-- Sketch: The total primal norm changes by the sum of the absolute
-- coordinate changes in the block.
theorem primal_norm_update {r w : Fin S.N → ℝ} {i : Fin S.q}
    (hoff : ∀ c, S.blk c ≠ i → w c = r c) :
    ∑ c, |w c| = (∑ c, |r c|) + deltaB S r w i := by
  unfold deltaB
  have hsum : (∑ c with S.blk c = i, (|w c| - |r c|)) =
      ∑ c, (|w c| - |r c|) := by
    apply sum_subset (filter_subset _ _) _
    intro c _ hc
    have hci : S.blk c ≠ i := by
      intro he
      exact hc (mem_filter.mpr ⟨mem_univ _, he⟩)
    simp [hoff c hci]
  rw [hsum, sum_sub_distrib]
  ring

-- Sketch: Price rates outside the aggregate block support remain
-- unchanged, since both their own price and their column cache do.
theorem block_priceRate_unchanged {r w : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    {i : Fin S.q} {j : Fin S.p}
    (hoff : ∀ c, S.blk c ≠ i → w c = r c) (hj : S.mBlock i j = 0) :
    S.priceRate w (S.blockStep r v i w).2 j = S.priceRate r v j := by
  have hcol := colB_update S hoff j
  rw [hj, zero_mul, add_zero] at hcol
  unfold priceRate aCoef
  rw [block_price_unchanged S hoff hj]
  exact congrArg (fun x => 200*(1 + |v j| + |S.g j| + x)) hcol

end BlockFlow.Ipm.Nonlinear.Cache
