import BlockFlow.Ipm.Nonlinear.Cap.SelectionBase
import BlockFlow.Ipm.Nonlinear.Refine.Budget

/-!
# Magnitude of the total block selection rate

Paper §5.2. The sum of the block rates has no block-width factor,
because the absolute mass of each price column is at most one.
The suffix of the top-level leaf weights is exactly this sum.
-/

namespace BlockFlow.Ipm.Nonlinear.Cap

open BlockFlow.Rbcd SaddleSystem BlockFlow.Rbcd.Budget Finset

-- Sketch: The three families of leaves have nonnegative weights.
theorem leaf_nonneg (S : SaddleSystem) (r v) : ∀ l, 0 ≤ S.leafWeight r v l := by
  intro l
  refine Fin.addCases (motive := fun l => 0 ≤ S.leafWeight r v l) ?_ ?_ l
  · intro t
    simp only [leafWeight, Fin.addCases_left]
    refine Fin.addCases (motive := fun t => (0 : ℝ) ≤ Fin.addCases (S.priceRate r v)
      (fun i => 200*(S.bCoef r i + ∑ c with S.blk c = i, |S.F 0 c|)) t) ?_ ?_ t
    · intro j
      simp only [Fin.addCases_left]
      exact priceRate_nonneg_gen S r v j
    · intro i
      simp only [Fin.addCases_right]
      exact mul_nonneg (by norm_num) (add_nonneg (bCoef_nonneg_gen S r i)
        (sum_nonneg fun _ _ => abs_nonneg _))
  · intro j
    simp only [leafWeight, Fin.addCases_right]
    unfold colTotal
    exact mul_nonneg (mul_nonneg (by norm_num) (aCoef_nonneg_gen S v j))
      (sum_nonneg fun i _ => mBlock_nonneg_gen S i j)

-- Sketch: Expand the three sums and exchange the block-column sums.
theorem suffix_rate (S : SaddleSystem) (r v) :
    (∑ l, S.leafWeight r v l) - (∑ l with l.val < S.p, S.leafWeight r v l) =
      ∑ i, S.blockRate r v i := by
  have hall : (∑ l, S.leafWeight r v l) =
      (∑ j, S.priceRate r v j) +
      (∑ i, 200*(S.bCoef r i + ∑ c with S.blk c = i, |S.F 0 c|)) +
      ∑ j, 200 * S.aCoef v j * S.colTotal j := by
    unfold leafWeight
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
  have hpre : (∑ l with l.val < S.p, S.leafWeight r v l) = ∑ j, S.priceRate r v j := by
    rw [sum_filter, Fin.sum_univ_add]
    have hright : (∑ j : Fin S.p, if (Fin.natAdd (S.p+S.q) j).val < S.p then
        S.leafWeight r v (Fin.natAdd (S.p+S.q) j) else 0) = 0 := by
      apply sum_eq_zero
      intro j _
      rw [if_neg (by simp <;> omega)]
    rw [hright, add_zero, Fin.sum_univ_add]
    have hblock : (∑ i : Fin S.q, if (Fin.castAdd S.p (Fin.natAdd S.p i)).val < S.p then
        S.leafWeight r v (Fin.castAdd S.p (Fin.natAdd S.p i)) else 0) = 0 := by
      apply sum_eq_zero
      intro i _
      rw [if_neg (by simp)]
    rw [hblock, add_zero]
    apply sum_congr rfl
    intro j _
    simp [leafWeight, j.isLt]
  have hcol : (∑ j : Fin S.p, 200 * S.aCoef v j * S.colTotal j) =
      ∑ i : Fin S.q, 200 * (∑ j, S.mBlock i j * S.aCoef v j) := by
    unfold colTotal
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [hall, hpre, hcol]
  unfold blockRate
  simp only [mul_add, sum_add_distrib]
  ring

-- Sketch: Partition the primal coordinates by their block index
-- and use the absolute column-sum bound.
theorem sum_blockRate_le (S : SaddleSystem) (r v) :
    ∑ i, S.blockRate r v i ≤
      200 * ((S.N : ℝ) + S.p + (∑ c, |r c|) + (∑ j, |v j|) + ∑ c, |S.F 0 c|) := by
  have hb : ∑ i, S.bCoef r i = (S.N : ℝ) + ∑ c, |r c| := by
    unfold bCoef
    rw [sum_add_distrib]
    congr 1
    · have hcard : ∀ i : Fin S.q, ((univ.filter fun c => S.blk c = i).card : ℝ) =
          ∑ c : Fin S.N, if S.blk c = i then (1 : ℝ) else 0 := by
        intro i
        rw [← sum_filter]
        simp
      simp_rw [hcard]
      rw [sum_comm]
      simp
    · rw [← Finset.sum_fiberwise univ S.blk (fun c => |r c|)]
  have hf : (∑ i, ∑ c with S.blk c = i, |S.F 0 c|) = ∑ c, |S.F 0 c| := by
    rw [← Finset.sum_fiberwise univ S.blk (fun c => |S.F 0 c|)]
  have hc (j : Fin S.p) : ∑ i, S.mBlock i j ≤ 1 := by
    unfold mBlock
    rw [Finset.sum_fiberwise univ S.blk (fun c => |S.M c j|)]
    exact S.col_sum j
  have hma : (∑ i, ∑ j, S.mBlock i j * S.aCoef v j) ≤ (S.p : ℝ) + ∑ j, |v j| := by
    rw [sum_comm]
    calc
      _ = ∑ j, (∑ i, S.mBlock i j) * S.aCoef v j := by simp only [sum_mul]
      _ ≤ ∑ j, 1*S.aCoef v j :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) (aCoef_nonneg_gen S v j)
      _ = _ := by simp [aCoef, sum_add_distrib]
  unfold blockRate
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, hb, hf]
  linarith

-- Sketch: Initial bounds the dimensions and F(0) by U each.
-- The live norm contributes at most 260U, hence 262U in total.
theorem sum_blockRate_budget {S : SaddleSystem} {rs vs} {U : ℝ}
    (hu : Initial S rs vs U) {r v} (hreg : (∑ c, |r c|)+∑ j, |v j| < cutoff U) :
    ∑ i, S.blockRate r v i ≤ 52400*U := by
  have h := sum_blockRate_le S r v
  unfold cutoff at hreg
  linarith only [h, hu.dim, hu.primal, hreg]

end BlockFlow.Ipm.Nonlinear.Cap
