import BlockFlow.Rbcd.TwoLevel

/-! A sampling-only saddle system for rounded static magnitudes. It
reuses the original two-level selection law, with the precise magnitude
rounding premise. Static coefficients can be truncated toward zero so
no new support or rate mass is introduced. -/

namespace BlockFlow.Rbcd.SaddleSystem
open BlockFlow Finset

variable {S : SaddleSystem}

structure SamplingMagnitudes (S : SaddleSystem) where
  matrix : Fin S.N → Fin S.p → ℝ
  offset : Fin S.p → ℝ
  primal : Fin S.N → ℝ
  matrix_nonneg : ∀ c j, 0 ≤ matrix c j
  matrix_le : ∀ c j, matrix c j ≤ |S.M c j|
  offset_nonneg : ∀ j, 0 ≤ offset j
  offset_le : ∀ j, offset j ≤ |S.g j|
  primal_nonneg : ∀ c, 0 ≤ primal c
  primal_le : ∀ c, primal c ≤ |S.F 0 c|

namespace SamplingMagnitudes

/-- The sampler depends only on the absolute magnitudes of static
coefficients. This proof-only system retains exactly the original block
map; its constant primal function makes the irrelevant monotonicity
obligation immediate. -/
abbrev system (a : SamplingMagnitudes S) : SaddleSystem where
  N := S.N
  p := S.p
  q := S.q
  blk := S.blk
  M := a.matrix
  g := a.offset
  mu := S.mu
  F := fun _ => a.primal
  lo := S.lo
  mu_pos := S.mu_pos
  mu_le_one := S.mu_le_one
  col_sum := fun j => (sum_le_sum fun c _ => by
    rw [abs_of_nonneg (a.matrix_nonneg c j)]
    exact a.matrix_le c j).trans (S.col_sum j)
  lo_neg := S.lo_neg
  F_local := by intros; rfl
  F_mono := by intros; simp

/-- Absolute errors in truncating the static data, in real units. -/
structure Accurate (a : SamplingMagnitudes S) (e : ℝ) : Prop where
  matrix : ∀ c j, |S.M c j| - a.matrix c j ≤ e
  offset : ∀ j, |S.g j| - a.offset j ≤ e
  primal : ∀ c, |S.F 0 c| - a.primal c ≤ e

theorem mBlock_le (a : SamplingMagnitudes S) (i : Fin S.q) (j : Fin S.p) :
    a.system.mBlock i j ≤ S.mBlock i j := by
  unfold system SaddleSystem.mBlock
  dsimp
  exact sum_le_sum fun c _ => by
    rw [abs_of_nonneg (a.matrix_nonneg c j)]
    exact a.matrix_le c j

/-- Truncation cannot create block-column incidences. -/
theorem support_le (a : SamplingMagnitudes S) (i : Fin S.q) :
    (univ.filter fun j => a.system.mBlock i j ≠ 0).card ≤
      (univ.filter fun j => S.mBlock i j ≠ 0).card := by
  classical
  apply card_le_card
  intro j hj
  have hgoal : S.mBlock i j ≠ 0 := by
    intro hz
    apply (mem_filter.mp hj).2
    exact le_antisymm ((a.mBlock_le i j).trans_eq hz) (by
      unfold SaddleSystem.mBlock
      positivity)
  exact mem_filter.mpr ⟨mem_univ _,hgoal⟩

theorem priceRate_le (a : SamplingMagnitudes S) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (j : Fin S.p) : a.system.priceRate r v j ≤ S.priceRate r v j := by
  unfold SaddleSystem.priceRate
  change 200 * (S.aCoef v j + |a.offset j| + ∑ i, a.system.mBlock i j * S.bCoef r i) ≤ _
  rw [abs_of_nonneg (a.offset_nonneg j)]
  have hsum : ∑ i, a.system.mBlock i j * S.bCoef r i ≤ ∑ i, S.mBlock i j * S.bCoef r i :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (a.mBlock_le i j) (by
      unfold SaddleSystem.bCoef; positivity)
  linarith [a.offset_le j]

theorem blockRate_le (a : SamplingMagnitudes S) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (i : Fin S.q) : a.system.blockRate r v i ≤ S.blockRate r v i := by
  unfold SaddleSystem.blockRate
  change 200 * (S.bCoef r i + ∑ c with S.blk c = i, |a.primal c| +
    ∑ j, a.system.mBlock i j * S.aCoef v j) ≤ _
  have hp : ∑ c with S.blk c = i, |a.primal c| ≤ ∑ c with S.blk c = i, |S.F 0 c| :=
    sum_le_sum fun c _ => by rw [abs_of_nonneg (a.primal_nonneg c)]; exact a.primal_le c
  have hh : ∑ j, a.system.mBlock i j * S.aCoef v j ≤ ∑ j, S.mBlock i j * S.aCoef v j :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (a.mBlock_le i j) (by
      unfold SaddleSystem.aCoef; positivity)
  linarith

theorem totalRate_le (a : SamplingMagnitudes S) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) :
    a.system.totalRate r v ≤ S.totalRate r v :=
  add_le_add (sum_le_sum fun j _ => a.priceRate_le r v j)
    (sum_le_sum fun i _ => a.blockRate_le r v i)

theorem optWeight_price (a : SamplingMagnitudes S) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (j : Fin S.p) : a.system.optWeight r v (Fin.castAdd S.q j) = a.system.priceRate r v j := by
  change a.system.optWeight r v (Fin.castAdd a.system.q j) = _
  simp only [SaddleSystem.optWeight,Fin.addCases_left]

theorem optWeight_block (a : SamplingMagnitudes S) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (i : Fin S.q) : a.system.optWeight r v (Fin.natAdd S.p i) = a.system.blockRate r v i := by
  change a.system.optWeight r v (Fin.natAdd a.system.p i) = _
  simp only [SaddleSystem.optWeight,Fin.addCases_right]

theorem optWeight_le (a : SamplingMagnitudes S) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (k : Fin (S.p + S.q)) : a.system.optWeight r v k ≤ S.optWeight r v k := by
  refine Fin.addCases (motive := fun k => a.system.optWeight r v k ≤ S.optWeight r v k) ?_ ?_ k
  · intro j
    change a.system.optWeight r v (Fin.castAdd S.q j) ≤ S.optWeight r v (Fin.castAdd S.q j)
    rw [a.optWeight_price]
    simpa only [SaddleSystem.optWeight,Fin.addCases_left] using a.priceRate_le r v j
  · intro i
    change a.system.optWeight r v (Fin.natAdd S.p i) ≤ S.optWeight r v (Fin.natAdd S.p i)
    rw [a.optWeight_block]
    simpa only [SaddleSystem.optWeight,Fin.addCases_right] using a.blockRate_le r v i

end SamplingMagnitudes
end BlockFlow.Rbcd.SaddleSystem
