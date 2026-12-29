import BlockFlow.Ipm.Nonlinear.Sparse.Bounds.Dimensions

/-! # Common size for a guarded sparse trial

The expensive local response contributes the edge count times
the squared block width and its response fee. Full boundary
scans also visit declared empty blocks, each with its fixed
oracle charge. The mass includes exactly those linear terms.
-/
namespace BlockFlow.Ipm.Nonlinear.Sparse.Bounds

open Raw

/-- Size of the sparse numerical arithmetic at a given local
oracle allowance T, including the declared block records. -/
def mass (I : BlockInstance) (T : ℕ) : ℕ :=
  I.m * (width I)^2 * ((width I)^2+T) + I.K*(1+T)

variable (I : BlockInstance) (T : ℕ)

theorem width_pos_nat : 0 < width I := by
  exact zero_lt_one.trans_le (le_max_left _ _)

theorem width_sq_ge : width I ≤ (width I)^2 := by
  rw [pow_two]
  exact Nat.le_mul_of_pos_right _ (width_pos_nat I)

theorem main_le_mass : I.m*(width I)^2*((width I)^2+T) ≤ mass I T :=
  Nat.le_add_right _ _

theorem width_le_mass : I.m*width I ≤ mass I T := calc
  _ ≤ I.m*(width I)^2 := Nat.mul_le_mul_left _ (width_sq_ge I)
  _ ≤ I.m*(width I)^2*((width I)^2+T) := Nat.le_mul_of_pos_right _ (by positivity [width_pos_nat I])
  _ ≤ _ := main_le_mass I T

theorem edges_le_mass : I.m ≤ mass I T :=
  (Nat.le_mul_of_pos_right _ (width_pos_nat I)).trans (width_le_mass I T)

theorem blocks_le_mass : I.K ≤ mass I T :=
  (Nat.le_mul_of_pos_right _ (by omega : 0 < 1+T)).trans (Nat.le_add_left _ _)

theorem sizeFee_le_mass :
    (I.m+I.K)*(1+T) ≤ mass I T := by
  have hk : 1 ≤ (width I)^2 := Nat.succ_le_of_lt (pow_pos (width_pos_nat I) _)
  unfold mass
  rw [Nat.add_mul]
  apply Nat.add_le_add_right
  calc
    _ ≤ I.m*((width I)^2+T) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by
      rw [Nat.mul_assoc, Nat.mul_left_comm I.m (width I ^ 2)]
      exact Nat.le_mul_of_pos_left _ (by positivity [width_pos_nat I])

end BlockFlow.Ipm.Nonlinear.Sparse.Bounds
