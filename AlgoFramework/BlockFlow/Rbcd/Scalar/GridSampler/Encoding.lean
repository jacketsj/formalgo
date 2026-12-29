import BlockFlow.Rbcd.Scalar.GridSampler.Data
import Engine.FixedGridRound

/-! The closed-form choice of finite static sampler data. The same
signed truncations supply the arithmetic kernels; their magnitudes
are exactly the rounded sampling-only system's coefficients. -/

namespace BlockFlow.Rbcd.SaddleSystem.SamplingMagnitudes
open Engine.FixedGrid
variable {S : SaddleSystem}

noncomputable def ofGrid (S : SaddleSystem) (n : Nat) (hn : 0 < n) : SamplingMagnitudes S where
  matrix := fun c j => |value n (truncateReal n (S.M c j))|
  offset := fun j => |value n (truncateReal n (S.g j))|
  primal := fun c => |value n (truncateReal n (S.F 0 c))|
  matrix_nonneg := fun _ _ => abs_nonneg _
  matrix_le := fun c j => (truncateReal_bound hn (S.M c j)).1
  offset_nonneg := fun _ => abs_nonneg _
  offset_le := fun j => (truncateReal_bound hn (S.g j)).1
  primal_nonneg := fun _ => abs_nonneg _
  primal_le := fun c => (truncateReal_bound hn (S.F 0 c)).1

theorem ofGrid_accurate (S : SaddleSystem) {n : Nat} (hn : 0 < n) {q : ℝ}
    (h : 1 / (n : ℝ) ≤ q) : (ofGrid S n hn).Accurate q := by
  have he (x : ℝ) : |x| - |value n (truncateReal n x)| ≤ q := by
    refine (le_abs_self _).trans ((abs_abs_sub_abs_le_abs_sub _ _).trans ?_)
    rw [abs_sub_comm]
    exact (truncateReal_bound hn x).2.le.trans h
  exact ⟨fun c j => he (S.M c j),fun j => he (S.g j),fun c => he (S.F 0 c)⟩

end BlockFlow.Rbcd.SaddleSystem.SamplingMagnitudes
