import BlockFlow.Ipm.Nonlinear.Local.Growth
import BlockFlow.Ipm.Scalar

/-! # Relative modulus for the barrier gradient

The multiplicative perturbation is measured at the solution. Scaling
each gradient component by the same coordinate avoids any global bound
on the Hessian near zero.
-/
namespace BlockFlow.Ipm.Nonlinear.Local

open Gen.Curvature Finset Saddle

variable {I : BlockInstance} {L A η : ℝ} {st : I.Stage} {Z W : I.Coord → ℝ}

-- Sketch: The relative movement of the reciprocal is at most twice
-- the relative movement of the coordinate when η ≤ 1/2.
private theorem reciprocal {w z k M : ℝ} (hz : 0 < z) (hk : 0 ≤ k) (hm : k ≤ M)
    (he : 0 ≤ η) (hsmall : 2 * η ≤ 1) (h : |w - z| ≤ η * z) :
    |z * (k / z - k / w)| ≤ 2 * M * η := by
  have hhalf : z ≤ 2 * w := by
    linarith only [(abs_le.mp h).1, mul_le_mul_of_nonneg_right hsmall hz.le]
  have hw : 0 < w := by linarith
  rw [show z * (k / z - k / w) = k * (w - z) / w by field_simp,
    abs_div, abs_mul, abs_of_nonneg hk, abs_of_pos hw, div_le_iff₀ hw]
  calc
    _ ≤ M * (η * (2 * w)) :=
      mul_le_mul hm (h.trans (mul_le_mul_of_nonneg_left hhalf he))
        (abs_nonneg _) (hk.trans hm)
    _ = _ := by ring

noncomputable def modulus (I : BlockInstance) (L A : ℝ) :=
  2 * (I.m + 1 : ℝ) + 576 * L ^ 2 * A

-- Sketch: Separate the barrier contribution from the load coordinates.
-- The relative gradient bound applies simultaneously to all loads.
theorem gradient (hc : CurvatureBound L I.totalCost) (ht : 0 ≤ st.tau)
    (hz : I.Pos Z) (hw : I.Pos W) (ha : st.tau * I.totalCost (I.loadOf Z) ≤ A)
    (he : 0 ≤ η) (hsmall : 24 * L * η ≤ 1) (h : ∀ i, |W i - Z i| ≤ η * Z i)
    (i : I.Coord) :
    |Z i * (I.gradPsi (costGrad I.totalCost) st W i -
      I.gradPsi (costGrad I.totalCost) st Z i)| ≤ modulus I L A * η := by
  have hzp : I.loadOf Z ∈ posOrthant := fun j => hz (.inr (.inr j))
  have hwp : I.loadOf W ∈ posOrthant := fun j => hw (.inr (.inr j))
  have hA := (mul_nonneg ht (hc.2.2.1 _ hzp)).trans ha
  have hb := reciprocal (hz i) (I.mult_pos i).le (mult_bounds i).2 he
    (by nlinarith [hc.1]) (h i)
  unfold modulus
  rw [add_mul]
  have h0 : 0 ≤ 576 * L ^ 2 * A * η := by positivity
  rcases i with e | e | j
  · simp only [BlockInstance.gradPsi, sub_sub_sub_cancel_left]
    exact hb.trans (le_add_of_nonneg_right h0)
  · simp only [BlockInstance.gradPsi, sub_sub_sub_cancel_left]
    exact hb.trans (le_add_of_nonneg_right h0)
  · let g := costGrad I.totalCost
    have hg : |I.loadOf Z j * (g (I.loadOf W) j - g (I.loadOf Z) j)| ≤
        576 * L ^ 2 * η * I.totalCost (I.loadOf Z) :=
      (single_le_sum (f := fun k => |I.loadOf Z k * (g (I.loadOf W) k - g (I.loadOf Z) k)|)
        (fun _ _ => abs_nonneg _) (mem_univ j)).trans
          (Exit.relative_gradient hc hzp hwp he hsmall (fun k => h (.inr (.inr k))))
    let i : I.Coord := .inr (.inr j)
    have hv : |st.tau * (Z i * (g (I.loadOf W) j - g (I.loadOf Z) j))| ≤
        576 * L ^ 2 * A * η := by
      rw [abs_mul, abs_of_nonneg ht]
      exact (mul_le_mul_of_nonneg_left hg ht).trans (by
        linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ 576 * L ^ 2 * η by positivity)])
    refine le_trans ?_ (add_le_add hb hv)
    refine le_trans ?_ (abs_add_le _ _)
    apply le_of_eq
    congr 1
    simp only [BlockInstance.gradPsi, BlockInstance.mult, i, g]
    ring

end BlockFlow.Ipm.Nonlinear.Local
