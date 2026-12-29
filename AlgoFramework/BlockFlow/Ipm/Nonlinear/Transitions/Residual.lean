import BlockFlow.Ipm.LoopState

/-! # Residual and objective changes at a fixed approximate point

The three stage updates preserve the nonlinear gradient evaluated
at the same loads. A penalty decrease subtracts the corresponding
linear coefficients from the residual. Doubling τ and the prices
leaves an additional reciprocal-barrier term. None of these bounds
requires the point to lie on the exact slice.
-/
namespace BlockFlow.Ipm.Nonlinear.Transitions

open BlockFlow Finset
variable {I : BlockInstance}

-- Sketch: The cost and reciprocal-barrier terms cancel coordinatewise.
theorem penalty_residual_eq (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage)
    (X : I.Coord → ℝ) (y : I.Row → ℝ) (c' : I.Coord → ℝ) (i : I.Coord) :
    I.residual gC ⟨st.tau, c'⟩ X y i = I.residual gC st X y i - (st.c i - c' i) := by
  rcases i with e | e | j <;> simp [BlockInstance.residual, BlockInstance.gradPsi] <;> ring

-- Sketch: The weighted triangle inequality charges the removed
-- penalty. Its absolute value equals itself on positive points.
theorem penalty_residual (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage)
    {X : I.Coord → ℝ} (hX : I.Pos X) (y : I.Row → ℝ) (c' : I.Coord → ℝ)
    (hc' : ∀ i, c' i ≤ st.c i) :
    I.weightedResidual gC ⟨st.tau, c'⟩ X y ≤ I.weightedResidual gC st X y +
      ∑ i, (st.c i - c' i) * X i := by
  unfold BlockInstance.weightedResidual
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [penalty_residual_eq, mul_sub]
  calc
    _ ≤ |X i * I.residual gC st X y i| + |X i * (st.c i - c' i)| := abs_sub _ _
    _ = _ := by
      rw [abs_of_nonneg (mul_nonneg (hX i).le (sub_nonneg.mpr (hc' i))),
        mul_comm (X i) (st.c i - c' i)]

-- Sketch: For equal τ, only the nonnegative linear term changes.
theorem penalty_objective (st : I.Stage) {X : I.Coord → ℝ} (hX : I.Pos X)
    (c' : I.Coord → ℝ) (hc' : ∀ i, c' i ≤ st.c i) :
    I.Gval ⟨st.tau, c'⟩ X ≤ I.Gval st X := by
  unfold BlockInstance.Gval
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  exact mul_le_mul_of_nonneg_right (hc' i) (hX i).le

-- Sketch: For a halving, the removed penalty is half the old one.
theorem halve_residual (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage)
    {X : I.Coord → ℝ} (hX : I.Pos X) (y : I.Row → ℝ) (hc : ∀ i, 0 ≤ st.c i) :
    I.weightedResidual gC ⟨st.tau, fun i => st.c i / 2⟩ X y ≤
      I.weightedResidual gC st X y + (∑ i, st.c i * X i) / 2 := by
  have h := penalty_residual gC st hX y (fun i => st.c i / 2) (fun i => by linarith [hc i])
  have he : (∑ i, (st.c i - st.c i / 2) * X i) = (∑ i, st.c i * X i) / 2 := by
    rw [sum_div]
    exact sum_congr rfl fun i _ => by ring
  rwa [he] at h

-- Sketch: Dropping c removes its entire pairing with X.
theorem drop_residual (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage)
    {X : I.Coord → ℝ} (hX : I.Pos X) (y : I.Row → ℝ) (hc : ∀ i, 0 ≤ st.c i) :
    I.weightedResidual gC ⟨st.tau, fun _ => 0⟩ X y ≤
      I.weightedResidual gC st X y + ∑ i, st.c i * X i := by
  simpa only [sub_zero] using penalty_residual gC st hX y (fun _ => 0) hc

-- Sketch: The transpose is linear in prices. With zero penalty,
-- every nonlinear cost-derivative term doubles, as do the prices;
-- the barrier's single reciprocal remains.
theorem double_residual_eq (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage)
    (hc : ∀ i, st.c i = 0) (X : I.Coord → ℝ) (y : I.Row → ℝ) (i : I.Coord) :
    I.residual gC ⟨2 * st.tau, fun _ => 0⟩ X (fun r => 2 * y r) i =
      2 * I.residual gC st X y i + I.mult i / X i := by
  rcases i with e | e | j <;>
    simp [BlockInstance.residual, BlockInstance.gradPsi, BlockInstance.AT,
      BlockInstance.mult, hc] <;> ring

-- Sketch: Multiplying the additional reciprocal by X gives the
-- multiplicity. Sum the triangle inequality and the multiplicities.
theorem double_residual (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage)
    (hc : ∀ i, st.c i = 0) {X : I.Coord → ℝ} (hX : I.Pos X) (y : I.Row → ℝ) :
    I.weightedResidual gC ⟨2 * st.tau, fun _ => 0⟩ X (fun r => 2 * y r) ≤
      2 * I.weightedResidual gC st X y + I.nu := by
  unfold BlockInstance.weightedResidual
  rw [mul_sum, ← I.sum_mult, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [double_residual_eq gC st hc, mul_add]
  refine (abs_add_le _ _).trans_eq ?_
  have h1 : X i * (2 * I.residual gC st X y i) = 2 * (X i * I.residual gC st X y i) := by ring
  have h2 : X i * (I.mult i / X i) = I.mult i := by field_simp [ne_of_gt (hX i)]
  rw [h1, h2, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos (I.mult_pos i)]

-- Sketch: In the objective phase all penalty terms vanish.
theorem double_objective (st : I.Stage) (hc : ∀ i, st.c i = 0) (X : I.Coord → ℝ) :
    I.Gval ⟨2 * st.tau, fun _ => 0⟩ X = 2 * I.Gval st X := by
  unfold BlockInstance.Gval
  simp only [hc, zero_mul, sum_const_zero, add_zero]
  ring

end BlockFlow.Ipm.Nonlinear.Transitions
