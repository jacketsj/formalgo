import BlockFlow.Block.Center
import BlockFlow.Ipm.Driver.ExitPerturb

/-! # The nonlinear exit gap after balance correction

Separate changes in the vertex price differences, the edge flows, and
the block gradients. The gradient contribution is paid once per group,
weighted by its total capacity. No bound on the number of edges in a
group enters the estimate.
-/
namespace BlockFlow.BlockInstance

open Finset Ipm.Certificate Ipm.Driver Gen.Curvature

variable {I : BlockInstance} {g : Fin I.m → ℝ}

-- Sketch: Bound both products in the edge gap, using the same bound on
-- the change of the flow and of its slack.
private theorem gap_term {a b x y l u : ℝ} (h : l ≤ y ∧ y ≤ u) :
    max (b * (y-l)) (-(b * (u-y))) ≤ max (a * (x-l)) (-(a * (u-x))) +
      (|b-a| * (u-l) + |a| * |y-x|) := by
  have h₁ := product_perturb (a := x-l) (a' := y-l) (C := u-l)
    (g := a) (g' := b) (ηa := |y-x|) (by linarith) (by linarith) le_rfl le_rfl
    (by rw [sub_sub_sub_cancel_right])
  have h₂ := product_perturb (a := u-x) (a' := u-y) (C := u-l)
    (g := a) (g' := b) (ηa := |y-x|) (by linarith) (by linarith) le_rfl le_rfl
    (by rw [sub_sub_sub_cancel_left, abs_sub_comm])
  apply max_le
  · linarith only [(abs_le.mp h₁).2, le_max_left (a * (x-l)) (-(a * (u-x)))]
  · linarith only [(abs_le.mp h₂).1, le_max_right (a * (x-l)) (-(a * (u-x)))]

/-- Change due to price differences and flow movement at the old slope. -/
noncomputable def motion (I : BlockInstance) (f g : Fin I.m → ℝ) (p q : Fin I.n → ℝ) : ℝ :=
  ∑ e, (|I.G.grad q e - I.G.grad p e| * I.cap e +
    |reducedGrad I (costGrad I.totalCost) p f e| * |g e - f e|)

-- Sketch: Regroup the edge charges according to the partition.
private theorem regroup (v : Fin I.J → ℝ) :
    ∑ j, I.P I.cap j * v j = ∑ e, I.coeff e * I.cap e * v (I.group e) := by
  rw [← Finset.sum_fiberwise univ I.group (fun e => I.coeff e * I.cap e * v (I.group e))]
  refine sum_congr rfl fun j _ => ?_
  rw [P, sum_mul]
  exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]

-- Sketch: Subtract the two reduced gradients and use the triangle inequality.
private theorem slope_change (f g : Fin I.m → ℝ) (p q : Fin I.n → ℝ) (e : Fin I.m) :
    |reducedGrad I (costGrad I.totalCost) q g e - reducedGrad I (costGrad I.totalCost) p f e| ≤
      I.coeff e * |costGrad I.totalCost (I.load f) (I.group e) -
        costGrad I.totalCost (I.load g) (I.group e)| + |I.G.grad q e - I.G.grad p e| := by
  let d := costGrad I.totalCost (I.load f) (I.group e) -
    costGrad I.totalCost (I.load g) (I.group e)
  have he : reducedGrad I (costGrad I.totalCost) q g e -
      reducedGrad I (costGrad I.totalCost) p f e =
      -(I.coeff e * d + (I.G.grad q e - I.G.grad p e)) := by
    unfold reducedGrad d
    ring
  rw [he, abs_neg]
  exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (I.coeff_pos e)])

-- Sketch: Expand both gaps into edge maxima. Each gradient change is
-- multiplied by the edge capacity, so the total uses P applied to cap.
theorem gap_change (hg : I.Feasible g) (f : Fin I.m → ℝ) (p q : Fin I.n → ℝ) :
    I.objective g - I.lowerBound g q ≤ I.objective f - I.lowerBound f p +
      I.motion f g p q + ∑ j, I.P I.cap j *
        |costGrad I.totalCost (I.load f) j - costGrad I.totalCost (I.load g) j| := by
  unfold lowerBound motion
  rw [gap_eq_max_sum _ (⟨g,q⟩ : ExitResult I), gap_eq_max_sum _ (⟨f,p⟩ : ExitResult I),
    regroup, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  let a := reducedGrad I (costGrad I.totalCost) p f e
  let b := reducedGrad I (costGrad I.totalCost) q g e
  have h := gap_term (a := a) (b := b) (x := f e) (hg.1 e)
  have hs := mul_le_mul_of_nonneg_right (slope_change f g p q e)
    (show 0 ≤ I.cap e from sub_nonneg.mpr (I.lower_lt_upper e).le)
  apply h.trans
  dsimp only [a,b,cap] at *
  linarith only [hs]

end BlockFlow.BlockInstance
