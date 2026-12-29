import BlockFlow.Impl.Finite.RefineMargin
import BlockFlow.Ipm.GridTrim.LinearPerturb
import BlockFlow.Ipm.Transfer

/-!
# Transfer the refinement margins through finite point and price rounding

The stage remains exact and the finite primal point rounds downward.
A relative coordinate-error estimate controls linear progress and
the weighted residual. In addition, a weighted price-error estimate
bounds the change caused by the independently rounded prices.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow.Ipm BlockFlow.Ipm.Loop BlockFlow.Ipm.GridTrim BlockFlow.Gen.Curvature Finset

variable {I : BlockInstance}

/-- Changing prices at the same positive primal point adds at most
the weighted adjoint difference to the weighted residual. -/
-- Sketch: Split each residual into its old value and the adjoint
-- price difference, and sum the absolute-value triangle bounds.
theorem weightedResidual_price (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage)
    (X : I.Coord → ℝ) (y z : I.Row → ℝ) :
    I.weightedResidual gC st X z ≤ I.weightedResidual gC st X y +
      ∑ i, |X i * (I.AT y i - I.AT z i)| := by
  unfold BlockInstance.weightedResidual
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have he : X i * I.residual gC st X z i =
      X i * I.residual gC st X y i + X i * (I.AT y i-I.AT z i) := by
    unfold BlockInstance.residual
    ring
  rw [he]
  exact abs_add_le _ _

/-- The sparse adjoint amplifies a uniform price-coordinate error
by at most three unit coefficients and one original edge coefficient. -/
-- Sketch: Expand the three lifted coordinate cases and apply
-- the triangle inequality to their constant-length adjoint rows.
theorem adjoint_price_error {B e : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e)
    (hc : ∀ k, I.coeff k ≤ B) (y z : I.Row → ℝ)
    (hy : ∀ i, |y i-z i| ≤ e) :
    ∀ i, |I.AT y i-I.AT z i| ≤ (3+B)*e := by
  intro i
  rcases i with k | (k | j)
  · have heq : I.AT y (.inl k)-I.AT z (.inl k) =
      (y (.inl (I.G.head k))-z (.inl (I.G.head k))) -
        (y (.inl (I.G.tail k))-z (.inl (I.G.tail k))) +
        (y (.inr (.inl k))-z (.inr (.inl k))) -
        I.coeff k*(y (.inr (.inr (I.group k)))-z (.inr (.inr (I.group k)))) := by
      simp only [BlockInstance.AT]
      ring
    rw [heq]
    have h₁ := abs_sub_le (y (.inl (I.G.head k))-z (.inl (I.G.head k)))
      0 (y (.inl (I.G.tail k))-z (.inl (I.G.tail k)))
    simp only [sub_zero,zero_sub,abs_neg] at h₁
    have h₂ := abs_add_le
      ((y (.inl (I.G.head k))-z (.inl (I.G.head k))) -
        (y (.inl (I.G.tail k))-z (.inl (I.G.tail k))))
      (y (.inr (.inl k))-z (.inr (.inl k)))
    have h₃ := abs_sub_le
      ((y (.inl (I.G.head k))-z (.inl (I.G.head k))) -
        (y (.inl (I.G.tail k))-z (.inl (I.G.tail k))) +
        (y (.inr (.inl k))-z (.inr (.inl k))))
      0 (I.coeff k*(y (.inr (.inr (I.group k)))-z (.inr (.inr (I.group k)))))
    simp only [sub_zero,zero_sub,abs_neg] at h₃
    rw [abs_mul, abs_of_pos (I.coeff_pos k)] at h₃
    have hload := mul_le_mul (hc k) (hy (.inr (.inr (I.group k)))) (abs_nonneg _) hB
    linarith [hy (.inl (I.G.head k)), hy (.inl (I.G.tail k)), hy (.inr (.inl k))]
  · simp only [BlockInstance.AT]
    have h := hy (.inr (.inl k))
    nlinarith [mul_nonneg hB he]
  · simp only [BlockInstance.AT]
    have h := hy (.inr (.inr j))
    nlinarith [mul_nonneg hB he]

/-- Uniform primal bound and price error imply an explicit
weighted residual perturbation bound. -/
-- Sketch: Bound each coordinate by the sparse adjoint estimate
-- and sum over the lifted coordinate count.
theorem weighted_price_error {B e U : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e)
    (hU : 0 ≤ U) (hc : ∀ k, I.coeff k ≤ B)
    (X : I.Coord → ℝ) (hX : ∀ i, |X i| ≤ U) (y z : I.Row → ℝ)
    (hy : ∀ i, |y i-z i| ≤ e) :
    ∑ i, |X i * (I.AT y i-I.AT z i)| ≤
      (Fintype.card I.Coord:ℝ)*U*((3+B)*e) := by
  calc
    _ ≤ ∑ _ : I.Coord, U*((3+B)*e) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hX i) (adjoint_price_error hB he hc y z hy i)
        (abs_nonneg _) hU
    _ = _ := by simp [mul_assoc]

/-- The accepted margins imply the normal loop invariant after
one-sided primal and signed price rounding satisfying the
explicit relative and weighted error budgets. -/
-- Sketch: Use linear cost monotonicity for the cost bound,
-- transfer the smaller progress estimate, and add the two
-- residual perturbations to the single-root margin.
theorem rounded_refine_inv {L ε : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (w : Fin I.J → ℝ) (hlin : ∀ X, costGrad I.totalCost X = w)
    {s : IpmState I} (hs : RefineMargin (costGrad I.totalCost) ε s)
    {Z : I.Coord → ℝ} {z : I.Row → ℝ} (hZ : I.Pos Z) (hdown : ∀ i, Z i ≤ s.X i)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1/24)
    (hrel : ∀ i, |Z i/s.X i-1| ≤ η)
    (hbudget : η*I.nu ≤ s.Γ/32)
    (hres : η*I.nu + ∑ i, |Z i*(I.AT s.y i-I.AT z i)| ≤
      Real.sqrt (I.m*s.Γ)) :
    IpmInv I (costGrad I.totalCost) ε ⟨Z,z,s.st,s.Γ⟩ ∧
      I.Gval s.st Z ≤ 40*I.m/ε := by
  let gC := costGrad I.totalCost
  have hg : gC = fun _ => w := funext hlin
  have hX := hs.inv.2.1
  have hΓ := hs.inv.2.2.1
  have hG := G_down_linear hcurv w hlin s.st hs.inv.1.tau_pos.le
    hs.inv.1.c_nonneg hX hZ hdown
  have hR := weightedResidual_down w s.st s.y hX hZ hdown hrel
  rw [← hg] at hR
  have hprice := weightedResidual_price gC s.st Z s.y z
  refine ⟨⟨hs.inv.1,hZ,hΓ,hs.inv.2.2.2.1,?_,hG.trans hs.inv.2.2.2.2.2.1,?_⟩,
    hG.trans hs.cost⟩
  · change I.weightedResidual gC s.st Z z ≤ 2*Real.sqrt (I.m*s.Γ)
    linarith [hs.residual]
  · intro Xs hXs
    have h := Transfer.transfer_J w s.st hX hXs.2.1 hZ hη0
      (hη.trans (by norm_num)) hrel
    rw [←hg] at h
    change I.Jmeas gC s.st Xs Z ≤ s.Γ
    have hp := mul_le_mul_of_nonneg_left (hs.progress Xs hXs)
      (show 0 ≤ 1+4*η by linarith)
    have he := mul_le_mul_of_nonneg_right hη hΓ.le
    nlinarith [h,hp,hbudget,he]

end BlockFlow.Impl.Finite
