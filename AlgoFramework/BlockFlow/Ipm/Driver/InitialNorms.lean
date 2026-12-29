import BlockFlow.Ipm.Driver.RefineParameters

/-!
# L5: initial data norms of the saddle solve

Paper §4 and §5.2. The comparison primal move determines g through
g+Mᵀr₀=0. A bound on the row sums of M therefore controls its l1
norm. The zero primal residual is the weighted IPM residual divided
by αh, which is O(m) at the trimmed invariant.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle BlockFlow.Gen.Curvature
open BlockFlow.Rbcd Finset

variable {I : BlockInstance}

/-- The demand vector of an unregularized comparison has l1 norm
bounded by the row mass times the comparison primal norm. -/
-- Sketch: Expand g=-Mᵀr₀, sum the triangle inequality over columns,
-- exchange the sums and use the row mass bound.
theorem comparison_g_norm {S : SaddleSystem} {r0 : Fin S.N → ℝ} {b : ℝ}
    (h0p : ∀ j, S.g j + S.MT r0 j = 0) (hrow : ∀ c, ∑ j, |S.M c j| ≤ b) :
    (∑ j, |S.g j|) ≤ (∑ c, |r0 c|) * b := by
  calc
    ∑ j, |S.g j| = ∑ j, |S.MT r0 j| := by
      apply sum_congr rfl
      intro j _
      rw [show S.g j = -S.MT r0 j by linarith [h0p j], abs_neg]
    _ ≤ ∑ j, ∑ c, |S.M c j * r0 c| := by
      apply sum_le_sum
      intro j _
      exact abs_sum_le_sum_abs _ _
    _ = ∑ c, |r0 c| * ∑ j, |S.M c j| := by
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [abs_mul, mul_comm]
    _ ≤ ∑ c, |r0 c| * b := sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hrow c) (abs_nonneg _)
    _ = (∑ c, |r0 c|) * b := by rw [sum_mul]

/-- The exact zero-input primal norm of the saddle system is the weighted
residual divided by αh. -/
-- Sketch: At r=0, moved X h r is X. Reindex the coordinate sum and
-- move the positive common divisor αh outside the absolute values.
theorem system_Fzero_norm {s : IpmState I} {cuts : List (Finset (Fin (I.n + I.m)))}
    {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} {h α mu : ℝ}
    (hyp : Hyp I s.X cuts gC h α mu) (hτ : 0 ≤ s.st.tau) :
    let S := system s.X s.y s.st gC cuts hyp hτ
    (∑ c, |S.F 0 c|) = I.weightedResidual gC s.st s.X s.y / (α * h) := by
  dsimp only
  let E := Fintype.equivFin I.Coord
  have hmoved : moved I s.X h (fun _ => 0) = s.X := by
    funext i
    simp [moved]
  change (∑ c : Fin (Fintype.card I.Coord), |s.X (E.symm c) / (α * h) *
    (I.gradPsi gC s.st (moved I s.X h (fun _ => 0)) (E.symm c) - I.AT s.y (E.symm c))|) = _
  rw [hmoved]
  calc
    ∑ c : Fin (Fintype.card I.Coord), |s.X (E.symm c) / (α * h) *
      (I.gradPsi gC s.st s.X (E.symm c) - I.AT s.y (E.symm c))| =
      ∑ i : I.Coord, |s.X i / (α * h) * I.residual gC s.st s.X s.y i| :=
        E.symm.sum_comp (fun i => |s.X i / (α * h) * I.residual gC s.st s.X s.y i|)
    _ = _ := by
      unfold BlockInstance.weightedResidual
      rw [sum_div]
      apply sum_congr rfl
      intro i _
      rw [div_mul_eq_mul_div, abs_div, abs_of_pos (mul_pos hyp.α_pos hyp.h_pos)]

/-- At the trimmed invariant the primal data norm is at most 12m. -/
-- Sketch: The weighted residual is ≤12√(mΓ). Since α≥1 and
-- h≥√(Γ/m), dividing by αh gives the claimed bound.
theorem trimmed_Fzero_bound {L ε q : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hq : 0 ≤ q)
    {s : IpmState I} (hs : TrimmedInv (costGrad I.totalCost) ε s)
    (cuts : List (Finset (Fin (I.n + I.m)))) (p : RefineParameters)
    (hp : p.Valid I.m s.Γ L ε q (refineDimension I cuts.length))
    (hyp : Hyp I s.X cuts (costGrad I.totalCost) p.h p.alpha p.mu) :
    let S := system s.X s.y s.st (costGrad I.totalCost) cuts hyp hs.stage.tau_pos.le
    (∑ c, |S.F 0 c|) ≤ 12 * I.m := by
  dsimp only
  rw [system_Fzero_norm hyp hs.stage.tau_pos.le]
  have hm0 : 0 < (I.m : ℝ) := by linarith
  have ha := p.alpha_ge_one hp hcurv.1 hε0 hε1 hq
  have hαh : p.h ≤ p.alpha * p.h := by
    simpa using mul_le_mul_of_nonneg_right ha hyp.h_pos.le
  have hroot : Real.sqrt (I.m * s.Γ) = I.m * Real.sqrt (s.Γ / I.m) := by
    rw [show (I.m : ℝ) * s.Γ = (I.m : ℝ) ^ 2 * (s.Γ / I.m) by field_simp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm0.le]
  rw [div_le_iff₀ (mul_pos hyp.α_pos hyp.h_pos)]
  calc
    I.weightedResidual (costGrad I.totalCost) s.st s.X s.y ≤ 12 * Real.sqrt (I.m * s.Γ) :=
      hs.residual
    _ ≤ 12 * I.m * (p.alpha * p.h) := by
      rw [hroot, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hp.h_lo.trans hαh) (by positivity)

end BlockFlow.Ipm.Driver
