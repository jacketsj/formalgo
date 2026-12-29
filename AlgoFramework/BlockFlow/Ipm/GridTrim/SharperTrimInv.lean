import BlockFlow.Ipm.GridTrim.ProgressMargin
import BlockFlow.Ipm.Driver.TrimmedState

/-! The sharper exact trim progress estimate yields slack in both the
progress and weighted-residual bounds of the existing refinement input
contract. These inequalities reserve room for a subsequent grid update. -/

namespace BlockFlow.Ipm.GridTrim

open BlockFlow.Ipm.Trim BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver
open BlockFlow.Gen BlockFlow.Gen.Curvature Finset

variable {I : BlockInstance}

/-- The exact trimmed point has progress at most three times the incoming
budget. The frozen trim contract only requires five times that budget. -/
theorem trimmed_J_three {L : ℝ} (hcurv : CurvatureBound L I.totalCost)
    {ε : ℝ} {s : IpmState I} (hs : IpmInv I (costGrad I.totalCost) ε s)
    {lam : Fin I.J → ℝ} (hlam : Admissible I s.X lam) {Xs : I.Coord → ℝ}
    (hXs : Center.IsCenter I s.st Xs) :
    I.Jmeas (costGrad I.totalCost) s.st Xs (trimmed I s.X lam) ≤ 3 * s.Γ := by
  have hJ := hs.2.2.2.2.2.2 Xs hXs
  have hbar := MoveSize.barrierPart_le_J_curv hcurv s.st hs.1.tau_pos hXs.2.1 hs.2.1
  have htrim := trim_J_margin (costGrad I.totalCost) s.st hXs.2.1 hXs.1 hs.2.1 hlam
  linarith

private theorem flow_sum_le_coord (f : I.Coord → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ e : Fin I.m, f (.inl e) ≤ ∑ i, I.mult i * f i := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [BlockInstance.mult, one_mul]
  have h₁ := sum_nonneg (s := univ) (fun e (_ : e ∈ univ) => hf (.inr (.inl e)))
  have h₂ := sum_nonneg (s := univ) (fun j (_ : j ∈ univ) =>
    mul_nonneg (Nat.cast_nonneg (I.groupSize j)) (hf (.inr (.inr j))))
  linarith

/-- The exact trim has weighted residual at most 19√(mΓ), below the
existing 12√(5mΓ) input allowance. -/
theorem trimmed_residual_margin {L ε : ℝ} (hcurv : CurvatureBound L I.totalCost)
    {s : IpmState I}
    (hs : IpmInv I (costGrad I.totalCost) ε s) (hΓ9 : s.Γ ≤ 9 * I.m)
    {lam : Fin I.J → ℝ} (hlam : Admissible I s.X lam) :
    I.weightedResidual (costGrad I.totalCost) s.st (trimmed I s.X lam) s.y ≤
      19 * Real.sqrt (I.m * s.Γ) := by
  let Y := trimmed I s.X lam
  have hX := hs.2.1
  have hY := trimmed_pos hX hlam
  have hΓ := hs.2.2.1
  obtain ⟨⟨Xs,hXs⟩,_⟩ := center_facts hs
  have hXsp := hXs.2.1
  have hJ := hs.2.2.2.2.2.2 Xs hXs
  have hJY := trimmed_J_three hcurv hs hlam hXs
  have hbar : Progress.barrierPart I Xs s.X ≤ s.Γ :=
    (MoveSize.barrierPart_le_J_curv hcurv s.st hs.1.tau_pos hXsp hX).trans hJ
  have hbarY : Progress.barrierPart I Xs Y ≤ 3 * s.Γ :=
    (MoveSize.barrierPart_le_J_curv hcurv s.st hs.1.tau_pos hXsp hY).trans hJY
  have h₁ := Barrier.sum_mul_abs_one_sub_inv_le (k := I.mult) (X := s.X) (Xs := Xs)
    (fun i => (I.mult_pos i).le) hX hXsp hbar
  have h₂ := Barrier.sum_mul_abs_one_sub_le (k := I.mult) (X := Y) (Xs := Xs)
    (fun i => (I.mult_pos i).le) hY hXsp hbarY
  rw [I.sum_mult] at h₁ h₂
  have hflow₁ := (flow_sum_le_coord (fun i => |1-Xs i / s.X i|) (fun _ => abs_nonneg _)).trans h₁
  have hflow₂ := (flow_sum_le_coord (fun i => |1-Y i / Xs i|) (fun _ => abs_nonneg _)).trans h₂
  have hsum : (∑ e, (1-Y (.inl e) / s.X (.inl e))) ≤
      s.Γ + Real.sqrt (I.nu * s.Γ) + (3 * s.Γ + Real.sqrt (I.nu * (3 * s.Γ))) := by
    calc
      _ ≤ ∑ e : Fin I.m, (|1-Xs (.inl e) / s.X (.inl e)| + |1-Y (.inl e) / Xs (.inl e)|) :=
        sum_le_sum (fun e _ => one_sub_ratio_le (hY (.inl e))
          (trimmed_flow_le hX hlam e) (hXsp (.inl e)))
      _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add hflow₁ hflow₂
  let u := Real.sqrt (I.m * s.Γ)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hΓu : s.Γ ≤ 3 * u := by
    have hh : s.Γ ^ 2 ≤ 9 * (I.m * s.Γ) := by nlinarith
    have hroot := Real.sqrt_le_sqrt hh
    rw [Real.sqrt_sq hΓ.le, show (9:ℝ) * (I.m * s.Γ) = 3 ^ 2 * (I.m * s.Γ) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at hroot
    exact hroot
  have hroot₁ : Real.sqrt (I.nu * s.Γ) ≤ 2 * u := by
    change Real.sqrt (3 * I.m * s.Γ) ≤ _
    rw [show (3:ℝ) * I.m * s.Γ = 3 * (I.m * s.Γ) by ring, Real.sqrt_mul (by norm_num)]
    have hh : Real.sqrt 3 ≤ (2:ℝ) := by
      simpa using Real.sqrt_le_sqrt (show (3:ℝ) ≤ 2 ^ 2 by norm_num)
    exact mul_le_mul_of_nonneg_right hh hu0
  have hroot₂ : Real.sqrt (I.nu * (3 * s.Γ)) = 3 * u := by
    change Real.sqrt (3 * I.m * (3 * s.Γ)) = _
    rw [show (3:ℝ) * I.m * (3 * s.Γ) = 3 ^ 2 * (I.m * s.Γ) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hres := trim_residual (costGrad I.totalCost) s.st hX s.y hlam
  have hres0 := hs.2.2.2.2.1
  change I.weightedResidual (costGrad I.totalCost) s.st s.X s.y ≤ 2 * u at hres0
  change I.weightedResidual (costGrad I.totalCost) s.st Y s.y ≤ _ at hres
  linarith

end BlockFlow.Ipm.GridTrim
