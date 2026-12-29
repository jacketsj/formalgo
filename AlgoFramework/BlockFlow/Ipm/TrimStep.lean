import BlockFlow.Ipm.LoopState
import BlockFlow.Ipm.Trim
import BlockFlow.Ipm.MoveSize

/-!
# A3b: the trim step feeds the refinement step (task A3b; part of C-A3)

Paper Lemma 3.1 in the loop: from `IpmInv` at `Γ ≤ 9m`, trimming with admissible `λ` (P4b
computes them) gives a positive point with `J ≤ 5Γ` against every center,
`‖We‖₁ ≤ 12√(m·5Γ)` (prices unchanged) and `G` not increased — the inputs of `refine_step_inv`
(A3c) at scale `5Γ`.

Frozen (manager-written).
-/

namespace BlockFlow.Ipm.Loop

open BlockFlow BlockFlow.Ipm.Trim

variable {I : BlockInstance}

private lemma trim_Jmeas_comm (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (st : I.Stage)
    (X Y : I.Coord → ℝ) :
    I.Jmeas gC st X Y = I.Jmeas gC st Y X := by
  unfold BlockInstance.Jmeas
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma sum_flow_le_sum_coord {I : BlockInstance} (f : I.Coord → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    (∑ e : Fin I.m, f (.inl e)) ≤ ∑ i, f i := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : 0 ≤ ∑ e : Fin I.m, f (.inr (.inl e)) :=
    Finset.sum_nonneg fun e _ => hf _
  have h2 : 0 ≤ ∑ j : Fin I.J, f (.inr (.inr j)) :=
    Finset.sum_nonneg fun j _ => hf _
  linarith

private lemma trim_residual_numeric (m : ℝ) (hm : 1 ≤ m) {Γ : ℝ} (hΓpos : 0 < Γ)
    (hΓ9 : Γ ≤ 9 * m) :
    Real.sqrt (m * Γ) + (Γ + Real.sqrt (3 * m * Γ)) +
      (5 * Γ + Real.sqrt (3 * m * (5 * Γ))) ≤ 12 * Real.sqrt (m * (5 * Γ)) := by
  have hmpos : 0 < m := by linarith
  have hu_nonneg : 0 ≤ Real.sqrt (m * Γ) := Real.sqrt_nonneg _
  have hΓ_le : Γ ≤ 3 * Real.sqrt (m * Γ) := by
    have hsq : Γ ^ 2 ≤ 9 * (m * Γ) := by nlinarith [hΓ9, hΓpos]
    have h1 : Γ ≤ Real.sqrt (9 * (m * Γ)) := by
      calc Γ = Real.sqrt (Γ ^ 2) := (Real.sqrt_sq (le_of_lt hΓpos)).symm
        _ ≤ Real.sqrt (9 * (m * Γ)) := Real.sqrt_le_sqrt hsq
    have h2 : Real.sqrt (9 * (m * Γ)) = 3 * Real.sqrt (m * Γ) := by
      rw [show (9 : ℝ) * (m * Γ) = 3 ^ 2 * (m * Γ) by ring,
        Real.sqrt_mul (by norm_num) (m * Γ), Real.sqrt_sq (by norm_num)]
    linarith
  have hs3eq : Real.sqrt (3 * m * Γ) = Real.sqrt 3 * Real.sqrt (m * Γ) := by
    have h : 3 * m * Γ = 3 * (m * Γ) := by ring
    rw [h, Real.sqrt_mul (by norm_num) (m * Γ)]
  have hs15eq : Real.sqrt (3 * m * (5 * Γ)) = Real.sqrt 15 * Real.sqrt (m * Γ) := by
    have h : 3 * m * (5 * Γ) = 15 * (m * Γ) := by ring
    rw [h, Real.sqrt_mul (by norm_num) (m * Γ)]
  have hconst : (1 : ℝ) + Real.sqrt 3 + Real.sqrt 15 + 18 ≤ 12 * Real.sqrt 5 := by
    have hs3 : Real.sqrt 3 ≤ 174 / 100 := by
      have hsq : (3 : ℝ) ≤ (174 / 100) ^ 2 := by norm_num
      calc Real.sqrt 3 ≤ Real.sqrt ((174 / 100) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 174 / 100 := Real.sqrt_sq (by norm_num)
    have hs15 : Real.sqrt 15 ≤ 388 / 100 := by
      have hsq : (15 : ℝ) ≤ (388 / 100) ^ 2 := by norm_num
      calc Real.sqrt 15 ≤ Real.sqrt ((388 / 100) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 388 / 100 := Real.sqrt_sq (by norm_num)
    have hs5 : 223 / 100 ≤ Real.sqrt 5 := by
      have hsq : (223 / 100) ^ 2 ≤ (5 : ℝ) := by norm_num
      calc (223 / 100) = Real.sqrt ((223 / 100) ^ 2) := by
            rw [Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt 5 := Real.sqrt_le_sqrt hsq
    linarith
  have hcalc : Real.sqrt (m * Γ) + (Γ + Real.sqrt (3 * m * Γ)) +
      (5 * Γ + Real.sqrt (3 * m * (5 * Γ))) ≤
      (1 + Real.sqrt 3 + Real.sqrt 15 + 18) * Real.sqrt (m * Γ) := by
    have h18Γ : 6 * Γ ≤ 18 * Real.sqrt (m * Γ) := by linarith
    nlinarith [hΓ_le, hs3eq, hs15eq, h18Γ, hu_nonneg, Real.sqrt_nonneg 3,
      Real.sqrt_nonneg 15]
  have htarget : Real.sqrt (m * (5 * Γ)) = Real.sqrt 5 * Real.sqrt (m * Γ) := by
    have h : m * (5 * Γ) = 5 * (m * Γ) := by ring
    rw [h, Real.sqrt_mul (by norm_num) (m * Γ)]
  calc
    Real.sqrt (m * Γ) + (Γ + Real.sqrt (3 * m * Γ)) +
        (5 * Γ + Real.sqrt (3 * m * (5 * Γ)))
        ≤ (1 + Real.sqrt 3 + Real.sqrt 15 + 18) * Real.sqrt (m * Γ) := hcalc
    _ ≤ (12 * Real.sqrt 5) * Real.sqrt (m * Γ) :=
        mul_le_mul_of_nonneg_right hconst hu_nonneg
    _ = 12 * Real.sqrt (m * (5 * Γ)) := by rw [htarget]; ring

private lemma trim_residual_numeric2 (m : ℝ) (hm : 1 ≤ m) {Γ : ℝ} (hΓpos : 0 < Γ)
    (hΓ9 : Γ ≤ 9 * m) :
    Real.sqrt (m * Γ) + Real.sqrt (m * Γ) + (Γ + Real.sqrt (3 * m * Γ)) +
      (5 * Γ + Real.sqrt (3 * m * (5 * Γ))) ≤ 12 * Real.sqrt (m * (5 * Γ)) := by
  have hmpos : 0 < m := by linarith
  have hu_nonneg : 0 ≤ Real.sqrt (m * Γ) := Real.sqrt_nonneg _
  have hΓ_le : Γ ≤ 3 * Real.sqrt (m * Γ) := by
    have hsq : Γ ^ 2 ≤ 9 * (m * Γ) := by nlinarith [hΓ9, hΓpos]
    have h1 : Γ ≤ Real.sqrt (9 * (m * Γ)) := by
      calc Γ = Real.sqrt (Γ ^ 2) := (Real.sqrt_sq (le_of_lt hΓpos)).symm
        _ ≤ Real.sqrt (9 * (m * Γ)) := Real.sqrt_le_sqrt hsq
    have h2 : Real.sqrt (9 * (m * Γ)) = 3 * Real.sqrt (m * Γ) := by
      rw [show (9 : ℝ) * (m * Γ) = 3 ^ 2 * (m * Γ) by ring,
        Real.sqrt_mul (by norm_num) (m * Γ), Real.sqrt_sq (by norm_num)]
    linarith
  have hs3eq : Real.sqrt (3 * m * Γ) = Real.sqrt 3 * Real.sqrt (m * Γ) := by
    have h : 3 * m * Γ = 3 * (m * Γ) := by ring
    rw [h, Real.sqrt_mul (by norm_num) (m * Γ)]
  have hs15eq : Real.sqrt (3 * m * (5 * Γ)) = Real.sqrt 15 * Real.sqrt (m * Γ) := by
    have h : 3 * m * (5 * Γ) = 15 * (m * Γ) := by ring
    rw [h, Real.sqrt_mul (by norm_num) (m * Γ)]
  have hconst : (2 : ℝ) + Real.sqrt 3 + Real.sqrt 15 + 18 ≤ 12 * Real.sqrt 5 := by
    have hs3 : Real.sqrt 3 ≤ 174 / 100 := by
      have hsq : (3 : ℝ) ≤ (174 / 100) ^ 2 := by norm_num
      calc Real.sqrt 3 ≤ Real.sqrt ((174 / 100) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 174 / 100 := Real.sqrt_sq (by norm_num)
    have hs15 : Real.sqrt 15 ≤ 388 / 100 := by
      have hsq : (15 : ℝ) ≤ (388 / 100) ^ 2 := by norm_num
      calc Real.sqrt 15 ≤ Real.sqrt ((388 / 100) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 388 / 100 := Real.sqrt_sq (by norm_num)
    have hs5 : 223 / 100 ≤ Real.sqrt 5 := by
      have hsq : (223 / 100) ^ 2 ≤ (5 : ℝ) := by norm_num
      calc (223 / 100) = Real.sqrt ((223 / 100) ^ 2) := by
            rw [Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt 5 := Real.sqrt_le_sqrt hsq
    linarith
  have hcalc : Real.sqrt (m * Γ) + Real.sqrt (m * Γ) + (Γ + Real.sqrt (3 * m * Γ)) +
      (5 * Γ + Real.sqrt (3 * m * (5 * Γ))) ≤
      (2 + Real.sqrt 3 + Real.sqrt 15 + 18) * Real.sqrt (m * Γ) := by
    have h18Γ : 6 * Γ ≤ 18 * Real.sqrt (m * Γ) := by linarith
    nlinarith [hΓ_le, hs3eq, hs15eq, h18Γ, hu_nonneg, Real.sqrt_nonneg 3,
      Real.sqrt_nonneg 15]
  have htarget : Real.sqrt (m * (5 * Γ)) = Real.sqrt 5 * Real.sqrt (m * Γ) := by
    have h : m * (5 * Γ) = 5 * (m * Γ) := by ring
    rw [h, Real.sqrt_mul (by norm_num) (m * Γ)]
  calc
    Real.sqrt (m * Γ) + Real.sqrt (m * Γ) + (Γ + Real.sqrt (3 * m * Γ)) +
        (5 * Γ + Real.sqrt (3 * m * (5 * Γ)))
        ≤ (2 + Real.sqrt 3 + Real.sqrt 15 + 18) * Real.sqrt (m * Γ) := hcalc
    _ ≤ (12 * Real.sqrt 5) * Real.sqrt (m * Γ) :=
        mul_le_mul_of_nonneg_right hconst hu_nonneg
    _ = 12 * Real.sqrt (m * (5 * Γ)) := by rw [htarget]; ring

-- Sketch: J: `trim_J` + `barrierPart ≤ J` (the barrier part of J, as in `MoveSize`:
-- `barrierPart_le_J_curv`), so J' ≤ 5J ≤ 5Γ. Residual: `trim_residual`, then per flow coordinate
-- `one_sub_ratio_le` at a center Xs (hex): Σ_e (1 − f'_e/f_e) ≤ Σ|1 − Xs/X| + Σ|1 − X'/Xs|
-- ≤ (Γ + √(νΓ)) + (5Γ + √(5νΓ)) (`rel_move_le` and its reciprocal form from J ≤ Γ resp.
-- J' ≤ 5Γ; paper Lemma 3.3); with ν = 3m and Γ ≤ 9m: 2√(mΓ) + 6Γ + (√3 + √15)√(mΓ) ≤
-- (2 + 6·3 + 5.61)√(mΓ) ≤ 12√5·√(mΓ) (IpmInv's residual bound is 2√(mΓ)). G: `trim_G_le`. Positivity: `trimmed_pos`.
theorem trim_step {L : ℝ} (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    {ε : ℝ} (hm : 1 ≤ (I.m : ℝ)) (hnu : I.nu = 3 * I.m)
    (s : IpmState I) (hinv : IpmInv I (Gen.Curvature.costGrad I.totalCost) ε s)
    (hΓ9 : s.Γ ≤ 9 * I.m) (hτ : 0 < s.st.tau) (hc : ∀ i, 0 ≤ s.st.c i)
    (hex : ∃ Xs, Center.IsCenter I s.st Xs)
    {lam : Fin I.J → ℝ} (hlam : Admissible I s.X lam) :
    I.Pos (trimmed I s.X lam) ∧
      (∀ Xs, Center.IsCenter I s.st Xs →
        I.Jmeas (Gen.Curvature.costGrad I.totalCost) s.st Xs (trimmed I s.X lam) ≤ 5 * s.Γ) ∧
      I.weightedResidual (Gen.Curvature.costGrad I.totalCost) s.st (trimmed I s.X lam) s.y ≤
        12 * Real.sqrt (I.m * (5 * s.Γ)) ∧
      I.Gval s.st (trimmed I s.X lam) ≤ 200 * I.m / ε := by
  classical
  set gC : (Fin I.J → ℝ) → Fin I.J → ℝ := Gen.Curvature.costGrad I.totalCost with hgC
  set Y : I.Coord → ℝ := trimmed I s.X lam with hY
  have hposX : I.Pos s.X := hinv.2.1
  have hΓpos : 0 < s.Γ := hinv.2.2.1
  have hYpos : I.Pos Y := by
    rw [hY]
    exact trimmed_pos hposX hlam
  have hcenterJ := hinv.2.2.2.2.2.2
  have hJbound : ∀ Xs, Center.IsCenter I s.st Xs →
      I.Jmeas gC s.st Xs Y ≤ 5 * s.Γ := by
    intro Xs hXs
    have hXspos : I.Pos Xs := hXs.2.1
    have hslice : I.OnSlice Xs := hXs.1
    have hJ0 : I.Jmeas gC s.st Xs s.X ≤ s.Γ := hcenterJ Xs hXs
    have hB : Progress.barrierPart I Xs s.X ≤ I.Jmeas gC s.st Xs s.X :=
      MoveSize.barrierPart_le_J_curv hcurv s.st hτ hXspos hposX
    have hBJ : Progress.barrierPart I Xs s.X ≤ s.Γ := le_trans hB hJ0
    have hJtrim : I.Jmeas gC s.st Xs Y ≤
        I.Jmeas gC s.st Xs s.X + 4 * Progress.barrierPart I Xs s.X := by
      rw [hY, hgC]
      exact trim_J gC s.st hXspos hslice hposX hlam
    nlinarith
  have hresY : I.weightedResidual gC s.st Y s.y ≤
      I.weightedResidual gC s.st s.X s.y +
        ∑ e, (1 - Y (.inl e) / s.X (.inl e)) := by
    rw [hY, hgC]
    exact trim_residual gC s.st hposX s.y hlam
  rcases hex with ⟨Xc, hXc⟩
  have hXcpos : I.Pos Xc := hXc.2.1
  have hrel1 := MoveSize.rel_move_le (I := I) hcurv s.st hτ hXcpos hposX
    (Γ := s.Γ) (hcenterJ Xc hXc)
  have hrel2 := MoveSize.rel_move_le (I := I) hcurv s.st hτ hYpos hXcpos
    (Γ := 5 * s.Γ) (by
      have h := hJbound Xc hXc
      rw [trim_Jmeas_comm gC s.st Xc Y] at h
      simpa [hgC] using h)
  have hflow_ratio1 :
      (∑ e : Fin I.m, |1 - Xc (.inl e) / s.X (.inl e)|) =
        ∑ e : Fin I.m, |Xc (.inl e) - s.X (.inl e)| / s.X (.inl e) := by
    apply Finset.sum_congr rfl
    intro e _
    have hx : 0 < s.X (.inl e) := hposX _
    have h1 : 1 - Xc (.inl e) / s.X (.inl e) =
        (s.X (.inl e) - Xc (.inl e)) / s.X (.inl e) := by
      field_simp [ne_of_gt hx]
    rw [h1, abs_div, abs_of_pos hx, abs_sub_comm]
  have hflow_ratio2 :
      (∑ e : Fin I.m, |1 - Y (.inl e) / Xc (.inl e)|) =
        ∑ e : Fin I.m, |Y (.inl e) - Xc (.inl e)| / Xc (.inl e) := by
    apply Finset.sum_congr rfl
    intro e _
    have hx : 0 < Xc (.inl e) := hXcpos _
    have h1 : 1 - Y (.inl e) / Xc (.inl e) =
        (Xc (.inl e) - Y (.inl e)) / Xc (.inl e) := by
      field_simp [ne_of_gt hx]
    rw [h1, abs_div, abs_of_pos hx, abs_sub_comm]
  have hflow1_le : (∑ e : Fin I.m, |1 - Xc (.inl e) / s.X (.inl e)|) ≤
      s.Γ + Real.sqrt (I.nu * s.Γ) := by
    rw [hflow_ratio1]
    exact le_trans
      (sum_flow_le_sum_coord (fun i => |Xc i - s.X i| / s.X i)
        (fun i => div_nonneg (abs_nonneg _) (le_of_lt (hposX i)))) hrel1
  have hflow2_le : (∑ e : Fin I.m, |1 - Y (.inl e) / Xc (.inl e)|) ≤
      5 * s.Γ + Real.sqrt (I.nu * (5 * s.Γ)) := by
    rw [hflow_ratio2]
    exact le_trans
      (sum_flow_le_sum_coord (fun i => |Y i - Xc i| / Xc i)
        (fun i => div_nonneg (abs_nonneg _) (le_of_lt (hXcpos i)))) hrel2
  have hratio_sum : (∑ e, (1 - Y (.inl e) / s.X (.inl e))) ≤
      (s.Γ + Real.sqrt (I.nu * s.Γ)) +
        (5 * s.Γ + Real.sqrt (I.nu * (5 * s.Γ))) := by
    have hpoint : ∀ e : Fin I.m,
        1 - Y (.inl e) / s.X (.inl e) ≤
          |1 - Xc (.inl e) / s.X (.inl e)| + |1 - Y (.inl e) / Xc (.inl e)| := by
      intro e
      exact one_sub_ratio_le (f := s.X (.inl e)) (f' := Y (.inl e)) (fs := Xc (.inl e))
        (hYpos (.inl e)) (by
          rw [hY]
          exact trimmed_flow_le hposX hlam e)
        (hXcpos (.inl e))
    calc
      (∑ e, (1 - Y (.inl e) / s.X (.inl e)))
          ≤ ∑ e, (|1 - Xc (.inl e) / s.X (.inl e)| +
              |1 - Y (.inl e) / Xc (.inl e)|) :=
            Finset.sum_le_sum fun e _ => hpoint e
      _ = (∑ e, |1 - Xc (.inl e) / s.X (.inl e)|) +
            ∑ e, |1 - Y (.inl e) / Xc (.inl e)| := Finset.sum_add_distrib
      _ ≤ _ := add_le_add hflow1_le hflow2_le
  have hweighted : I.weightedResidual gC s.st Y s.y ≤
      12 * Real.sqrt (I.m * (5 * s.Γ)) := by
    have hres0 : I.weightedResidual gC s.st s.X s.y ≤ 2 * Real.sqrt (I.m * s.Γ) :=
      hinv.2.2.2.2.1
    have hnum := trim_residual_numeric2 (I.m : ℝ) hm hΓpos hΓ9
    rw [← hnu] at hnum
    calc
      I.weightedResidual gC s.st Y s.y
          ≤ I.weightedResidual gC s.st s.X s.y +
              ∑ e, (1 - Y (.inl e) / s.X (.inl e)) := hresY
      _ ≤ 2 * Real.sqrt (I.m * s.Γ) +
            ((s.Γ + Real.sqrt (I.nu * s.Γ)) +
              (5 * s.Γ + Real.sqrt (I.nu * (5 * s.Γ)))) :=
            add_le_add hres0 hratio_sum
      _ = Real.sqrt (I.m * s.Γ) + Real.sqrt (I.m * s.Γ) +
            (s.Γ + Real.sqrt (I.nu * s.Γ)) +
            (5 * s.Γ + Real.sqrt (I.nu * (5 * s.Γ))) := by ring
      _ ≤ 12 * Real.sqrt (I.m * (5 * s.Γ)) := hnum
  have hG': I.Gval s.st Y ≤ 200 * I.m / ε := by
    have hG0 : I.Gval s.st s.X ≤ 200 * I.m / ε := hinv.2.2.2.2.2.1
    have hGle : I.Gval s.st Y ≤ I.Gval s.st s.X := by
      rw [hY]
      exact trim_G_le s.st hc hposX hlam
    exact le_trans hGle hG0
  refine ⟨hYpos, ?_, ?_, ?_⟩
  · intro Xs hXs
    exact hJbound Xs hXs
  · exact hweighted
  · exact hG'

end BlockFlow.Ipm.Loop
