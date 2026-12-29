import BlockFlow.Rbcd.Bounds

/-!
# From a small Lyapunov value to small residuals (paper Lemma 5.3, end of "Stopping"), task R6a

If all coordinates of `(r, v)` and of the solution `(r*, v*)` are bounded by `M`, then `E ≤ ζ`
gives coordinatewise closeness `δ = √(2(1 + M) ζ)` (Eq. (7)). With a local Lipschitz constant
`L_F` of `F` at the solution (supplied by the smoothness analysis, P6) and row sums `≤ s`:
price residuals are `≤ (1 + µ) δ` and primal residuals are `≤ (LF + s + µ) δ`.

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Rbcd.SaddleSystem

open BlockFlow Finset

variable {S : SaddleSystem}

private lemma D_eq_sum_D1_r {d : ℕ} (x y : Fin d → ℝ) :
    BlockFlow.D x y = ∑ i, D1 (x i) (y i) := by
  unfold BlockFlow.D BlockFlow.Phi BlockFlow.dot BlockFlow.HVec D1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [Pi.sub_apply]

private lemma D1_add_swap_r (x y : ℝ) : D1 x y + D1 y x = (H x - H y) * (x - y) := by
  unfold D1
  ring

private lemma H_lipschitz_r (a b : ℝ) : |H a - H b| ≤ |a - b| := by
  have hsum := D1_add_swap_r a b
  have h1 := D1_nonneg a b
  have h2 := D1_nonneg b a
  have hu := D1_upper a b
  have hu2 := D1_upper b a
  have hing : (b - a) ^ 2 = (a - b) ^ 2 := by ring
  have habsprod : |(H a - H b) * (a - b)| ≤ (a - b) ^ 2 := by
    rw [← hsum]
    have hpos : 0 ≤ D1 a b + D1 b a := by linarith
    rw [abs_of_nonneg hpos]
    linarith
  have habsprod' : |H a - H b| * |a - b| ≤ |a - b| ^ 2 := by
    rw [abs_mul, ← sq_abs (a - b)] at habsprod
    exact habsprod
  by_cases h : |a - b| = 0
  · have hz : a - b = 0 := abs_eq_zero.mp h
    have hab : a = b := sub_eq_zero.mp hz
    subst hab
    simp
  · have hpos : 0 < |a - b| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h)
    have hsq : |a - b| ^ 2 = |a - b| * |a - b| := by ring
    rw [hsq] at habsprod'
    exact le_of_mul_le_mul_right habsprod' hpos

private lemma scalar_close_r {a b M ζ : ℝ} (hM : 0 ≤ M)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hD : D1 a b ≤ ζ) :
    |a - b| ≤ Real.sqrt (2 * (1 + M) * ζ) := by
  have hmax : max |a| |b| ≤ M := max_le ha hb
  have hden : 0 < 2 * (1 + max |a| |b|) := by
    have := le_trans (abs_nonneg a) (le_max_left |a| |b|)
    linarith
  have hdenle : 2 * (1 + max |a| |b|) ≤ 2 * (1 + M) := by linarith
  have hlow := D1_lower a b
  have hden2 : 0 < 2 * (1 + M) := by linarith
  have hdiv : (a - b) ^ 2 / (2 * (1 + M)) ≤ (a - b) ^ 2 / (2 * (1 + max |a| |b|)) := by
    exact div_le_div_of_nonneg_left (sq_nonneg _) hden hdenle
  have hsq : (a - b) ^ 2 ≤ 2 * (1 + M) * ζ := by
    rw [div_le_iff₀ hden2] at hdiv
    nlinarith
  calc
    |a - b| = Real.sqrt ((a - b) ^ 2) := by rw [Real.sqrt_sq_eq_abs]
    _ ≤ Real.sqrt (2 * (1 + M) * ζ) := Real.sqrt_le_sqrt hsq

/-- Small Lyapunov value ⇒ small residuals. -/
theorem residual_of_lyap {rs r : Fin S.N → ℝ} {vs v : Fin S.p → ℝ} (hsol : S.IsSolution rs vs)
    {M LF s ζ : ℝ} (hM : 0 ≤ M) (hζ : 0 ≤ ζ)
    (hbr : ∀ c, |r c| ≤ M ∧ |rs c| ≤ M) (hbv : ∀ j, |v j| ≤ M ∧ |vs j| ≤ M)
    (hs : ∀ c, ∑ j, |S.M c j| ≤ s)
    (hlip : ∀ δ', (∀ c, |r c - rs c| ≤ δ') → ∀ c, |S.F r c - S.F rs c| ≤ LF * δ')
    (hlyap : S.lyap rs vs r v ≤ ζ) :
    let δ := Real.sqrt (2 * (1 + M) * ζ)
    (∀ c, |r c - rs c| ≤ δ) ∧ (∀ j, |v j - vs j| ≤ δ) ∧
      (∀ j, |S.priceResidual r v j| ≤ (1 + S.mu) * δ) ∧
      (∀ c, |S.primalResidual r v c| ≤ (LF + s + S.mu) * δ) := by
  let δ := Real.sqrt (2 * (1 + M) * ζ)
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hD : S.lyap rs vs r v =
      (∑ j, D1 (vs j) (v j)) + ∑ c, D1 (rs c) (r c) := by
    unfold lyap
    rw [D_eq_sum_D1_r, D_eq_sum_D1_r]
  have hterm_v : ∀ j, D1 (vs j) (v j) ≤ ζ := by
    intro j
    have hle : D1 (vs j) (v j) ≤ ∑ l, D1 (vs l) (v l) :=
      Finset.single_le_sum (f := fun l => D1 (vs l) (v l))
        (fun l _ => D1_nonneg _ _) (Finset.mem_univ j)
    have hr0 : 0 ≤ ∑ c, D1 (rs c) (r c) :=
      Finset.sum_nonneg fun c _ => D1_nonneg _ _
    linarith
  have hterm_r : ∀ c, D1 (rs c) (r c) ≤ ζ := by
    intro c
    have hle : D1 (rs c) (r c) ≤ ∑ d, D1 (rs d) (r d) :=
      Finset.single_le_sum (f := fun d => D1 (rs d) (r d))
        (fun d _ => D1_nonneg _ _) (Finset.mem_univ c)
    have hv0 : 0 ≤ ∑ j, D1 (vs j) (v j) :=
      Finset.sum_nonneg fun j _ => D1_nonneg _ _
    linarith
  have hr_close : ∀ c, |r c - rs c| ≤ δ := by
    intro c
    have h := scalar_close_r hM (hbr c).2 (hbr c).1 (hterm_r c)
    rwa [abs_sub_comm] at h
  have hv_close : ∀ j, |v j - vs j| ≤ δ := by
    intro j
    have h := scalar_close_r hM (hbv j).2 (hbv j).1 (hterm_v j)
    rwa [abs_sub_comm] at h
  refine ⟨hr_close, hv_close, ?_, ?_⟩
  · intro j
    have hp0 := hsol.2.1 j
    have hpr0 := hsol.1
    have heq : S.priceResidual r v j =
        ∑ c, S.M c j * (r c - rs c) + S.mu * (H (v j) - H (vs j)) := by
      have hsub : S.priceResidual r v j - S.priceResidual rs vs j =
          ∑ c, S.M c j * (r c - rs c) + S.mu * (H (v j) - H (vs j)) := by
        unfold priceResidual MT
        have hstep : (S.g j + ∑ c, S.M c j * r c + S.mu * H (v j)) -
            (S.g j + ∑ c, S.M c j * rs c + S.mu * H (vs j)) =
            (∑ c, S.M c j * r c - ∑ c, S.M c j * rs c) +
              (S.mu * H (v j) - S.mu * H (vs j)) := by ring
        rw [hstep, ← Finset.sum_sub_distrib]
        have hsum : ∑ c, (S.M c j * r c - S.M c j * rs c) =
            ∑ c, S.M c j * (r c - rs c) := by
          apply Finset.sum_congr rfl
          intro c _
          ring
        rw [hsum]
        ring
      rw [← hsub, hp0, sub_zero]
    rw [heq]
    have hsumM : |∑ c, S.M c j * (r c - rs c)| ≤ δ := by
      calc
        |∑ c, S.M c j * (r c - rs c)|
            ≤ ∑ c, |S.M c j * (r c - rs c)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ c, |S.M c j| * |r c - rs c| := by
              apply Finset.sum_congr rfl
              intro c _
              exact abs_mul _ _
        _ ≤ ∑ c, |S.M c j| * δ := by
              apply Finset.sum_le_sum
              intro c _
              exact mul_le_mul_of_nonneg_left (hr_close c) (abs_nonneg _)
        _ = (∑ c, |S.M c j|) * δ := by rw [Finset.sum_mul]
        _ ≤ 1 * δ := by
              exact mul_le_mul_of_nonneg_right (S.col_sum j) hδ0
        _ = δ := by ring
    have hH : |H (v j) - H (vs j)| ≤ δ :=
      le_trans (H_lipschitz_r (v j) (vs j)) (hv_close j)
    have hmu : |S.mu * (H (v j) - H (vs j))| ≤ S.mu * δ := by
      rw [abs_mul, abs_of_pos S.mu_pos]
      exact mul_le_mul_of_nonneg_left hH S.mu_pos.le
    have htri := abs_add_le (∑ c, S.M c j * (r c - rs c))
      (S.mu * (H (v j) - H (vs j)))
    linarith
  · intro c
    have hq0 := hsol.2.2 c
    have heq : S.primalResidual r v c =
        (S.F r c - S.F rs c) - (∑ j, S.M c j * (v j - vs j)) +
          S.mu * (H (r c) - H (rs c)) := by
      have hsub : S.primalResidual r v c - S.primalResidual rs vs c =
          (S.F r c - S.F rs c) - (∑ j, S.M c j * (v j - vs j)) +
            S.mu * (H (r c) - H (rs c)) := by
        unfold primalResidual Mv
        have hstep : (S.F r c - ∑ j, S.M c j * v j + S.mu * H (r c)) -
            (S.F rs c - ∑ j, S.M c j * vs j + S.mu * H (rs c)) =
            (S.F r c - S.F rs c) - (∑ j, S.M c j * v j - ∑ j, S.M c j * vs j) +
              (S.mu * H (r c) - S.mu * H (rs c)) := by ring
        rw [hstep, ← Finset.sum_sub_distrib]
        have hsum : ∑ j, (S.M c j * v j - S.M c j * vs j) =
            ∑ j, S.M c j * (v j - vs j) := by
          apply Finset.sum_congr rfl
          intro j _
          ring
        rw [hsum]
        ring
      rw [← hsub, hq0, sub_zero]
    rw [heq]
    have hF : |S.F r c - S.F rs c| ≤ LF * δ := hlip δ hr_close c
    have hMv : |∑ j, S.M c j * (v j - vs j)| ≤ s * δ := by
      calc
        |∑ j, S.M c j * (v j - vs j)|
            ≤ ∑ j, |S.M c j * (v j - vs j)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |S.M c j| * |v j - vs j| := by
              apply Finset.sum_congr rfl
              intro j _
              exact abs_mul _ _
        _ ≤ ∑ j, |S.M c j| * δ := by
              apply Finset.sum_le_sum
              intro j _
              exact mul_le_mul_of_nonneg_left (hv_close j) (abs_nonneg _)
        _ = (∑ j, |S.M c j|) * δ := by rw [Finset.sum_mul]
        _ ≤ s * δ := by
              exact mul_le_mul_of_nonneg_right (hs c) hδ0
    have hH : |H (r c) - H (rs c)| ≤ δ :=
      le_trans (H_lipschitz_r (r c) (rs c)) (hr_close c)
    have hmu : |S.mu * (H (r c) - H (rs c))| ≤ S.mu * δ := by
      rw [abs_mul, abs_of_pos S.mu_pos]
      exact mul_le_mul_of_nonneg_left hH S.mu_pos.le
    have htri1 := abs_sub (S.F r c - S.F rs c) (∑ j, S.M c j * (v j - vs j))
    have htri2 := abs_add_le ((S.F r c - S.F rs c) - (∑ j, S.M c j * (v j - vs j)))
      (S.mu * (H (r c) - H (rs c)))
    have : |(S.F r c - S.F rs c) - (∑ j, S.M c j * (v j - vs j))| ≤
        |S.F r c - S.F rs c| + |∑ j, S.M c j * (v j - vs j)| := htri1
    linarith

end BlockFlow.Rbcd.SaddleSystem
