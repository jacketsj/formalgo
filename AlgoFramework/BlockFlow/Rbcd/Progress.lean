import BlockFlow.Rbcd.System

/-!
# The progress inequality of the regularized system (paper §4 "Progress"), task P8b1

Abstract part of the proof of paper Lemma 2.2. Let `(r₀, v₀)` be the exact moves to the
center: `g + Mᵀ r₀ = 0` and `F(r₀) = M v₀`. For any `(r, v)` in the domain, subtracting
these from the residuals and pairing makes the matrix terms cancel. Convexity of `Φ` then
gives `progress`. The IPM layer (P8b) identifies `⟨F r − F r₀, r − r₀⟩` with `J(X')/(αh²)`.
Also included: the scalar size bounds on `H` and `Φ` used to bound the comparison penalty
and the `H` entries.

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Rbcd.SaddleSystem

open BlockFlow Finset

variable (S : SaddleSystem)

-- Sketch: priceResidual r v j = (Mᵀ(r − r₀))_j + µ H(v_j) using h0p; primalResidual r v c =
-- (F r − F r₀)_c − (M(v − v₀))_c + µ H(r_c) using h0d. Hence
-- Σ_j priceRes_j (v − v₀)_j + Σ_c primalRes_c (r − r₀)_c = ⟨F r − F r₀, r − r₀⟩
--   + µ Σ_j H(v_j)(v_j − v₀_j) + µ Σ_c H(r_c)(r_c − r₀_c)
-- (the two M-terms are equal and cancel: `Finset.sum_comm`). By convexity of Φ₁ (tangent
-- line below; `BlockFlow.D1_nonneg` rearranged: Φ₁(x₀) ≥ Φ₁(x) + H(x)(x₀ − x)) each
-- `H(x)(x − x₀) ≥ Φ₁(x) − Φ₁(x₀)`. Finally bound the left side by Σ |res|·|diff|.
-- `Phi` on vectors is the coordinate sum of `Phi1` (unfold `BlockFlow.Phi`).
/-- Paper §4 "Progress": the pairing inequality. -/
theorem progress {r v r₀ v₀ : _} (h0p : ∀ j, S.g j + S.MT r₀ j = 0)
    (h0d : ∀ c, S.F r₀ c - S.Mv v₀ c = 0) :
    (∑ c, (S.F r c - S.F r₀ c) * (r c - r₀ c)) + S.mu * (Phi r + Phi v) ≤
      S.mu * (Phi r₀ + Phi v₀) +
        (∑ j, |S.priceResidual r v j| * |v j - v₀ j|) +
        ∑ c, |S.primalResidual r v c| * |r c - r₀ c| := by
  have hprice : ∀ j, S.priceResidual r v j =
      (S.MT r j - S.MT r₀ j) + S.mu * H (v j) := by
    intro j
    unfold SaddleSystem.priceResidual
    linarith [h0p j]
  have hprimal : ∀ c, S.primalResidual r v c =
      ((S.F r c - S.F r₀ c) - (S.Mv v c - S.Mv v₀ c)) + S.mu * H (r c) := by
    intro c
    unfold SaddleSystem.primalResidual
    linarith [h0d c]
  have hcancel :
      (∑ j, (S.MT r j - S.MT r₀ j) * (v j - v₀ j)) =
        ∑ c, (S.Mv v c - S.Mv v₀ c) * (r c - r₀ c) := by
    have h1 : ∀ j, S.MT r j - S.MT r₀ j = ∑ c, S.M c j * (r c - r₀ c) := by
      intro j
      unfold SaddleSystem.MT
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro c _
      ring
    have h2 : ∀ c, S.Mv v c - S.Mv v₀ c = ∑ j, S.M c j * (v j - v₀ j) := by
      intro c
      unfold SaddleSystem.Mv
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    calc
      (∑ j, (S.MT r j - S.MT r₀ j) * (v j - v₀ j))
          = ∑ j, ∑ c, S.M c j * (r c - r₀ c) * (v j - v₀ j) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [h1 j, Finset.sum_mul]
      _ = ∑ c, ∑ j, S.M c j * (r c - r₀ c) * (v j - v₀ j) := Finset.sum_comm
      _ = ∑ c, (∑ j, S.M c j * (v j - v₀ j)) * (r c - r₀ c) := by
            apply Finset.sum_congr rfl
            intro c _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = ∑ c, (S.Mv v c - S.Mv v₀ c) * (r c - r₀ c) := by
            apply Finset.sum_congr rfl
            intro c _
            rw [h2 c]
  have hpair :
      (∑ j, S.priceResidual r v j * (v j - v₀ j)) +
        (∑ c, S.primalResidual r v c * (r c - r₀ c)) =
      (∑ c, (S.F r c - S.F r₀ c) * (r c - r₀ c)) +
        S.mu * ((∑ j, H (v j) * (v j - v₀ j)) +
          ∑ c, H (r c) * (r c - r₀ c)) := by
    have hp : (∑ j, S.priceResidual r v j * (v j - v₀ j)) =
        (∑ j, (S.MT r j - S.MT r₀ j) * (v j - v₀ j)) +
          S.mu * ∑ j, H (v j) * (v j - v₀ j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hprice j]
      ring
    have hq : (∑ c, S.primalResidual r v c * (r c - r₀ c)) =
        (∑ c, (S.F r c - S.F r₀ c) * (r c - r₀ c)) -
          (∑ c, (S.Mv v c - S.Mv v₀ c) * (r c - r₀ c)) +
            S.mu * ∑ c, H (r c) * (r c - r₀ c) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c _
      rw [hprimal c]
      ring
    rw [hp, hq, hcancel]
    ring
  have hconv_r : Phi r - Phi r₀ ≤ ∑ c, H (r c) * (r c - r₀ c) := by
    unfold Phi
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro c _
    have h := D1_nonneg (r₀ c) (r c)
    unfold D1 at h
    linarith
  have hconv_v : Phi v - Phi v₀ ≤ ∑ j, H (v j) * (v j - v₀ j) := by
    unfold Phi
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    have h := D1_nonneg (v₀ j) (v j)
    unfold D1 at h
    linarith
  have hstep :
      (∑ c, (S.F r c - S.F r₀ c) * (r c - r₀ c)) + S.mu * (Phi r + Phi v) ≤
        (∑ c, (S.F r c - S.F r₀ c) * (r c - r₀ c)) +
          S.mu * ((∑ j, H (v j) * (v j - v₀ j)) +
            ∑ c, H (r c) * (r c - r₀ c)) +
          S.mu * (Phi r₀ + Phi v₀) := by
    have hm := mul_le_mul_of_nonneg_left (add_le_add hconv_v hconv_r)
      (le_of_lt S.mu_pos)
    linarith
  have hbound :
      (∑ j, S.priceResidual r v j * (v j - v₀ j)) +
        (∑ c, S.primalResidual r v c * (r c - r₀ c)) ≤
      (∑ j, |S.priceResidual r v j| * |v j - v₀ j|) +
        ∑ c, |S.primalResidual r v c| * |r c - r₀ c| := by
    have hp : (∑ j, S.priceResidual r v j * (v j - v₀ j)) ≤
        ∑ j, |S.priceResidual r v j| * |v j - v₀ j| := by
      apply Finset.sum_le_sum
      intro j _
      calc
        S.priceResidual r v j * (v j - v₀ j)
            ≤ |S.priceResidual r v j * (v j - v₀ j)| := le_abs_self _
        _ = |S.priceResidual r v j| * |v j - v₀ j| := abs_mul _ _
    have hq : (∑ c, S.primalResidual r v c * (r c - r₀ c)) ≤
        ∑ c, |S.primalResidual r v c| * |r c - r₀ c| := by
      apply Finset.sum_le_sum
      intro c _
      calc
        S.primalResidual r v c * (r c - r₀ c)
            ≤ |S.primalResidual r v c * (r c - r₀ c)| := le_abs_self _
        _ = |S.primalResidual r v c| * |r c - r₀ c| := abs_mul _ _
    linarith
  linarith

end BlockFlow.Rbcd.SaddleSystem

namespace BlockFlow

-- Sketch: for t ≥ 0 with 2^j − 1 ≤ t < 2^(j+1) − 1 (j = level t): H t ≤ j + 1 and
-- j ≤ logb 2 (1 + t) (2^j ≤ 1 + t). Oddness for t < 0 (`H_neg`).
/-- `|H t| ≤ log₂(1 + |t|) + 1`. -/
theorem abs_H_le_log (t : ℝ) : |H t| ≤ Real.logb 2 (1 + |t|) + 1 := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hnonneg_case : ∀ s : ℝ, 0 ≤ s →
      H s ≤ Real.logb 2 (1 + s) + 1 := by
    intro s hs
    set L := Real.logb 2 (1 + s)
    have hpos : 0 < 1 + s := by linarith
    have hLnn : 0 ≤ L := Real.logb_nonneg h2 (by linarith)
    let k := Nat.floor L
    have hkle : (k : ℝ) ≤ L := Nat.floor_le hLnn
    have hklt : L < (k : ℝ) + 1 := Nat.lt_floor_add_one L
    have hhi : 1 + s < (2 : ℝ) ^ (k + 1) := by
      have h := (Real.logb_lt_iff_lt_rpow h2 hpos).mp hklt
      have hcast : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, Real.rpow_natCast] at h
      exact h
    have hlt : s < (2 : ℝ) ^ (k + 1) - 1 := by linarith
    have hmono := H_strictMono.monotone (le_of_lt hlt)
    rw [H_on_powers] at hmono
    push_cast at hmono
    linarith
  cases le_total 0 t with
  | inl ht =>
      have hHnn : 0 ≤ H t := H_nonneg_of_nonneg ht
      rw [abs_of_nonneg hHnn]
      simpa [abs_of_nonneg ht] using hnonneg_case t ht
  | inr ht =>
      have hnt : 0 ≤ -t := by linarith
      have hbound := hnonneg_case (-t) hnt
      have hHt_nonpos : H t ≤ 0 := H_nonpos_of_nonpos ht
      have habs : |H t| = H (-t) := by
        rw [abs_of_nonpos hHt_nonpos]
        exact (H_neg t).symm
      rw [habs]
      have hts : |t| = -t := abs_of_nonpos ht
      rwa [hts]

-- Sketch: by evenness (`Phi1_even`) take s ≥ 0. Phi1 s = ∫₀ˢ H ≤ s · H s (H monotone,
-- `intervalIntegral.integral_mono_on` with the constant H s) ≤ s (log₂(1 + s) + 1) by
-- `abs_H_le_log`.
/-- `Φ₁(s) ≤ |s| (log₂(1 + |s|) + 1)`. -/
theorem Phi1_le (s : ℝ) : Phi1 s ≤ |s| * (Real.logb 2 (1 + |s|) + 1) := by
  have hnonneg_case : ∀ t : ℝ, 0 ≤ t →
      Phi1 t ≤ t * (Real.logb 2 (1 + t) + 1) := by
    intro t ht
    have hInt : Phi1 t = ∫ u in (0 : ℝ)..t, H u := rfl
    have hintH : IntervalIntegrable H MeasureTheory.volume (0 : ℝ) t :=
      H_continuous.intervalIntegrable _ _
    have hintc : IntervalIntegrable (fun _ : ℝ => H t) MeasureTheory.volume (0 : ℝ) t :=
      intervalIntegrable_const
    have hmono : (∫ u in (0 : ℝ)..t, H u) ≤ ∫ u in (0 : ℝ)..t, H t := by
      apply intervalIntegral.integral_mono_on ht hintH hintc
      intro u hu
      exact H_strictMono.monotone hu.2
    have hconst : (∫ u in (0 : ℝ)..t, H t) = H t * t := by
      rw [intervalIntegral.integral_const]
      ring
    have hHle : H t ≤ Real.logb 2 (1 + t) + 1 := by
      have h := abs_H_le_log t
      rw [abs_of_nonneg ht] at h
      exact le_trans (le_abs_self (H t)) h
    rw [hInt]
    calc
      (∫ u in (0 : ℝ)..t, H u) ≤ H t * t := by rw [← hconst]; exact hmono
      _ ≤ (Real.logb 2 (1 + t) + 1) * t := by
        exact mul_le_mul_of_nonneg_right hHle ht
      _ = t * (Real.logb 2 (1 + t) + 1) := by ring
  cases le_total 0 s with
  | inl hs =>
      have h := hnonneg_case s hs
      simpa [abs_of_nonneg hs] using h
  | inr hs =>
      have hnt : 0 ≤ -s := by linarith
      have h := hnonneg_case (-s) hnt
      have hts : |s| = -s := abs_of_nonpos hs
      rw [← Phi1_even s, hts]
      exact h

-- Sketch: sum `Phi1_le` over coordinates; each `log₂(1 + |x_i|) ≤ log₂(1 + ‖x‖₁)` (monotone
-- logb), then factor out.
/-- `Φ(x) ≤ ‖x‖₁ (log₂(1 + ‖x‖₁) + 1)`. -/
theorem Phi_le {d : ℕ} (x : Fin d → ℝ) :
    Phi x ≤ (∑ i, |x i|) * (Real.logb 2 (1 + ∑ i, |x i|) + 1) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  unfold Phi
  calc
    (∑ i, Phi1 (x i)) ≤
        ∑ i, |x i| * (Real.logb 2 (1 + |x i|) + 1) := by
      apply Finset.sum_le_sum
      intro i _
      exact Phi1_le (x i)
    _ ≤ ∑ i, |x i| * (Real.logb 2 (1 + ∑ j, |x j|) + 1) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg (x i))
      have hle : |x i| ≤ ∑ j, |x j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
      have hlog : Real.logb 2 (1 + |x i|) ≤ Real.logb 2 (1 + ∑ j, |x j|) := by
        apply Real.logb_le_logb_of_le h2
        · positivity
        · linarith
      linarith
    _ = (∑ i, |x i|) * (Real.logb 2 (1 + ∑ i, |x i|) + 1) := by
      rw [Finset.sum_mul]

end BlockFlow
