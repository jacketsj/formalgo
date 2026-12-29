import BlockFlow.Rbcd.Progress

/-!
# Explicit progress bounds for an approximate solution (paper §4 "Progress"), task P8b3

Combines the progress inequality (P8b1), `|x| ≤ 1 + Φ₁(x)` (G1) and `Φ(x) ≤ ‖x‖₁(log₂(1+‖x‖₁)+1)`
(P8b1) into explicit bounds, with no asymptotics. Let `(r₀, v₀)` be the moves to the center
with `Σ|r₀| ≤ Br`, `Σ|v₀| ≤ Bv`, and let `(r, v)` have all residual coordinates `≤ η` with
`2η ≤ µ`. Then
* `Π := Σ (F r − F r₀)(r − r₀) ≤ µ·Ψ₀ + η·(N + p + Br + Bv)`, and
* `Φ r + Φ v ≤ 2 Ψ₀ + (2η/µ)(N + p + Br + Bv)`,
with `Ψ₀ = Br(log₂(1+Br)+1) + Bv(log₂(1+Bv)+1)`. In the IPM, `Π = J(X')/(αh²)` (P8b2).

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Rbcd.SaddleSystem

open BlockFlow Finset

variable (S : SaddleSystem)

/-- The comparison penalty bound `Ψ₀`. -/
noncomputable def psi0 (Br Bv : ℝ) : ℝ :=
  Br * (Real.logb 2 (1 + Br) + 1) + Bv * (Real.logb 2 (1 + Bv) + 1)

private lemma mul_logb_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * (Real.logb 2 (1 + a) + 1) ≤ b * (Real.logb 2 (1 + b) + 1) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hlog : Real.logb 2 (1 + a) ≤ Real.logb 2 (1 + b) := by
    apply Real.logb_le_logb_of_le h2
    · linarith
    · linarith
  have hca : 0 ≤ Real.logb 2 (1 + a) + 1 := by
    have hnn := Real.logb_nonneg h2 (show (1 : ℝ) ≤ 1 + a by linarith)
    linarith
  have hb : 0 ≤ b := le_trans ha hab
  exact mul_le_mul hab (by linarith) hca hb

private lemma phi_bound {d : ℕ} (x : Fin d → ℝ) {B : ℝ}
    (hB : ∑ i, |x i| ≤ B) :
    Phi x ≤ B * (Real.logb 2 (1 + B) + 1) := by
  have hsum_nonneg : 0 ≤ ∑ i, |x i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg (x i)
  exact le_trans (Phi_le x) (mul_logb_mono hsum_nonneg hB)

private lemma sum_abs_le_card_add_Phi {d : ℕ} (x : Fin d → ℝ) :
    ∑ i, |x i| ≤ (d : ℝ) + Phi x := by
  calc
    (∑ i, |x i|) ≤ ∑ i, (1 + Phi1 (x i)) := by
      apply Finset.sum_le_sum
      intro i _
      exact abs_le_one_add_Phi1 (x i)
    _ = (d : ℝ) + Phi x := by
      unfold Phi
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp

private lemma abs_sub_le_abs_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [sub_eq_add_neg]
  exact le_trans (abs_add_le a (-b)) (by rw [abs_neg])

-- Sketch: From `progress`: Π + µ(Φr + Φv) ≤ µ(Φr₀ + Φv₀) + η Σ|v − v₀| + η Σ|r − r₀|.
-- `Φr₀ + Φv₀ ≤ psi0 Br Bv`: `BlockFlow.Phi_le` and monotonicity of t ↦ t(log₂(1+t)+1) on t ≥ 0
-- (prove: product of nonnegative monotone functions). Triangle inequality and
-- `BlockFlow.abs_le_one_add_Phi1` summed: Σ|r − r₀| ≤ Σ|r| + Br ≤ N + Φ r + Br, likewise for v
-- (`Fintype.card (Fin N) = N`). So Π + (µ − η)(Φr + Φv) ≤ µ psi0 + η(N + p + Br + Bv). Since
-- µ − η ≥ µ/2 > 0 and Φ ≥ 0 (`Phi1_nonneg`), both claims follow (the second: if Π can be
-- negative, use Π ≥ 0, which holds because F is monotone on the domain: `F_mono` with r, r₀ ∈ Dom).
/-- Explicit progress bounds for an approximate solution. -/
theorem progress_bounds {r v r₀ v₀ : _} (hr : S.Dom r) (hr₀ : S.Dom r₀)
    (h0p : ∀ j, S.g j + S.MT r₀ j = 0) (h0d : ∀ c, S.F r₀ c - S.Mv v₀ c = 0)
    {Br Bv η : ℝ} (hBr : ∑ c, |r₀ c| ≤ Br) (hBv : ∑ j, |v₀ j| ≤ Bv)
    (hη : 0 ≤ η) (hημ : 2 * η ≤ S.mu)
    (hres_p : ∀ j, |S.priceResidual r v j| ≤ η) (hres_d : ∀ c, |S.primalResidual r v c| ≤ η) :
    (∑ c, (S.F r c - S.F r₀ c) * (r c - r₀ c)) ≤
        S.mu * psi0 Br Bv + η * (S.N + S.p + Br + Bv) ∧
      Phi r + Phi v ≤ 2 * psi0 Br Bv + 2 * η / S.mu * (S.N + S.p + Br + Bv) := by
  let Pi : ℝ := ∑ c, (S.F r c - S.F r₀ c) * (r c - r₀ c)
  let P : ℝ := Phi r + Phi v
  let C : ℝ := (S.N : ℝ) + (S.p : ℝ) + Br + Bv
  have hprog := progress S (r := r) (v := v) (r₀ := r₀) (v₀ := v₀) h0p h0d
  have hP_nonneg : 0 ≤ P := by
    have hr := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => Phi1_nonneg (r c)
    have hv := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => Phi1_nonneg (v j)
    simp only [P, Phi]
    linarith
  have hDp : (∑ j, |S.priceResidual r v j| * |v j - v₀ j|) ≤
      η * ∑ j, |v j - v₀ j| := by
    calc
      (∑ j, |S.priceResidual r v j| * |v j - v₀ j|) ≤
          ∑ j, η * |v j - v₀ j| := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_right (hres_p j) (abs_nonneg _)
      _ = η * ∑ j, |v j - v₀ j| := by rw [Finset.mul_sum]
  have hDd : (∑ c, |S.primalResidual r v c| * |r c - r₀ c|) ≤
      η * ∑ c, |r c - r₀ c| := by
    calc
      (∑ c, |S.primalResidual r v c| * |r c - r₀ c|) ≤
          ∑ c, η * |r c - r₀ c| := by
        apply Finset.sum_le_sum
        intro c _
        exact mul_le_mul_of_nonneg_right (hres_d c) (abs_nonneg _)
      _ = η * ∑ c, |r c - r₀ c| := by rw [Finset.mul_sum]
  have hsumv : (∑ j, |v j - v₀ j|) ≤ Phi v + Bv + (S.p : ℝ) := by
    calc
      (∑ j, |v j - v₀ j|) ≤ ∑ j, (|v j| + |v₀ j|) := by
        apply Finset.sum_le_sum
        intro j _
        exact abs_sub_le_abs_add_abs (v j) (v₀ j)
      _ = (∑ j, |v j|) + ∑ j, |v₀ j| := by rw [Finset.sum_add_distrib]
      _ ≤ ((S.p : ℝ) + Phi v) + Bv := by
        have hv := sum_abs_le_card_add_Phi v
        linarith
      _ = Phi v + Bv + (S.p : ℝ) := by ring
  have hsumr : (∑ c, |r c - r₀ c|) ≤ Phi r + Br + (S.N : ℝ) := by
    calc
      (∑ c, |r c - r₀ c|) ≤ ∑ c, (|r c| + |r₀ c|) := by
        apply Finset.sum_le_sum
        intro c _
        exact abs_sub_le_abs_add_abs (r c) (r₀ c)
      _ = (∑ c, |r c|) + ∑ c, |r₀ c| := by rw [Finset.sum_add_distrib]
      _ ≤ ((S.N : ℝ) + Phi r) + Br := by
        have hr := sum_abs_le_card_add_Phi r
        linarith
      _ = Phi r + Br + (S.N : ℝ) := by ring
  have hD : (∑ j, |S.priceResidual r v j| * |v j - v₀ j|) +
      (∑ c, |S.primalResidual r v c| * |r c - r₀ c|) ≤ η * (P + C) := by
    have hsum : (∑ j, |v j - v₀ j|) + ∑ c, |r c - r₀ c| ≤ P + C := by
      simp only [P, C]
      linarith
    calc
      (∑ j, |S.priceResidual r v j| * |v j - v₀ j|) +
          (∑ c, |S.primalResidual r v c| * |r c - r₀ c|)
          ≤ η * ∑ j, |v j - v₀ j| + η * ∑ c, |r c - r₀ c| :=
            add_le_add hDp hDd
      _ = η * ((∑ j, |v j - v₀ j|) + ∑ c, |r c - r₀ c|) := by ring
      _ ≤ η * (P + C) := mul_le_mul_of_nonneg_left hsum hη
  have hP0 : Phi r₀ + Phi v₀ ≤ psi0 Br Bv := by
    have hr₀ := phi_bound r₀ hBr
    have hv₀ := phi_bound v₀ hBv
    simp only [psi0]
    linarith
  have hkey : Pi + S.mu * P ≤ S.mu * psi0 Br Bv + η * (P + C) := by
    have hprog' : Pi + S.mu * P ≤ S.mu * (Phi r₀ + Phi v₀) +
        (∑ j, |S.priceResidual r v j| * |v j - v₀ j|) +
        ∑ c, |S.primalResidual r v c| * |r c - r₀ c| := hprog
    have hm0 : S.mu * (Phi r₀ + Phi v₀) ≤ S.mu * psi0 Br Bv :=
      mul_le_mul_of_nonneg_left hP0 (le_of_lt S.mu_pos)
    have hDD : (∑ j, |S.priceResidual r v j| * |v j - v₀ j|) +
        (∑ c, |S.primalResidual r v c| * |r c - r₀ c|) ≤ η * (P + C) := hD
    linarith
  have hkey2 : Pi + (S.mu - η) * P ≤ S.mu * psi0 Br Bv + η * C := by
    have hdist : η * (P + C) = η * P + η * C := by ring
    have hsub : S.mu * P - η * P = (S.mu - η) * P := by ring
    linarith
  have hmu_eta_nonneg : 0 ≤ S.mu - η := by
    have hle : η ≤ S.mu := by linarith
    linarith
  have hclaim1 : Pi ≤ S.mu * psi0 Br Bv + η * C := by
    have hnn : 0 ≤ (S.mu - η) * P := mul_nonneg hmu_eta_nonneg hP_nonneg
    linarith
  have hPi_nonneg : 0 ≤ Pi := by
    have h := S.F_mono r r₀ hr hr₀
    simpa [Pi] using h
  have hhalf : (S.mu / 2) * P ≤ S.mu * psi0 Br Bv + η * C := by
    have hle : S.mu / 2 ≤ S.mu - η := by linarith
    have h := mul_le_mul_of_nonneg_right hle hP_nonneg
    linarith
  have hclaim2 : P ≤ 2 * psi0 Br Bv + 2 * η / S.mu * C := by
    have hpos : 0 < 2 / S.mu := by
      have h2 : (0 : ℝ) < 2 := by norm_num
      exact div_pos h2 S.mu_pos
    have hmu_ne : S.mu ≠ 0 := ne_of_gt S.mu_pos
    have hmul := mul_le_mul_of_nonneg_left hhalf (le_of_lt hpos)
    calc
      P = (2 / S.mu) * ((S.mu / 2) * P) := by
        field_simp [hmu_ne]
      _ ≤ (2 / S.mu) * (S.mu * psi0 Br Bv + η * C) := hmul
      _ = 2 * psi0 Br Bv + 2 * η / S.mu * C := by
        field_simp [hmu_ne]
  constructor
  · simpa [Pi] using hclaim1
  · simpa [P] using hclaim2

end BlockFlow.Rbcd.SaddleSystem
