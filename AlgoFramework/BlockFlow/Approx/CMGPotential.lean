import BlockFlow.Approx.CMGMix

/-!
# Cut-matching: potential drop for a fixed projection (LRW Lemma
`potential-reduction-before-projection`, App. A.3) — task X4g1

Deterministic linear algebra. `F' = fmUpdate d F cM` with a symmetric nonnegative matching `cM`
supported on the new active set `An ⊆ Ap`, of degrees `Σ_v cM u v ≤ d u`. Then
`ψ_{Ap}(F) − ψ_{An}(F') ≥ ¼ Σ_{u,v} cM u v ‖F(u)/d(u) − F(v)/d(v)‖² +
  Σ_{u ∈ Ap ∖ An} d(u) ‖F(u)/d(u) − μ_{Ap}(F)‖²`
(the sum over ordered pairs; LRW's ½ is over unordered pairs).

Frozen (manager-written).
-/

namespace BlockFlow.Approx

open Finset

variable {n : ℕ}

private lemma weighted_mean_min {n : ℕ} (d : Fin n → ℝ) (S : Finset (Fin n))
    (hd : ∀ u, 0 < d u) (a : Fin n → ℝ) (m : ℝ) (hS : S.Nonempty) :
    (∑ u ∈ S, d u * (a u - (∑ u ∈ S, d u * a u) / (∑ u ∈ S, d u)) ^ 2) ≤
      ∑ u ∈ S, d u * (a u - m) ^ 2 := by
  set D := ∑ u ∈ S, d u with hD
  set M0 := ∑ u ∈ S, d u * a u with hM0
  have hDpos : 0 < D := Finset.sum_pos (fun u _ => hd u) hS
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have hdiff : (∑ u ∈ S, d u * (a u - m) ^ 2) -
      (∑ u ∈ S, d u * (a u - M0 / D) ^ 2) = D * (M0 / D - m) ^ 2 := by
    have hterm : ∀ u, d u * (a u - m) ^ 2 - d u * (a u - M0 / D) ^ 2 =
        d u * (2 * a u * (M0 / D - m) + (m ^ 2 - (M0 / D) ^ 2)) := by
      intro u; ring
    rw [← Finset.sum_sub_distrib]
    simp_rw [hterm, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ u ∈ S, d u * (2 * a u * (M0 / D - m))) =
        2 * (M0 / D - m) * M0 := by
      rw [hM0]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    have h2 : (∑ u ∈ S, d u * (m ^ 2 - (M0 / D) ^ 2)) =
        (m ^ 2 - (M0 / D) ^ 2) * D := by
      rw [hD]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    rw [h1, h2]
    field_simp [hDne]
    ring
  have hnonneg : 0 ≤ D * (M0 / D - m) ^ 2 := mul_nonneg hDpos.le (sq_nonneg _)
  linarith

private lemma fmMean_eq_weighted {n : ℕ} (d : Fin n → ℝ) (hd : ∀ u, 0 < d u)
    (F : Fin n → Fin n → ℝ) (S : Finset (Fin n)) (w : Fin n) :
    (∑ u ∈ S, d u * (F u w / d u)) / (∑ u ∈ S, d u) = fmMean d F S w := by
  unfold fmMean
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  field_simp [ne_of_gt (hd u)]

private lemma fmPot_mean_le {n : ℕ} (d : Fin n → ℝ) (hd : ∀ u, 0 < d u)
    (F : Fin n → Fin n → ℝ) (S : Finset (Fin n)) (M : Fin n → ℝ) :
    fmPot d F S ≤ ∑ u ∈ S, d u * ∑ w, (F u w / d u - M w) ^ 2 := by
  by_cases hS : S.Nonempty
  · unfold fmPot
    calc
      (∑ u ∈ S, d u * ∑ w, (F u w / d u - fmMean d F S w) ^ 2)
          = ∑ w, ∑ u ∈ S, d u * (F u w / d u - fmMean d F S w) ^ 2 := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
      _ ≤ ∑ w, ∑ u ∈ S, d u * (F u w / d u - M w) ^ 2 := by
            apply Finset.sum_le_sum
            intro w _
            have hwm := weighted_mean_min d S hd (fun u => F u w / d u) (M w) hS
            rw [← fmMean_eq_weighted d hd F S w]
            exact hwm
      _ = ∑ u ∈ S, d u * ∑ w, (F u w / d u - M w) ^ 2 := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp [fmPot]

private lemma col_energy {n : ℕ} (d : Fin n → ℝ) (hd : ∀ u, 1 ≤ d u)
    (c : Fin n → Fin n → ℝ) (hc0 : ∀ u v, 0 ≤ c u v)
    (hcsym : ∀ u v, c u v = c v u) (hdeg : ∀ u, ∑ v, c u v ≤ d u) (y : Fin n → ℝ) :
    (∑ u, ∑ v, c u v * (y u - y v) ^ 2) / 4 ≤
      ∑ u, (d u * y u ^ 2 -
        d u * (y u - (1 / (2 * d u)) * ∑ v, c u v * (y u - y v)) ^ 2) := by
  set A : Fin n → ℝ := fun u => ∑ v, c u v * (y u - y v) with hA
  set E : ℝ := ∑ u, ∑ v, c u v * (y u - y v) ^ 2 with hE
  have hdpos : ∀ u, 0 < d u := fun u => by linarith [hd u]
  have hterm : ∀ u, d u * y u ^ 2 -
      d u * (y u - (1 / (2 * d u)) * A u) ^ 2 =
      y u * A u - A u ^ 2 / (4 * d u) := by
    intro u
    rw [hA]
    field_simp [ne_of_gt (hdpos u)]
    ring
  have hP : (∑ u, y u * A u) = E / 2 := by
    have hP1 : (∑ u, y u * A u) =
        ∑ u, ∑ v, c u v * (y u ^ 2 - y u * y v) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [hA]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    have hsym : (∑ u, ∑ v, c u v * y v ^ 2) = ∑ u, ∑ v, c u v * y u ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      rw [hcsym v u]
    have hE1 : E = ∑ u, ∑ v, (c u v * y u ^ 2 + c u v * y v ^ 2 -
        2 * (c u v * y u * y v)) := by
      rw [hE]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ring
    rw [hP1, hE1]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsym]
    have hL : (∑ u, ∑ v, c u v * (y u ^ 2 - y u * y v)) =
        (∑ u, ∑ v, c u v * y u ^ 2) - ∑ u, ∑ v, c u v * y u * y v := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_assoc]
    rw [hL]
    have hB2 : (∑ u, ∑ v, 2 * (c u v * y u * y v)) =
        2 * (∑ u, ∑ v, c u v * y u * y v) := by
      simp_rw [Finset.mul_sum]
    rw [hB2]
    ring
  have hbound : ∀ u, A u ^ 2 / d u ≤ ∑ v, c u v * (y u - y v) ^ 2 := by
    intro u
    have hCS : A u ^ 2 ≤ (∑ v, c u v) * (∑ v, c u v * (y u - y v) ^ 2) := by
      rw [hA]
      exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (fun v _ => hc0 u v)
        (fun v _ => mul_nonneg (hc0 u v) (sq_nonneg _))
        (fun v _ => le_of_eq (by ring))
    rw [div_le_iff₀ (hdpos u)]
    have hsum_nonneg : 0 ≤ ∑ v, c u v * (y u - y v) ^ 2 :=
      Finset.sum_nonneg fun v _ => mul_nonneg (hc0 u v) (sq_nonneg _)
    calc
      A u ^ 2 ≤ (∑ v, c u v) * (∑ v, c u v * (y u - y v) ^ 2) := hCS
      _ ≤ d u * (∑ v, c u v * (y u - y v) ^ 2) :=
        mul_le_mul_of_nonneg_right (hdeg u) hsum_nonneg
      _ = (∑ v, c u v * (y u - y v) ^ 2) * d u := by ring
  have hsum_bound : (∑ u, A u ^ 2 / (4 * d u)) ≤ E / 4 := by
    have h1 : (∑ u, A u ^ 2 / (4 * d u)) = (1 / 4) * ∑ u, A u ^ 2 / d u := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      field_simp [ne_of_gt (hdpos u)]
    rw [h1]
    have hsumu : (∑ u, A u ^ 2 / d u) ≤ E := by
      rw [hE]
      exact Finset.sum_le_sum fun u _ => hbound u
    nlinarith
  calc
    E / 4 ≤ (∑ u, y u * A u) - ∑ u, A u ^ 2 / (4 * d u) := by
      rw [hP]
      linarith [hsum_bound]
    _ = ∑ u, (y u * A u - A u ^ 2 / (4 * d u)) := by rw [Finset.sum_sub_distrib]
    _ = ∑ u, (d u * y u ^ 2 -
        d u * (y u - (1 / (2 * d u)) * A u) ^ 2) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [hterm u]

-- Sketch (simpler than LRW's trace fact): ψ_{An}(F') ≤ Σ_{u ∈ An} d‖F'(u)/d − μ_{Ap}(F)‖²
-- (the mean minimizes); F' = F off An; so it suffices, column by column (fix w, x_u =
-- d(u)^{-1/2}(F(u,w) − d(u) μ(w))), to show ‖x‖² − ‖(I − K/2)x‖² ≥ ½ xᵀKx with K = D^{-1/2} L D^{-1/2}
-- (L the Laplacian of cM; note F' − F = −(1/2) D^{1/2} K D^{-1/2}(F − Dμ) because L·1 = 0).
-- ‖x‖² − ‖(I − K/2)x‖² = xᵀKx − ¼‖Kx‖², and ‖Kx‖² ≤ 2 xᵀKx because 0 ⪯ K ⪯ 2I
-- (xᵀLx = ½ Σ c (x_u − x_v)² ≤ 2 Σ deg x² ≤ 2 Σ d x²; for K² ⪯ 2K use the spectral theorem
-- `Matrix.IsHermitian.spectral_theorem` or a direct Cauchy–Schwarz on K = Σ_e c_e k_e k_eᵀ).
-- Finally xᵀKx summed over w equals ½ Σ_{u,v} cM u v ‖F(u)/d(u) − F(v)/d(v)‖².
theorem fm_pot_drop (d : Fin n → ℝ) (hd : ∀ v, 1 ≤ d v) (F : Fin n → Fin n → ℝ)
    (Ap An : Finset (Fin n)) (hAn : An ⊆ Ap) (cM : Fin n → Fin n → ℝ)
    (hM0 : ∀ u v, 0 ≤ cM u v) (hMsym : ∀ u v, cM u v = cM v u)
    (hMsupp : ∀ u v, cM u v ≠ 0 → u ∈ An ∧ v ∈ An) (hMdeg : ∀ u, ∑ v, cM u v ≤ d u) :
    (∑ u, ∑ v, cM u v * ∑ w, (F u w / d u - F v w / d v) ^ 2) / 4 +
        ∑ u ∈ Ap \ An, d u * ∑ w, (F u w / d u - fmMean d F Ap w) ^ 2 ≤
      fmPot d F Ap - fmPot d (fmUpdate d F cM) An := by
  let μ : Fin n → ℝ := fun w => fmMean d F Ap w
  let F' : Fin n → Fin n → ℝ := fmUpdate d F cM
  let y : Fin n → Fin n → ℝ := fun u w => F u w / d u - μ w
  let y' : Fin n → Fin n → ℝ := fun u w => F' u w / d u - μ w
  have hdpos : ∀ u, 0 < d u := fun u => by linarith [hd u]
  have hdne : ∀ u, d u ≠ 0 := fun u => ne_of_gt (hdpos u)
  have hy' : ∀ u w, y' u w = y u w -
      (1 / (2 * d u)) * ∑ v, cM u v * (y u w - y v w) := by
    intro u w
    unfold y' y F'
    simp only [fmUpdate]
    have hinner : ∀ v,
        (F u w / d u - μ w) - (F v w / d v - μ w) =
        F u w / d u - F v w / d v := by
      intro v; ring
    simp_rw [hinner]
    set S := ∑ v, cM u v / 2 * (F v w / d v - F u w / d u) with hS
    have hSneg : S = -∑ v, cM u v / 2 * (F u w / d u - F v w / d v) := by
      rw [hS, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro v _
      ring
    have hSdiv : (∑ v, cM u v / 2 * (F u w / d u - F v w / d v)) / d u =
        (1 / (2 * d u)) * ∑ v, cM u v * (F u w / d u - F v w / d v) := by
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro v _
      field_simp [hdne u]
    rw [hSneg]
    have hnum : F u w + -∑ v, cM u v / 2 * (F u w / d u - F v w / d v) =
        F u w - ∑ v, cM u v / 2 * (F u w / d u - F v w / d v) := by ring
    rw [hnum, sub_div, hSdiv]
    ring
  have hrow0 : ∀ u, u ∉ An → ∀ v, cM u v = 0 := by
    intro u hu v
    by_contra h
    exact hu (hMsupp u v h).1
  have hmean : fmPot d F' An ≤
      ∑ u ∈ An, d u * ∑ w, y' u w ^ 2 :=
    fmPot_mean_le d hdpos F' An μ
  have hFpot : fmPot d F Ap = ∑ u ∈ Ap, d u * ∑ w, y u w ^ 2 := by
    unfold fmPot y μ
    rfl
  have hcol : ∀ w,
      (∑ u, ∑ v, cM u v * (y u w - y v w) ^ 2) / 4 ≤
        ∑ u ∈ An, d u * (y u w ^ 2 - y' u w ^ 2) := by
    intro w
    have hc := col_energy d hd cM hM0 hMsym hMdeg (fun u => y u w)
    have heq : (∑ u, (d u * y u w ^ 2 -
        d u * (y u w - (1 / (2 * d u)) * ∑ v, cM u v * (y u w - y v w)) ^ 2)) =
        ∑ u, d u * (y u w ^ 2 - y' u w ^ 2) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [hy' u w]
      ring
    rw [heq] at hc
    have hzero : ∀ u, u ∉ An → d u * (y u w ^ 2 - y' u w ^ 2) = 0 := by
      intro u hu
      have hF'eq : F' u w = F u w := by
        unfold F' fmUpdate
        have hsum0 : (∑ v, cM u v / 2 * (F v w / d v - F u w / d u)) = 0 := by
          apply Finset.sum_eq_zero
          intro v _
          rw [hrow0 u hu v, zero_div, zero_mul]
        rw [hsum0, add_zero]
      have hy'eq : y' u w = y u w := by
        unfold y' y
        rw [hF'eq]
      rw [hy'eq, sub_self, mul_zero]
    have hsumAn : (∑ u ∈ An, d u * (y u w ^ 2 - y' u w ^ 2)) =
        ∑ u, d u * (y u w ^ 2 - y' u w ^ 2) :=
      Finset.sum_subset (Finset.subset_univ An)
        (fun u _ hu => hzero u hu)
    rw [← hsumAn] at hc
    exact hc
  have hcolsum :
      (∑ w, ∑ u, ∑ v, cM u v * (y u w - y v w) ^ 2) / 4 ≤
        ∑ u ∈ An, d u * (∑ w, y u w ^ 2 - ∑ w, y' u w ^ 2) := by
    have h := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) => hcol w)
    calc
      (∑ w, ∑ u, ∑ v, cM u v * (y u w - y v w) ^ 2) / 4
          = ∑ w, (∑ u, ∑ v, cM u v * (y u w - y v w) ^ 2) / 4 := by
            rw [Finset.sum_div]
      _ ≤ ∑ w, ∑ u ∈ An, d u * (y u w ^ 2 - y' u w ^ 2) := h
      _ = ∑ u ∈ An, d u * (∑ w, y u w ^ 2 - ∑ w, y' u w ^ 2) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro u _
            rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hEtarget :
      (∑ w, ∑ u, ∑ v, cM u v * (y u w - y v w) ^ 2) =
        ∑ u, ∑ v, cM u v * ∑ w, (F u w / d u - F v w / d v) ^ 2 := by
    have hdiff : ∀ u v w, F u w / d u - F v w / d v = y u w - y v w := by
      intro u v w
      unfold y
      ring
    calc
      (∑ w, ∑ u, ∑ v, cM u v * (y u w - y v w) ^ 2)
          = ∑ u, ∑ w, ∑ v, cM u v * (y u w - y v w) ^ 2 := Finset.sum_comm
      _ = ∑ u, ∑ v, ∑ w, cM u v * (y u w - y v w) ^ 2 := by
            apply Finset.sum_congr rfl
            intro u _
            exact Finset.sum_comm
      _ = ∑ u, ∑ v, cM u v * ∑ w, (F u w / d u - F v w / d v) ^ 2 := by
            apply Finset.sum_congr rfl
            intro u _
            apply Finset.sum_congr rfl
            intro v _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro w _
            rw [hdiff u v w]
  let A := ∑ u ∈ Ap, d u * ∑ w, y u w ^ 2
  let B := ∑ u ∈ An, d u * ∑ w, y' u w ^ 2
  let Rem := ∑ u ∈ Ap \ An, d u * ∑ w, y u w ^ 2
  have hdecomp :
      A - B = Rem +
        ∑ u ∈ An, d u * (∑ w, y u w ^ 2 - ∑ w, y' u w ^ 2) := by
    have hAp : A = Rem + ∑ u ∈ An, d u * ∑ w, y u w ^ 2 := by
      unfold A Rem
      rw [← Finset.sum_sdiff hAn]
    have hsplitAn : (∑ u ∈ An, d u * ∑ w, y u w ^ 2) =
        B + ∑ u ∈ An, d u * (∑ w, y u w ^ 2 - ∑ w, y' u w ^ 2) := by
      unfold B
      calc
        (∑ u ∈ An, d u * ∑ w, y u w ^ 2)
            = ∑ u ∈ An, (d u * ∑ w, y' u w ^ 2 +
                d u * (∑ w, y u w ^ 2 - ∑ w, y' u w ^ 2)) := by
              apply Finset.sum_congr rfl
              intro u _
              ring
        _ = (∑ u ∈ An, d u * ∑ w, y' u w ^ 2) +
              ∑ u ∈ An, d u * (∑ w, y u w ^ 2 - ∑ w, y' u w ^ 2) := by
              rw [Finset.sum_add_distrib]
    rw [hAp, hsplitAn]
    ring
  have hRemEq : Rem =
      ∑ u ∈ Ap \ An, d u * ∑ w, (F u w / d u - fmMean d F Ap w) ^ 2 := by
    unfold Rem y μ
    rfl
  have hEhalf :
      (∑ u, ∑ v, cM u v * ∑ w, (F u w / d u - F v w / d v) ^ 2) / 4 +
          Rem ≤ fmPot d F Ap - fmPot d F' An := by
    calc
      (∑ u, ∑ v, cM u v * ∑ w, (F u w / d u - F v w / d v) ^ 2) / 4 + Rem
          = (∑ w, ∑ u, ∑ v, cM u v * (y u w - y v w) ^ 2) / 4 + Rem := by
              rw [← hEtarget]
      _ ≤ (∑ u ∈ An, d u * (∑ w, y u w ^ 2 - ∑ w, y' u w ^ 2)) + Rem := by
              linarith [hcolsum]
      _ = A - B := by
              rw [add_comm]
              exact hdecomp.symm
      _ ≤ fmPot d F Ap - fmPot d F' An := by
              have hAeq : fmPot d F Ap = A := hFpot
              have hB : fmPot d F' An ≤ B := hmean
              rw [hAeq]
              linarith
  rwa [hRemEq] at hEhalf

end BlockFlow.Approx
