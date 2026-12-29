import BlockFlow.Ipm.RefineParams
import BlockFlow.Ipm.ResParams

/-!
# A3j: parameters for the trim-then-refine step (task A3j; part of C-A3)

The refinement step is applied to a TRIMMED point, whose bounds are inflated (paper Lemma 3.1:
`J = O(Γ)`, `‖We‖₁ = O(√(mΓ))`). With `ℓ ≥ 100` the explicit P8 bound contracts far more than 2:
* `moveBv_le12`: with `wres ≤ 12√(mΓ)` still `Bv ≤ 290 m` (so `Br + Bv ≤ 300 m`, `psi0_le` applies);
* `J_tenth`: the explicit bound is `≤ Γ/10`;
* `res_tenth`: the weighted residual bound is `≤ √(m·Γ/10)`.

Frozen (manager-written).
-/

namespace BlockFlow.Ipm.Saddle

open BlockFlow

private lemma a3j_sqrt_mulΓ_div_le {m Γ h : ℝ} (hm : 0 < m) (hΓ : 0 < Γ)
    (hh : Real.sqrt (Γ / m) ≤ h) :
    Real.sqrt (m * Γ) / h ≤ m := by
  have hhpos : 0 < h := lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos hΓ hm)) hh
  have heq : Real.sqrt (m * Γ) = m * Real.sqrt (Γ / m) := by
    have hsub : m * Γ = m ^ 2 * (Γ / m) := by
      field_simp [hm.ne']
    rw [hsub, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le]
  rw [heq, div_le_iff₀ hhpos]
  nlinarith [mul_le_mul_of_nonneg_left hh hm.le]

private lemma a3j_Γ_div_le_sqrt_mulΓ {m Γ h : ℝ} (hm : 0 < m) (hΓ : 0 < Γ)
    (hh : Real.sqrt (Γ / m) ≤ h) :
    Γ / h ≤ Real.sqrt (m * Γ) := by
  have hhpos : 0 < h := lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos hΓ hm)) hh
  have heq : Real.sqrt (m * Γ) * Real.sqrt (Γ / m) = Γ := by
    rw [← Real.sqrt_mul (mul_nonneg hm.le hΓ.le)]
    have hsub : m * Γ * (Γ / m) = Γ ^ 2 := by
      field_simp [hm.ne']
    rw [hsub, Real.sqrt_sq hΓ.le]
  rw [div_le_iff₀ hhpos]
  nlinarith [mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg (m * Γ))]

private lemma a3j_sqrt_mulΓ_le' {m Γ : ℝ} (hm : 0 < m) (_hΓ : 0 < Γ) (hΓm : Γ ≤ 50 * m) :
    Real.sqrt (m * Γ) ≤ 71 / 10 * m := by
  have hml : m * Γ ≤ (71 / 10 * m) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hΓm hm.le, sq_nonneg m]
  exact (Real.sqrt_le_iff (x := m * Γ) (y := 71 / 10 * m)).2
    ⟨by positivity, hml⟩

private lemma a3j_moveBv_scale_expand (s L h a b w Gg Γ : ℝ) (hL : L ≠ 0) (hh : h ≠ 0) :
    s / (L * h) * (a + b + w + 12 * L * (Gg + Γ)) =
      s / (L * h) * (a + b) + s / (L * h) * w +
        12 * s * Gg / h + 12 * s * Γ / h := by
  field_simp [hL, hh]
  ring

-- Sketch: as `moveBv_le` (same file structure): (4+4q)/(αh) ≤ √ε/(L h) ≤ √(m/Γ)/L ... term by term
-- √(m/Γ)·Γ ≤ √50·m, √(m/Γ)·√(3mΓ) = √3·m, √(m/Γ)·12√(mΓ) = 12m, 12√(m/Γ)·√(200mΓ/ε)·√ε = 12√200·m,
-- 12√(m/Γ)·Γ ≤ 12√50·m: total ≤ (7.08 + 1.74 + 12 + 169.8 + 84.9) m ≤ 290 m.
theorem moveBv_le12 {I : BlockInstance} {m Γ h α q L ε wres G : ℝ} (hm : 1 ≤ m)
    (hnu : I.nu = 3 * m) (hΓ : 0 < Γ) (hΓm : Γ ≤ 50 * m) (hh : Real.sqrt (Γ / m) ≤ h)
    (hq : 0 ≤ q) (hL : 1 ≤ L) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hα : (4 + 4 * q) * L / Real.sqrt ε ≤ α)
    (hwres : 0 ≤ wres) (hwres' : wres ≤ 12 * Real.sqrt (m * Γ))
    (hG0 : 0 ≤ G) (hG : G ≤ 200 * m / ε) :
    moveBv I Γ h α q L wres G ≤ 290 * m := by
  unfold moveBv
  have hm0 : 0 < m := by linarith
  have hhpos : 0 < h := lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos hΓ hm0)) hh
  have hsqrtε0 : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hβ : 0 < 4 + 4 * q := by linarith
  have hα0 : 0 < α := by
    have : 0 < (4 + 4 * q) * L / Real.sqrt ε :=
      div_pos (mul_pos hβ (by linarith)) hsqrtε0
    linarith
  have hsqrtε_le_one : Real.sqrt ε ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact hε1
  have hsqrtε_nonneg : 0 ≤ Real.sqrt ε := hsqrtε0.le
  have hcoef0 : (4 + 4 * q) / α ≤ Real.sqrt ε / L := by
    rw [div_le_div_iff₀ hα0 (by linarith)]
    have hα' : (4 + 4 * q) * L ≤ Real.sqrt ε * α := by
      have := (div_le_iff₀ hsqrtε0).1 hα
      nlinarith
    nlinarith
  have hcoef : (4 + 4 * q) / (α * h) ≤ Real.sqrt ε / (L * h) := by
    have := div_le_div_of_nonneg_right hcoef0 hhpos.le
    have hlhs : (4 + 4 * q) / (α * h) = (4 + 4 * q) / α / h := by
      field_simp [hα0.ne', hhpos.ne']
    have hrhs : Real.sqrt ε / (L * h) = Real.sqrt ε / L / h := by
      field_simp [(by linarith : L ≠ 0), hhpos.ne']
    rw [hlhs, hrhs]
    exact this
  have hS0 : 0 ≤ (Γ + Real.sqrt (I.nu * Γ)) + wres + 12 * L * (Real.sqrt (G * Γ) + Γ) := by
    have hnu0 : 0 ≤ I.nu := by rw [hnu]; positivity
    have hsqrt0 : 0 ≤ Real.sqrt (I.nu * Γ) := Real.sqrt_nonneg _
    have hsqrtGΓ : 0 ≤ Real.sqrt (G * Γ) := Real.sqrt_nonneg _
    nlinarith [mul_nonneg (show 0 ≤ 12 * L by positivity) (add_nonneg hsqrtGΓ hΓ.le)]
  have hmain := mul_le_mul_of_nonneg_right hcoef hS0
  have hBr := moveBr_le (I := I) hm hnu hΓ hΓm hh
  have hwres_div : wres / h ≤ 12 * m := by
    have h1 : wres / h ≤ 12 * Real.sqrt (m * Γ) / h :=
      div_le_div_of_nonneg_right hwres' hhpos.le
    have h2 : Real.sqrt (m * Γ) / h ≤ m := a3j_sqrt_mulΓ_div_le hm0 hΓ hh
    have h3 : 12 * Real.sqrt (m * Γ) / h ≤ 12 * m := by
      have h4 : 12 * Real.sqrt (m * Γ) / h = 12 * (Real.sqrt (m * Γ) / h) := by ring
      rw [h4]
      exact mul_le_mul_of_nonneg_left h2 (by norm_num)
    linarith
  have hsqrt_mΓ_le := a3j_sqrt_mulΓ_le' hm0 hΓ hΓm
  have hΓ_div : Γ / h ≤ 71 / 10 * m := by
    have := a3j_Γ_div_le_sqrt_mulΓ hm0 hΓ hh
    linarith
  have hGΓ_bound : Real.sqrt ε * Real.sqrt (G * Γ) / h ≤ 1415 / 100 * m := by
    have hGΓ_nonneg : 0 ≤ G * Γ := mul_nonneg hG0 hΓ.le
    have hGle : G * Γ ≤ 200 * m * Γ / ε := by
      have := mul_le_mul_of_nonneg_right hG hΓ.le
      have hcalc : 200 * m / ε * Γ = 200 * m * Γ / ε := by field_simp [hε.ne']
      linarith
    have hsqrt_le : Real.sqrt (G * Γ) ≤ Real.sqrt (200 * m * Γ / ε) :=
      Real.sqrt_le_sqrt hGle
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le hsqrtε_nonneg
    have hcollapse : Real.sqrt ε * Real.sqrt (200 * m * Γ / ε) = Real.sqrt (200 * m * Γ) := by
      rw [← Real.sqrt_mul hε.le]
      congr 1
      field_simp [hε.ne']
    have h1 : Real.sqrt ε * Real.sqrt (G * Γ) / h ≤ Real.sqrt (200 * m * Γ) / h := by
      rw [← hcollapse]
      exact div_le_div_of_nonneg_right hmul hhpos.le
    have h2 : Real.sqrt (200 * m * Γ) / h ≤ 1415 / 100 * m := by
      have hsplit : Real.sqrt (200 * m * Γ) = Real.sqrt 200 * Real.sqrt (m * Γ) := by
        have : 200 * m * Γ = 200 * (m * Γ) := by ring
        rw [this, Real.sqrt_mul (by norm_num)]
      rw [hsplit, mul_div_assoc]
      have hs200 : Real.sqrt 200 ≤ 1415 / 100 := by
        rw [Real.sqrt_le_iff]; norm_num
      have hbase := a3j_sqrt_mulΓ_div_le hm0 hΓ hh
      calc
        Real.sqrt 200 * (Real.sqrt (m * Γ) / h) ≤ 1415 / 100 * (Real.sqrt (m * Γ) / h) := by
          gcongr
        _ ≤ 1415 / 100 * m := by gcongr
    exact le_trans h1 h2
  have hsqrtεΓ_div : Real.sqrt ε * (Γ / h) ≤ 71 / 10 * m := by
    have h1 : Real.sqrt ε * (Γ / h) ≤ 1 * (Γ / h) := by
      gcongr
    have h2 : Γ / h ≤ 71 / 10 * m := hΓ_div
    nlinarith
  have hSsplit :
      (Γ + Real.sqrt (I.nu * Γ)) + wres + 12 * L * (Real.sqrt (G * Γ) + Γ) =
        (Γ + Real.sqrt (I.nu * Γ)) + wres + 12 * L * Real.sqrt (G * Γ) + 12 * L * Γ := by
    ring
  have hscaled : (Real.sqrt ε / (L * h)) *
      ((Γ + Real.sqrt (I.nu * Γ)) + wres + 12 * L * (Real.sqrt (G * Γ) + Γ)) ≤
      Real.sqrt ε / (L * h) * (Γ + Real.sqrt (I.nu * Γ)) +
      Real.sqrt ε / (L * h) * wres +
      12 * Real.sqrt ε * Real.sqrt (G * Γ) / h +
      12 * Real.sqrt ε * Γ / h := by
    have hLne : L ≠ 0 := by linarith
    exact le_of_eq (a3j_moveBv_scale_expand (Real.sqrt ε) L h Γ
      (Real.sqrt (I.nu * Γ)) wres (Real.sqrt (G * Γ)) Γ hLne hhpos.ne')
  have hcoefle : Real.sqrt ε / (L * h) ≤ 1 / h := by
    have hL0 : 0 < L := by linarith
    rw [div_le_div_iff₀ (by positivity) hhpos]
    have : Real.sqrt ε ≤ L := by linarith
    nlinarith [mul_le_mul_of_nonneg_right this hhpos.le]
  have hcoefh : Real.sqrt ε / (L * h) * h ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hcoefle hhpos.le
    rw [one_div_mul_cancel hhpos.ne'] at this
    exact this
  have t1 : Real.sqrt ε / (L * h) * (Γ + Real.sqrt (I.nu * Γ)) ≤ 9 * m := by
    have hbase : (Γ + Real.sqrt (I.nu * Γ)) / h ≤ 9 * m := by
      unfold moveBr at hBr
      exact hBr
    have hx0 : 0 ≤ (Γ + Real.sqrt (I.nu * Γ)) / h := by
      have hnu0 : 0 ≤ I.nu := by rw [hnu]; positivity
      positivity
    calc
      Real.sqrt ε / (L * h) * (Γ + Real.sqrt (I.nu * Γ))
          = (Real.sqrt ε / (L * h) * h) * ((Γ + Real.sqrt (I.nu * Γ)) / h) := by
              field_simp [hhpos.ne']
      _ ≤ 1 * (9 * m) := by
            exact mul_le_mul hcoefh hbase hx0 (by norm_num)
      _ = 9 * m := by ring
  have t2 : Real.sqrt ε / (L * h) * wres ≤ 12 * m := by
    have hw0 : 0 ≤ wres / h := div_nonneg hwres hhpos.le
    calc
      Real.sqrt ε / (L * h) * wres
          = (Real.sqrt ε / (L * h) * h) * (wres / h) := by
              field_simp [hhpos.ne']
      _ ≤ 1 * (12 * m) := by
            exact mul_le_mul hcoefh hwres_div hw0 (by norm_num)
      _ = 12 * m := by ring
  have t3 : 12 * Real.sqrt ε * Real.sqrt (G * Γ) / h ≤ 12 * (1415 / 100) * m := by
    have hrew : 12 * Real.sqrt ε * Real.sqrt (G * Γ) / h =
        12 * (Real.sqrt ε * Real.sqrt (G * Γ) / h) := by ring
    rw [hrew]
    have h := mul_le_mul_of_nonneg_left hGΓ_bound (show (0 : ℝ) ≤ 12 by norm_num)
    linarith
  have t4 : 12 * Real.sqrt ε * Γ / h ≤ 12 * (71 / 10) * m := by
    have hrew : 12 * Real.sqrt ε * Γ / h = 12 * (Real.sqrt ε * (Γ / h)) := by ring
    rw [hrew]
    have h := mul_le_mul_of_nonneg_left hsqrtεΓ_div (show (0 : ℝ) ≤ 12 by norm_num)
    linarith
  have hsumle : Real.sqrt ε / (L * h) * (Γ + Real.sqrt (I.nu * Γ)) +
      Real.sqrt ε / (L * h) * wres +
      12 * Real.sqrt ε * Real.sqrt (G * Γ) / h +
      12 * Real.sqrt ε * Γ / h ≤ 290 * m := by
    linarith [t1, t2, t3, t4]
  exact le_trans hmain (le_trans hscaled hsumle)

private lemma a3j_cancel_alpha (α h ℓ k x : ℝ) (hα : α ≠ 0) (hℓ : ℓ ≠ 0) :
    α * h ^ 2 * (k / (α * ℓ ^ 3) * x) = (k * h ^ 2 / ℓ ^ 3) * x := by
  field_simp [hα, hℓ]

private lemma a3j_kappa_calc {m Γ ℓ : ℝ} (hm : m ≠ 0) (hℓ : ℓ ≠ 0) :
    (kappa * (4 * (Γ / m)) / ℓ ^ 3) * (600 * m * ℓ) =
      (2400 * kappa) * Γ / ℓ ^ 2 := by
  unfold kappa
  field_simp [hm, hℓ]
  ring

private lemma a3j_kappa_frac_tenth {Γ ℓ : ℝ} (hΓ : 0 < Γ) (hℓ : 100 ≤ ℓ) :
    (2400 * kappa) * Γ / ℓ ^ 2 ≤ Γ / 20 := by
  unfold kappa
  have hℓ2pos : (0 : ℝ) < ℓ ^ 2 := by positivity
  rw [div_le_iff₀ hℓ2pos]
  have hℓ2 : (10000 : ℝ) ≤ ℓ ^ 2 := by nlinarith
  nlinarith

private lemma a3j_h_sq_le {m Γ h : ℝ} (hm : 0 < m) (hΓ : 0 < Γ)
    (hh : Real.sqrt (Γ / m) ≤ h) (hh' : h ≤ 2 * Real.sqrt (Γ / m)) :
    h ^ 2 ≤ 4 * (Γ / m) := by
  have hsqΓm : (Real.sqrt (Γ / m)) ^ 2 = Γ / m :=
    Real.sq_sqrt (div_nonneg hΓ.le hm.le)
  have hs0 : 0 ≤ Real.sqrt (Γ / m) := Real.sqrt_nonneg _
  have hprod : 0 ≤ (2 * Real.sqrt (Γ / m) - h) * (2 * Real.sqrt (Γ / m) + h) := by
    apply mul_nonneg
    · linarith
    · linarith
  nlinarith [hsqΓm, hprod]

-- Sketch: as `J_halves`, with `moveBv_le12` (Br + Bv ≤ 9m + 290m ≤ 300m, `psi0_le`):
-- α h² · κ/(αℓ³) · ψ₀ ≤ (4Γ/m)·10⁻⁴·600mℓ/ℓ³ = 0.24 Γ/ℓ² ≤ Γ/20 (ℓ ≥ 100); η part ≤ Γ/20 by hη.
theorem J_tenth {I : BlockInstance} {m Γ h α q L ε wres G ℓ η Np : ℝ} (hm : 1 ≤ m)
    (hnu : I.nu = 3 * m) (hΓ : 0 < Γ) (hΓm : Γ ≤ 50 * m)
    (hh : Real.sqrt (Γ / m) ≤ h) (hh' : h ≤ 2 * Real.sqrt (Γ / m))
    (hq : 0 ≤ q) (hL : 1 ≤ L) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hα : (4 + 4 * q) * L / Real.sqrt ε ≤ α)
    (hwres : 0 ≤ wres) (hwres' : wres ≤ 12 * Real.sqrt (m * Γ))
    (hG0 : 0 ≤ G) (hG : G ≤ 200 * m / ε)
    (hℓ : 100 ≤ ℓ) (hlog : Real.logb 2 (1 + 300 * m) ≤ ℓ)
    (hNp : 0 ≤ Np) (hη0 : 0 ≤ η) (hη : α * h ^ 2 * η * (Np + 300 * m) ≤ Γ / 20) :
    α * h ^ 2 * (kappa / (α * ℓ ^ 3) * Rbcd.SaddleSystem.psi0 (moveBr I Γ h)
        (moveBv I Γ h α q L wres G) +
      η * (Np + moveBr I Γ h + moveBv I Γ h α q L wres G)) ≤ Γ / 10 := by
  have hm0 : 0 < m := by linarith
  have hhpos : 0 < h := lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos hΓ hm0)) hh
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hsqrtε0 : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hβ : 0 < 4 + 4 * q := by linarith
  have hα0 : 0 < α := by
    have : 0 < (4 + 4 * q) * L / Real.sqrt ε :=
      div_pos (mul_pos hβ (by linarith)) hsqrtε0
    linarith
  set Br := moveBr I Γ h
  set Bv := moveBv I Γ h α q L wres G
  have hBrle : Br ≤ 9 * m := moveBr_le (I := I) hm hnu hΓ hΓm hh
  have hBvle : Bv ≤ 290 * m :=
    moveBv_le12 (I := I) hm hnu hΓ hΓm hh hq hL hε hε1 hα hwres hwres' hG0 hG
  have hBr0 : 0 ≤ Br := by
    have hnu0 : 0 ≤ I.nu := by rw [hnu]; positivity
    have hnum : 0 ≤ Γ + Real.sqrt (I.nu * Γ) := by positivity
    exact div_nonneg hnum hhpos.le
  have hBv0 : 0 ≤ Bv := by
    have hβ0 : 0 ≤ 4 + 4 * q := hβ.le
    have hS0 : 0 ≤ (Γ + Real.sqrt (I.nu * Γ)) + wres +
        12 * L * (Real.sqrt (G * Γ) + Γ) := by
      have hnu0 : 0 ≤ I.nu := by rw [hnu]; positivity
      have hsqrt0 : 0 ≤ Real.sqrt (I.nu * Γ) := Real.sqrt_nonneg _
      have hsqrtGΓ : 0 ≤ Real.sqrt (G * Γ) := Real.sqrt_nonneg _
      nlinarith [mul_nonneg (show 0 ≤ 12 * L by positivity) (add_nonneg hsqrtGΓ hΓ.le)]
    exact mul_nonneg (div_nonneg (by positivity) (by positivity)) hS0
  have hsumBrBv : Br + Bv ≤ 300 * m := by linarith
  have hpsi0 := psi0_le hBr0 hBv0 hsumBrBv hm hℓ1 hlog
  have hh2 : h ^ 2 ≤ 4 * (Γ / m) := a3j_h_sq_le hm0 hΓ hh hh'
  have hpsi_nonneg : 0 ≤ Rbcd.SaddleSystem.psi0 Br Bv := by
    unfold Rbcd.SaddleSystem.psi0
    have hlogBr : 0 ≤ Real.logb 2 (1 + Br) + 1 := by
      have h := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show (1 : ℝ) ≤ 1 + Br by linarith)
      linarith
    have hlogBv : 0 ≤ Real.logb 2 (1 + Bv) + 1 := by
      have h := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show (1 : ℝ) ≤ 1 + Bv by linarith)
      linarith
    exact add_nonneg (mul_nonneg hBr0 hlogBr) (mul_nonneg hBv0 hlogBv)
  have hℓ3pos : 0 < ℓ ^ 3 := by positivity
  have hterm1 : α * h ^ 2 * (kappa / (α * ℓ ^ 3) * Rbcd.SaddleSystem.psi0 Br Bv) ≤ Γ / 20 := by
    have hcancel := a3j_cancel_alpha α h ℓ kappa (Rbcd.SaddleSystem.psi0 Br Bv) hα0.ne' hℓ0.ne'
    rw [hcancel]
    have hcoef2 : kappa * h ^ 2 / ℓ ^ 3 ≤ kappa * (4 * (Γ / m)) / ℓ ^ 3 := by
      have hnum : kappa * h ^ 2 ≤ kappa * (4 * (Γ / m)) :=
        mul_le_mul_of_nonneg_left hh2 (by unfold kappa; norm_num)
      exact div_le_div_of_nonneg_right hnum hℓ3pos.le
    have hc1 : (kappa * h ^ 2 / ℓ ^ 3) * Rbcd.SaddleSystem.psi0 Br Bv ≤
        (kappa * (4 * (Γ / m)) / ℓ ^ 3) * (600 * m * ℓ) := by
      have hstep1 : (kappa * h ^ 2 / ℓ ^ 3) * Rbcd.SaddleSystem.psi0 Br Bv ≤
          (kappa * (4 * (Γ / m)) / ℓ ^ 3) * Rbcd.SaddleSystem.psi0 Br Bv :=
        mul_le_mul_of_nonneg_right hcoef2 hpsi_nonneg
      have hcoef2_nonneg : 0 ≤ kappa * (4 * (Γ / m)) / ℓ ^ 3 := by
        unfold kappa
        exact div_nonneg (by positivity) hℓ3pos.le
      have hstep2 : (kappa * (4 * (Γ / m)) / ℓ ^ 3) * Rbcd.SaddleSystem.psi0 Br Bv ≤
          (kappa * (4 * (Γ / m)) / ℓ ^ 3) * (600 * m * ℓ) :=
        mul_le_mul_of_nonneg_left hpsi0 hcoef2_nonneg
      linarith
    have hcalc := a3j_kappa_calc (m := m) (Γ := Γ) (ℓ := ℓ) hm0.ne' hℓ0.ne'
    rw [hcalc] at hc1
    have hfrac := a3j_kappa_frac_tenth (Γ := Γ) (ℓ := ℓ) hΓ hℓ
    linarith
  have hterm2 : α * h ^ 2 * (η * (Np + Br + Bv)) ≤ Γ / 20 := by
    have hsum' : Np + Br + Bv ≤ Np + 300 * m := by linarith
    have hnonneg : 0 ≤ α * h ^ 2 * η :=
      mul_nonneg (mul_nonneg hα0.le (sq_nonneg h)) hη0
    have hmul := mul_le_mul_of_nonneg_left hsum' hnonneg
    have hrew : α * h ^ 2 * (η * (Np + Br + Bv)) = α * h ^ 2 * η * (Np + Br + Bv) := by
      ring
    rw [hrew]
    linarith
  have hsplit : α * h ^ 2 * (kappa / (α * ℓ ^ 3) * Rbcd.SaddleSystem.psi0 Br Bv +
        η * (Np + Br + Bv)) =
      α * h ^ 2 * (kappa / (α * ℓ ^ 3) * Rbcd.SaddleSystem.psi0 Br Bv) +
      α * h ^ 2 * (η * (Np + Br + Bv)) := by ring
  rw [hsplit]
  linarith

private lemma a3j_logb_two_one_add_le_two_mul {t : ℝ} (ht : 0 ≤ t) :
    Real.logb 2 (1 + t) ≤ 2 * t := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpos : 0 < 1 + t := by linarith
  have hlog : Real.log (1 + t) ≤ t := by
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  unfold Real.logb
  rw [div_le_iff₀ hlog2pos]
  have hprod : 0 ≤ t * (2 * Real.log 2 - 1) :=
    mul_nonneg ht (by linarith)
  nlinarith [hlog, hprod]

private lemma a3j_sqrt_rat_mul_m {m Γ : ℝ} (hm : 0 < m) (hΓ : 0 < Γ) :
    m * Real.sqrt (Γ / m) = Real.sqrt (m * Γ) := by
  calc
    m * Real.sqrt (Γ / m) = Real.sqrt (m ^ 2) * Real.sqrt (Γ / m) := by
      rw [Real.sqrt_sq hm.le]
    _ = Real.sqrt (m ^ 2 * (Γ / m)) := by
      rw [Real.sqrt_mul (sq_nonneg m)]
    _ = Real.sqrt (m * Γ) := by
      congr 1
      field_simp [hm.ne']

private lemma a3j_le_eight_sqrt {m Γ : ℝ} (hΓ : 0 < Γ) (hΓm : Γ ≤ 50 * m) :
    Γ ≤ 8 * Real.sqrt (m * Γ) := by
  have hm0 : 0 < m := by nlinarith
  let S : ℝ := Real.sqrt (m * Γ)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S ^ 2 = m * Γ := Real.sq_sqrt (by positivity)
  have hmul : Γ * Γ ≤ (50 * m) * Γ := mul_le_mul_of_nonneg_right hΓm hΓ.le
  have hsq : Γ ^ 2 ≤ (8 * S) ^ 2 := by
    rw [mul_pow, hS2]
    nlinarith [hmul, hΓ]
  have hB0 : 0 ≤ 8 * S := by positivity
  have h := sq_le_sq.mp hsq
  rwa [abs_of_nonneg hΓ.le, abs_of_nonneg hB0] at h

-- Sketch: the proof of `res_halves` with the η part ≤ √(mΓ)/8: total ≤ (1/8 + 0.003)√(mΓ)
-- ≤ √(mΓ/10).
theorem res_tenth {m Γ h α ℓ η B1 B2 : ℝ} {k : ℕ} (hm : 1 ≤ m) (hΓ : 0 < Γ) (hΓm : Γ ≤ 50 * m)
    (hh : Real.sqrt (Γ / m) ≤ h) (hh' : h ≤ 2 * Real.sqrt (Γ / m)) (hα : 0 < α)
    (hℓ : 100 ≤ ℓ) (hη : 0 ≤ η) (hk : (k : ℝ) ≤ 3 * m)
    (hB1 : B1 ≤ 1300 * m * ℓ) (hB2 : B2 ≤ 7800 * m * ℓ + 12 * m)
    (r : Fin k → ℝ) (hS1 : ∑ c, |r c| ≤ B1)
    (hS2 : ∑ c, |r c| * (Real.logb 2 (1 + |r c|) + 1) ≤ B2)
    (hηr : α * h * η * (k + h * B1) ≤ Real.sqrt (m * Γ) / 8) :
    ∑ c, (1 + h * |r c|) * (α * h) * (η + kappa / (α * ℓ ^ 3) * (Real.logb 2 (1 + |r c|) + 1)) ≤
      Real.sqrt (m * (Γ / 10)) := by
  have hm0 : 0 < m := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ2 : (10000 : ℝ) ≤ ℓ ^ 2 := by nlinarith
  let S : ℝ := Real.sqrt (m * Γ)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hh0 : 0 ≤ h := le_trans (Real.sqrt_nonneg _) hh
  have hhpos : 0 < h :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos hΓ hm0)) hh
  have hkappa0 : 0 ≤ kappa := by unfold kappa; norm_num
  let Lc : Fin k → ℝ := fun c => Real.logb 2 (1 + |r c|) + 1
  have hLc_nonneg : ∀ c, 0 ≤ Lc c := by
    intro c
    have hlog : 0 ≤ Real.logb 2 (1 + |r c|) :=
      Real.logb_nonneg (b := 2) (by norm_num) (by linarith [abs_nonneg (r c)])
    dsimp [Lc]
    linarith
  have hterm_eq : ∀ c : Fin k,
      (1 + h * |r c|) * (α * h) *
          (η + kappa / (α * ℓ ^ 3) * (Real.logb 2 (1 + |r c|) + 1))
      = α * h * η * (1 + h * |r c|) +
        (h * kappa / ℓ ^ 3) * ((1 + h * |r c|) * Lc c) := by
    intro c
    dsimp [Lc]
    field_simp [hα.ne', hℓ0.ne']
  have hsum1 : (∑ c : Fin k, (1 + h * |r c|)) = (k : ℝ) + h * ∑ c, |r c| := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  have hsum2 : (∑ c : Fin k, (1 + h * |r c|) * Lc c) =
      (∑ c, Lc c) + h * ∑ c, |r c| * Lc c := by
    have hpt : ∀ c, (1 + h * |r c|) * Lc c = Lc c + h * (|r c| * Lc c) := by
      intro c; ring
    calc
      (∑ c : Fin k, (1 + h * |r c|) * Lc c)
          = ∑ c, (Lc c + h * (|r c| * Lc c)) :=
            Finset.sum_congr rfl (fun c _ => hpt c)
      _ = (∑ c, Lc c) + h * ∑ c, |r c| * Lc c := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hexp :
      (∑ c, (1 + h * |r c|) * (α * h) *
          (η + kappa / (α * ℓ ^ 3) * (Real.logb 2 (1 + |r c|) + 1)))
      = α * h * η * ((k : ℝ) + h * ∑ c, |r c|) +
        (h * kappa / ℓ ^ 3) * ((∑ c, Lc c) + h * ∑ c, |r c| * Lc c) := by
    calc
      (∑ c, (1 + h * |r c|) * (α * h) *
          (η + kappa / (α * ℓ ^ 3) * (Real.logb 2 (1 + |r c|) + 1)))
          = ∑ c, (α * h * η * (1 + h * |r c|) +
              (h * kappa / ℓ ^ 3) * ((1 + h * |r c|) * Lc c)) := by
                exact Finset.sum_congr rfl (fun c _ => hterm_eq c)
      _ = α * h * η * ∑ c, (1 + h * |r c|) +
            (h * kappa / ℓ ^ 3) * ∑ c, ((1 + h * |r c|) * Lc c) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = α * h * η * ((k : ℝ) + h * ∑ c, |r c|) +
            (h * kappa / ℓ ^ 3) * ((∑ c, Lc c) + h * ∑ c, |r c| * Lc c) := by
                rw [hsum1, hsum2]
  have hE_bound : α * h * η * ((k : ℝ) + h * ∑ c, |r c|) ≤ S / 8 := by
    have hcoef0 : 0 ≤ α * h * η := mul_nonneg (mul_nonneg hα.le hh0) hη
    have hsum_le : (k : ℝ) + h * ∑ c, |r c| ≤ (k : ℝ) + h * B1 := by
      have h1 := mul_le_mul_of_nonneg_left hS1 hh0
      linarith
    have h2 := mul_le_mul_of_nonneg_left hsum_le hcoef0
    have h3 : α * h * η * ((k : ℝ) + h * B1) ≤ S / 8 := by
      dsimp [S]
      exact hηr
    exact le_trans h2 h3
  have hSL : (∑ c, Lc c) ≤ 2600 * m * ℓ + 3 * m := by
    have hpt : ∀ c, Lc c ≤ 2 * |r c| + 1 := by
      intro c
      have h := a3j_logb_two_one_add_le_two_mul (abs_nonneg (r c))
      dsimp [Lc]
      linarith
    have hsum := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hpt c)
    have hcalc : (∑ c : Fin k, (2 * |r c| + 1)) =
        2 * (∑ c, |r c|) + (k : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    rw [hcalc] at hsum
    have hB1' : 2 * B1 ≤ 2600 * m * ℓ := by
      have := mul_le_mul_of_nonneg_left hB1 (show (0 : ℝ) ≤ 2 by norm_num)
      linarith
    have hsum' : 2 * (∑ c, |r c|) + (k : ℝ) ≤ 2 * B1 + (k : ℝ) := by
      have := mul_le_mul_of_nonneg_left hS1 (show (0 : ℝ) ≤ 2 by norm_num)
      linarith
    linarith [hsum, hsum', hB1', hk]
  have hSTL : (∑ c, |r c| * Lc c) ≤ 7800 * m * ℓ + 12 * m := by
    have h : (∑ c, |r c| * Lc c) = ∑ c, |r c| * (Real.logb 2 (1 + |r c|) + 1) := rfl
    rw [h]
    exact le_trans hS2 hB2
  have hhm : h * m ≤ 2 * S := by
    have h1 : h * m ≤ (2 * Real.sqrt (Γ / m)) * m := by
      have := mul_le_mul_of_nonneg_right hh' hm0.le
      linarith
    have h2 : m * Real.sqrt (Γ / m) = S := by
      dsimp [S]
      exact a3j_sqrt_rat_mul_m hm0 hΓ
    nlinarith [h1, h2]
  have hhm2 : h ^ 2 * m ≤ 32 * S := by
    have hsq : h ^ 2 ≤ (2 * Real.sqrt (Γ / m)) ^ 2 :=
      pow_le_pow_left₀ hh0 hh' 2
    have hsq2 : (2 * Real.sqrt (Γ / m)) ^ 2 = 4 * (Γ / m) := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hΓ.le hm0.le)]
      ring
    have hsq3 : h ^ 2 ≤ 4 * (Γ / m) := by rw [← hsq2]; exact hsq
    have hmul := mul_le_mul_of_nonneg_right hsq3 hm0.le
    have h4Γ : h ^ 2 * m ≤ 4 * Γ := by
      have : 4 * (Γ / m) * m = 4 * Γ := by field_simp [hm0.ne']
      linarith
    have hΓle : Γ ≤ 8 * S := by
      dsimp [S]
      exact a3j_le_eight_sqrt hΓ hΓm
    linarith
  have hM_inner : (∑ c, Lc c) + h * ∑ c, |r c| * Lc c ≤
      (2600 * m * ℓ + 3 * m) + h * (7800 * m * ℓ + 12 * m) := by
    have h1 := mul_le_mul_of_nonneg_left hSTL hh0
    linarith
  have hcoefM0 : 0 ≤ h * kappa / ℓ ^ 3 := by
    apply div_nonneg (mul_nonneg hh0 hkappa0)
    positivity
  have hpoly_bound :
      254800 * ℓ + 390 ≤ 26 * ℓ ^ 3 := by
    have hℓ3 : ℓ ^ 3 = ℓ * ℓ ^ 2 := by ring
    rw [hℓ3]
    have h1 : 26 * ℓ * 10000 ≤ 26 * ℓ * ℓ ^ 2 := by
      exact mul_le_mul_of_nonneg_left hℓ2 (by positivity)
    have h2 : 254800 * ℓ + 390 ≤ 260000 * ℓ := by
      have : 390 ≤ 5200 * ℓ := by linarith
      linarith
    have h3 : 26 * ℓ * 10000 = 260000 * ℓ := by ring
    linarith
  have hM_bound : (h * kappa / ℓ ^ 3) *
      ((∑ c, Lc c) + h * ∑ c, |r c| * Lc c) ≤ S / 100 := by
    have hstep := mul_le_mul_of_nonneg_left hM_inner hcoefM0
    have hrew :
        (h * kappa / ℓ ^ 3) *
          ((2600 * m * ℓ + 3 * m) + h * (7800 * m * ℓ + 12 * m)) =
        kappa * (((h * m) * (2600 * ℓ + 3) +
          (h ^ 2 * m) * (7800 * ℓ + 12)) / ℓ ^ 3) := by
      field_simp [hℓ0.ne']
    rw [hrew] at hstep
    have hnum_le : (h * m) * (2600 * ℓ + 3) + (h ^ 2 * m) * (7800 * ℓ + 12) ≤
        2 * S * (2600 * ℓ + 3) + 32 * S * (7800 * ℓ + 12) := by
      have hA : (h * m) * (2600 * ℓ + 3) ≤ (2 * S) * (2600 * ℓ + 3) :=
        mul_le_mul_of_nonneg_right hhm (by linarith)
      have hB : (h ^ 2 * m) * (7800 * ℓ + 12) ≤ (32 * S) * (7800 * ℓ + 12) :=
        mul_le_mul_of_nonneg_right hhm2 (by linarith)
      linarith
    have hnum_eq : 2 * S * (2600 * ℓ + 3) + 32 * S * (7800 * ℓ + 12) =
        S * (254800 * ℓ + 390) := by ring
    have hnum_le2 : (h * m) * (2600 * ℓ + 3) + (h ^ 2 * m) * (7800 * ℓ + 12) ≤
        S * (254800 * ℓ + 390) := by
      rw [← hnum_eq]
      exact hnum_le
    have hnum_le3 : (h * m) * (2600 * ℓ + 3) + (h ^ 2 * m) * (7800 * ℓ + 12) ≤
        S * (26 * ℓ ^ 3) := by
      refine le_trans hnum_le2 ?_
      exact mul_le_mul_of_nonneg_left hpoly_bound hS0
    have hdiv_le :
        ((h * m) * (2600 * ℓ + 3) + (h ^ 2 * m) * (7800 * ℓ + 12)) / ℓ ^ 3 ≤
          S * 26 := by
      have hpowpos : (0 : ℝ) < ℓ ^ 3 := by positivity
      calc
        ((h * m) * (2600 * ℓ + 3) + (h ^ 2 * m) * (7800 * ℓ + 12)) / ℓ ^ 3
            ≤ (S * (26 * ℓ ^ 3)) / ℓ ^ 3 :=
              div_le_div_of_nonneg_right hnum_le3 hpowpos.le
        _ = S * 26 := by
              field_simp [hℓ0.ne']
    have h1 := mul_le_mul_of_nonneg_left hdiv_le hkappa0
    have h2 : kappa * (S * 26) ≤ S / 100 := by
      have hk26 : 26 * kappa ≤ 1 / 100 := by unfold kappa; norm_num
      have h3 := mul_le_mul_of_nonneg_left hk26 hS0
      calc
        kappa * (S * 26) = S * (26 * kappa) := by ring
        _ ≤ S * (1 / 100) := h3
        _ = S / 100 := by ring
    exact le_trans hstep (le_trans h1 h2)
  have htotal : (∑ c, (1 + h * |r c|) * (α * h) *
      (η + kappa / (α * ℓ ^ 3) * (Real.logb 2 (1 + |r c|) + 1))) ≤
      S / 8 + S / 100 := by
    rw [hexp]
    exact add_le_add hE_bound hM_bound
  have hbound : S / 8 + S / 100 ≤ Real.sqrt (m * (Γ / 10)) := by
    have hSsq : S ^ 2 = m * Γ := Real.sq_sqrt (by positivity)
    have hmΓ : 0 ≤ m * Γ := (mul_pos hm0 hΓ).le
    have hsq : (S / 8 + S / 100) ^ 2 ≤ (Real.sqrt (m * (Γ / 10))) ^ 2 := by
      rw [Real.sq_sqrt (by positivity : 0 ≤ m * (Γ / 10))]
      have hleft : (S / 8 + S / 100) ^ 2 = (729 / 40000) * S ^ 2 := by ring
      rw [hleft, hSsq]
      linarith
    have hleft0 : 0 ≤ S / 8 + S / 100 := by positivity
    have hright0 : 0 ≤ Real.sqrt (m * (Γ / 10)) := Real.sqrt_nonneg _
    have h := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hleft0, abs_of_nonneg hright0] at h
  exact le_trans htotal hbound

end BlockFlow.Ipm.Saddle
